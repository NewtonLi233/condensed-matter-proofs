"""Fresh kernel check of the local sources and a per-theorem axiom audit.

Use after 'lake exe cache get' with 'lake env python scripts/verify.py'.
For a prepared import tree, set LEAN_BIN and FULLRANGE_LIBS explicitly.
No project olean is reused. Python 3.6+ and Lean 4.19.0.
"""
from pathlib import Path
import os, sys, json, subprocess, re, hashlib, tempfile, time, datetime
root=Path(__file__).resolve().parents[1]
os.chdir(str(root))
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def check(p, msg):
    if not p: raise RuntimeError(msg)
def invoke(args,env):
    proc=subprocess.run(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    msg=proc.stdout.decode('utf8',errors='replace').replace('\r\n','\n').strip()
    print(msg,flush=True)
    check(proc.returncode==0,'nonzero exit status for '+str(args))
    return msg
def strip(src):
    out=[]
    i=0
    depth=0
    while i<len(src):
        if src.startswith('/-',i): depth+=1;i+=2
        elif depth and src.startswith('-/',i): depth-=1;i+=2
        elif not depth and src.startswith('--',i):
            i=src.find('\n',i)
            if i<0: break
        else:
            if not depth or src[i]=='\n':out.append(src[i])
            i+=1
    check(depth==0,'unclosed comment')
    return ''.join(out)
def main(outpath):
    env=dict(os.environ)
    exe=env.get('LEAN_BIN','lean')
    version=invoke([exe,'--version'],env)
    check('version 4.19.0,' in version and '6caaee842e94' in version,'wrong toolchain')
    pins=json.loads(Path('lake-manifest.json').read_text(encoding='utf8'))['packages']
    rev=next(p['rev'] for p in pins if p['name']=='mathlib')
    check(rev=='c44e0c8ee63ca166450922a373c7409c5d26b00b','mathlib revision')
    if 'FULLRANGE_LIBS' in env: libs=[str(Path(env['FULLRANGE_LIBS']).resolve())]
    else:
        libs=[]
        for p in pins:
            repo=Path('.lake/packages')/p['name']
            r=subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD']).decode().strip()
            check(r==p['rev'],'wrong dependency '+p['name'])
            libs.append(str((repo/'.lake/build/lib/lean').resolve()))
    files=sorted(Path('FullRange').glob('*.lean'))+[Path('FullRange.lean'),Path('SecondLevel.lean')]
    sources={f.as_posix():sha(f) for f in files+[Path('lake-manifest.json'),Path('lean-toolchain'),Path('lakefile.toml'),Path('scripts/verify.py')]}
    result=dict(version=version,mathlib=rev,startedUTC=datetime.datetime.now(datetime.timezone.utc).replace(tzinfo=None).isoformat()+'Z',
                flags=['-j2','--trust=0','-DwarningAsError=true','--root=.'],
                sources=sources,modules=[],axioms={},job=os.environ.get('SLURM_JOB_ID'))
    nodes={}
    names=[]
    for f in files:
        code=strip(f.read_text(encoding='utf8'))
        check(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|opaque|extern|run_tac|run_cmd)\b|#eval|set_option\s+debug',code),'unexpected proof escape '+str(f))
        mod='.'.join(f.with_suffix('').parts)
        imports=re.findall(r'(?m)^import\s+(FullRange\S*|SecondLevel)',code)
        nodes[mod]=(f,imports)
        names+=re.findall(r'(?m)^(?:theorem|lemma)\s+(\S+)',code)
        check(not re.search(r'(?m)^(?:private|protected|noncomputable)\s+(theorem|lemma)\b',code),'name all lemmas for the audit')
    check(len(set(names))==len(names)>0,'missing/duplicate declarations')
    keys={'fullrange_certificate','canonical_minimum','hard_floor','small_support','cluster_costs_pos','charge_gap','defect_geometry','third_six','plateau_width','hpoly_antitone','dpoly_antitone','gpoly_antitone','gap_increment','second_level_order'}
    check(keys.issubset(names),'missing key theorem')
    t0=time.monotonic()
    with tempfile.TemporaryDirectory(dir='.',prefix='proof_') as tmp:
        target=Path(tmp).resolve()
        env['LEAN_PATH']=os.pathsep.join([str(target)]+libs)
        built=[]
        for _ in range(len(nodes)):
            for mod,(f,req) in nodes.items():
                if mod in built or any(d not in built for d in req): continue
                obj=target/f.with_suffix('.olean')
                obj.parent.mkdir(parents=True,exist_ok=True)
                start=time.monotonic()
                print('CHECK',mod,sha(f),flush=True)
                msg=invoke([exe]+result['flags']+['-o',str(obj),str(f)],env)
                check('warning:' not in msg and 'error:' not in msg and obj.exists(),'bad compiler output')
                result['modules'].append(dict(module=mod,seconds=round(time.monotonic()-start,3)))
                built.append(mod)
        check(set(built)==set(nodes),'unmet imports')
        audit=target/'ProofAudit.lean'
        audit.write_text('import SecondLevel\n' + ''.join('#print axioms FullRange.'+n+'\n' for n in names), encoding='utf8')
        msg=invoke([exe]+result['flags']+[str(audit)],env)
        for name in names:
            nm='FullRange.'+name
            hit=re.findall(r"'"+re.escape(nm)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",msg)
            check(len(hit)==1,'missing or duplicate audit for '+name)
            axs=[x.strip() for x in hit[0].split(',') if x.strip()]
            check(set(axs)<=set(['propext','Classical.choice','Quot.sound']),'bad axioms: '+str(axs))
            result['axioms'][nm]=axs
    check(all(sha(Path(f))==h for f,h in sources.items()),'sources changed during check')
    result.update(status='PASS',theorem_count=len(names),seconds=round(time.monotonic()-t0,3))
    outpath.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
    print('PASS',len(names),'theorems in',len(files),'modules',result['seconds'],'s',flush=True)
if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path('proof-check.json'))
