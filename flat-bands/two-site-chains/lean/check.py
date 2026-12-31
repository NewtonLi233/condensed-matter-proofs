"""Rebuild the base theory plus the two range-ten controls in an empty directory."""
import os,json,sys,tempfile,pathlib,subprocess,re,shutil,hashlib,time,datetime
from pathlib import Path
project=Path(__file__).resolve().parent
os.chdir(project)
tc=(project/'lean-toolchain').read_text().strip().replace('/','--').replace(':','---')
default_lean=Path.home()/'.elan'/'toolchains'/tc/'bin'/('lean.exe' if os.name=='nt' else 'lean')
lean=os.environ.get('LEAN_BIN',str(default_lean) if default_lean.is_file() else 'lean')
pin=json.loads(Path('lake-manifest.json').read_text(encoding='utf8'))['packages']
libs=os.environ.get('FLATBAND_LIBS')
if not libs:
    libs=os.pathsep.join(str(project/'.lake'/'packages'/p['name']/'.lake/build/lib/lean') for p in pin)
    for p in pin:
        repo=project/'.lake/packages'/p['name']
        if not repo.is_dir():sys.exit('Fetch the locked dependencies with lake exe cache get first.')
        if subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD']).decode().strip()!=p['rev']:raise ValueError(p['name'])
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
modules=['FlatBand/'+f for f in ['Basic','Graph','Rulers','Compact','Lower','Bloch','Gap','Radius']]+['FlatBand','Comparison']
def check(b,s):
    if not b:raise ValueError(s)
flags=['-j2','--trust=0','-DwarningAsError=true','--root=.']
report=dict(version=subprocess.check_output([lean,'--version']).decode().strip(),checked_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),platform=sys.platform,
  mathlib=next(p['rev'] for p in pin if p['name']=='mathlib'),flags=flags,sha256={},axioms={})
check('4.19.0' in report['version'] and '6caaee842e94' in report['version'],'Lean version')
start=time.monotonic()
with tempfile.TemporaryDirectory(prefix='recheck_',dir=project) as tmp:
    target=Path(tmp).resolve()
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(target),libs]))
    names=[]
    for m in modules:
        f=m+'.lean'
        code=Path(f).read_text(encoding='utf8')
        check(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|opaque|extern|run_tac|run_cmd)\b|#eval',code),f)
        report['sha256'][f]=sha(f)
        obj=target/(m+'.olean')
        obj.parent.mkdir(exist_ok=True,parents=True)
        subprocess.run([lean,*flags,'-o',str(obj),f],env=env,check=True)
        names.extend('FlatBand.'+x for x in re.findall(r'(?m)^(?:theorem|lemma)\s+(\S+)',code))
        print(m,report['sha256'][f],flush=True)
    check(len(set(names))==len(names)==68,'names')
    audit=target/'Audit.lean'
    audit.write_text('import Comparison\n'+''.join('#print axioms '+n+'\n' for n in names),encoding='utf8')
    msg=subprocess.check_output([lean,*flags,str(audit)],env=env).decode('utf8')
    for name in names:
        hits=re.findall(r"'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",msg)
        check(len(hits)==1,name)
        deps=[x.strip() for x in hits[0].split(',') if x.strip()]
        check(set(deps)<={'propext','Classical.choice','Quot.sound'},name)
        report['axioms'][name]=deps
    report.update(status='PASS',base=62,comparison=len(names)-62,seconds=round(time.monotonic()-start,3))
    check(all(sha(f)==d for f,d in report['sha256'].items()),'inputs changed')
Path(sys.argv[1] if len(sys.argv)>1 else 'replay.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
print('PASS',len(names),'declarations,',len(modules),'modules',report['seconds'],'seconds')
