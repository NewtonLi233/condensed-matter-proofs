"""Fresh check of all sources, kernel replay and axiom audit.

Use after 'lake exe cache get' with 'lake env python scripts/verify.py'.
For a prepared package tree, set LEAN_BIN and STRIPE_PACKAGES explicitly.
No project olean is reused. STRIPE_JOBS sets how many files are compiled at
the same time (default 1, about 1 GB of memory each). Python 3.8+, Lean 4.19.0.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os, sys, json, subprocess, re, hashlib, tempfile, time, datetime
ROOT=Path(__file__).resolve().parents[1]
ALLOW={'propext','Classical.choice','Quot.sound'}
FLAGS=['-j1','--trust=0','-DwarningAsError=true']
MAIN=['universal_crystals','projected_crystals','ising_power','positive_measure_five','inverse_power_five',
      'gaussian_supports','corner_supports','gaussian_triple_low','gaussian_triple_mid',
      'measure_integer_five','measure_integer_gaps','Interval.quarter_interval','Interval.third_interval',
      'two_gates_five','smearedGate_orbital_images','Smear.threshold_bounds','Smear.lambda_asymptotic_closed',
      'hubbard_two_thirds_threshold','OccupationLaw.two_thirds_window',
      'local_grand_stability','local_neutral_stability','neutral_coulomb_stripes','neutral_box_ground_states',
      'StationaryBinary.neutralLaw_eq_iff','neutral_sector_crossing','neutral_no_M_above']
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
def check(ok,msg):
    if not ok: raise RuntimeError(msg)
def strip(s):
    out=[];i=depth=0
    while i<len(s):
        if s.startswith('/-',i): depth+=1;i+=2
        elif depth and s.startswith('-/',i): depth-=1;i+=2
        elif not depth and s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j
        else:
            if not depth or s[i]=='\n': out.append(s[i])
            i+=1
    check(not depth,'unclosed comment')
    return ''.join(out)
def discover():
    """Order the modules, check the imports and reject every way around a proof."""
    paths={'.'.join(f.relative_to(ROOT).with_suffix('').parts):f for f in [ROOT/'Stripe.lean',*(ROOT/'Stripe').rglob('*.lean')]}
    order=[];active=set();count=0;imports={}
    def visit(m):
        nonlocal count
        if m in order: return
        check(m not in active,'import cycle '+m);active.add(m)
        code=strip(paths[m].read_text(encoding='utf-8'))
        code=re.sub(r'^set_option maxHeartbeats [1-9][0-9]* in[ \t]*$','',code,flags=re.M)
        hit=re.search(r'\b(sorry|admit|sorryAx|axiom|constant|unsafe|partial|opaque|extern|native_decide|implemented_by|run_tac|run_cmd|run_elab|macro_rules|syntax|elab|initialize|set_option|ofReduceBool|ofReduceNat)\b|#\w+',code)
        check(not hit,'unexpected source construct in %s: %s'%(m,hit))
        imports[m]=re.findall(r'^import\s+(\S+)\s*$',code,re.M)
        for d in imports[m]:
            if d.startswith('Stripe.'): visit(d)
            else: check(d.startswith('Mathlib.'),'unknown import '+d)
        count+=len(re.findall(r'^\s*(?:@\[[^\]]+\]\s*)?(?:private\s+)?(?:theorem|lemma)\s',code,re.M))
        order.append(m);active.remove(m)
    visit('Stripe')
    check(set(order)==set(paths),'unused files '+str(set(paths)-set(order)))
    return order,paths,count,{m:{d for d in imports[m] if d in paths} for m in order}
def main(target_json):
    exe=os.environ.get('LEAN_BIN','lean')
    def run(args,env=None,timeout=5400):
        p=subprocess.run([str(a) for a in args],cwd=str(ROOT),env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=timeout)
        s=p.stdout.decode('utf-8','replace')
        if p.returncode or re.search(r'\b(?:warning|error):|sorryAx',s):
            print(s[-3500:],flush=True)
            raise RuntimeError('failure in '+' '.join(map(str,args[:5])))
        return s
    version=run([exe,'--version']).strip()
    check('version 4.19.0,' in version,'wrong toolchain')
    sysroot=Path(run([exe,'--print-prefix']).strip())
    pins=json.loads((ROOT/'lake-manifest.json').read_text(encoding='utf-8'))['packages']
    packages=Path(os.environ.get('STRIPE_PACKAGES',str(ROOT/'.lake'/'packages'))).resolve()
    for p in pins:
        rev=subprocess.check_output(['git','--no-optional-locks','-C',str(packages/p['name']),'rev-parse','HEAD']).decode().strip()
        check(rev==p['rev'],'wrong revision of '+p['name'])
    libs=[packages/p['name']/'.lake'/'build'/'lib'/'lean' for p in pins]
    order,paths,count,needs=discover()
    fixed=['lean-toolchain','lakefile.toml','lake-manifest.json','scripts/verify.py','scripts/Replay.lean']
    sources={p.relative_to(ROOT).as_posix():sha(p) for p in [*(paths[m] for m in order),*(ROOT/f for f in fixed)]}
    result=dict(version=version,mathlib=next(p['rev'] for p in pins if p['name']=='mathlib'),started=now(),flags=FLAGS,
                modules=len(order),source_theorems=count)
    t0=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='stripe_') as tmp:
        out=Path(tmp).resolve()
        env=dict(os.environ,LEAN_SYSROOT=str(sysroot),
                 LEAN_PATH=os.pathsep.join(str(p) for p in [out,*libs,sysroot/'lib'/'lean'] if p.is_dir()))
        def build(m):
            src=paths[m];obj=out/src.relative_to(ROOT).with_suffix('.olean')
            obj.parent.mkdir(parents=True,exist_ok=True)
            t=time.monotonic()
            run([exe,*FLAGS,'--root='+str(ROOT),'-o',obj,src],env)
            return m,time.monotonic()-t
        built=set();waiting=list(order);running=set();jobs=max(1,int(os.environ.get('STRIPE_JOBS','1')))
        with ThreadPoolExecutor(jobs) as pool:
            while waiting or running:
                for m in [m for m in waiting if needs[m]<=built][:jobs-len(running)]:
                    waiting.remove(m);running.add(pool.submit(build,m))
                done,running=wait(running,return_when=FIRST_COMPLETED)
                for f in done:
                    m,t=f.result();built.add(m)
                    print('%3d/%d %s %.1f s'%(len(built),len(order),m,t),flush=True)
        # Replay all declarations in an environment that contains only the external imports.
        log=run([exe,*FLAGS,'--run','scripts/Replay.lean',*order],env)
        done=re.findall(r'^KERNEL_PASS modules=(\d+) constants=(\d+) theorem_declarations=(\d+)$',log,re.M)
        check(len(done)==1 and int(done[0][0])==len(order),'replay incomplete')
        axioms=set(re.findall(r'^AXIOM (\S+)$',log,re.M))
        check(axioms<=ALLOW,'replay axioms '+str(axioms))
        print('REPLAY',done[0],sorted(axioms),flush=True)
        names=sorted({n for _,n in re.findall(r'^THEOREM (\S+) (\S+)$',log,re.M)
                      if re.fullmatch(r"Stripe(?:\.[^\W\d_][\w']*)+",n) and not re.search(r'\.(?:eq|match)_\d+(?:\.|$)',n)})
        check({'Stripe.'+n for n in MAIN}<=set(names),'missing '+str({'Stripe.'+n for n in MAIN}-set(names)))
        audit=out/'Audit.lean'
        audit.write_text('import Stripe\n'+''.join('#print axioms '+n+'\n' for n in names),encoding='utf-8')
        raw=run([exe,*FLAGS,audit],env)
        used={n:sorted(x.strip() for x in s.split(',') if x.strip()) for n,s in re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]*)\]",raw)}
        used.update({n:[] for n in re.findall(r"'(\S+)' does not depend on any axioms",raw)})
        check(set(used)==set(names) and all(set(a)<=ALLOW for a in used.values()),'axiom audit')
    check(all(sha(ROOT/f)==h for f,h in sources.items()),'sources changed during the check')
    result.update(status='PASS',seconds=round(time.monotonic()-t0),
                  replay=dict(constants=int(done[0][1]),theorem_declarations=int(done[0][2]),axioms=sorted(axioms)),
                  audited_theorems=len(names),main_theorems={n:used['Stripe.'+n] for n in MAIN},sources=sources)
    target_json.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('PASS',count,'theorems in',len(order),'modules',result['seconds'],'s',flush=True)
if __name__=='__main__': main(Path(sys.argv[1]) if len(sys.argv)>1 else Path('proof-check.json'))
