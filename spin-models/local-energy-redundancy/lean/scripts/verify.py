"""Clean Lean source build, public-axiom inspection and kernel replay (Python 3.10+).
Run 'lake exe cache get ...' first as described in README.md. No network access here.
"""
from __future__ import annotations
import sys, os, datetime as dt, hashlib, json, re, subprocess, tempfile, time
from pathlib import Path
import argparse
import lean

ROOT=lean.root
ALLOW={'propext','Classical.choice','Quot.sound'}
EXTRA=['LEL','LEL.Model','LEL.HexResults','LEL.Criterion']
MAIN=['LEL.null_iff_balanced','LEL.single_torus_test','LEL.dimension_sum','LEL.exact_C6',
      'LEL.exact_D6','LEL.overlap_rate_error','LEL.overlap_rate_iff','LEL.connected_D6',
      'LEL.foelner_log_rate','LEL.thin_log_rate','LEL.C6_exponent','LEL.D6_scaled_fraction',
      'LEL.orbit_covariance_nullity','LEL.dim_thirty_seven','LEL.connected_spectrum',
      'LEL.unrestricted_spectrum','LEL.one_group_connected_spectrum','LEL.one_group_unrestricted_spectrum',
      'LEL.dilute_realization','LEL.spoked_realization','LEL.pair_overlap_rate_error',
      'LEL.pair_overlap_rate_iff','LEL.positive_iff_pair','LEL.null_iff_thermodynamic',
      'LEL.NullEnergy.foelner_uniform','LEL.C6_scaled_fraction','LEL.D6_covariance']
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')
def check(cond,msg):
    if not cond: raise RuntimeError(msg)
def strip(s):
    depth=i=0; code=[]
    while i<len(s):
        if s.startswith('/-',i): depth+=1; i+=2; code.append(' ')
        elif depth and s.startswith('-/',i): depth-=1; i+=2
        elif not depth and s.startswith('--',i):
            j=s.find('\n',i); i=len(s) if j<0 else j
        else:
            if not depth or s[i]=='\n': code.append(s[i])
            i+=1
    check(not depth,'Unclosed comment')
    return ''.join(code)
def discover(partial=False):
    paths={'.'.join(f.relative_to(ROOT).with_suffix('').parts):f for f in (ROOT/'LEL').rglob('*.lean')}
    if (ROOT/'LEL.lean').exists(): paths['LEL']=ROOT/'LEL.lean'
    if partial:
        paths={k:p for k,p in paths.items() if (ROOT/'.lake/build/lib/lean'/p.relative_to(ROOT).with_suffix('.olean')).exists()}
    else:
        check(set(EXTRA)<=paths.keys(),'Missing entry module')
    order=[]; sources={}; active=set(); ext=set()
    def visit(mod):
        if mod in order: return
        check(mod not in active, 'Import cycle '+mod)
        active.add(mod)
        p=paths[mod]
        code=strip(p.read_text(encoding='utf-8-sig'))
        hit=re.search(r'\b(sorry|admit|sorryAx|axiom|axioms|constant|unsafe|partial|opaque|extern|native_decide|implemented_by|run_tac|run_cmd|run_elab|macro_rules|syntax|elab|initialize|set_option|lean_declaration|ofReduceBool|ofReduceNat)\b|#\w+',code)
        check(not hit, f'Unexpected source construct in {mod} {hit}')
        imports=re.findall(r'^\s*import\s+([\w.]+)\s*$',code,re.M)
        check(len(imports)==len(re.findall(r'^\s*import\b',code,re.M)), 'Parse imports '+mod)
        for dep in imports:
            if dep.startswith('LEL.'): visit(dep)
            elif dep.startswith('Mathlib.'): ext.add(dep)
            else: raise ValueError('Unknown import '+dep)
        names=re.findall(r'^\s*(?:@\[[^\]]+\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+([\w.\']+)',code,re.M)
        sources[mod]=dict(path=p.relative_to(ROOT).as_posix(),sha256=sha(p),imports=imports,source_theorems=names,
                          lines=len(p.read_text(encoding='utf8').splitlines()))
        order.append(mod); active.remove(mod)
    if partial:
        for m in sorted(paths): visit(m)
    else:
        visit('LEL')
        check(set(paths)==set(order), 'Orphan proof files '+str(set(paths)-set(order)))
    return order,sources,sorted(ext)
def git(d,*args):
    return subprocess.check_output(['git','--no-optional-locks','-C',str(d),*args],encoding='utf8').strip()
def deps():
    out={}
    for dep in lean.pins['packages']:
        d=ROOT/'.lake/packages'/dep['name']
        rev=git(d,'rev-parse','HEAD')
        check(rev==dep['rev'], 'Incorrect pin '+dep['name'])
        changes=git(d,'status','--porcelain','--untracked-files=no','--','*.lean','*.toml','lean-toolchain','lake-manifest.json')
        check(not changes,'Modified dependency '+dep['name']+': '+changes[:80])
        out[dep['name']]=rev
    return out
def execute(cmd,target,timeout=750):
    env=lean.lean_env(target)
    env['LEAN_SYSROOT']=str(lean.local)
    start=time.perf_counter()
    p=subprocess.run(list(map(str,cmd)),env=env,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                     encoding='utf8',errors='replace',timeout=timeout)
    if p.returncode or re.search(r'\b(?:warning|error):|sorryAx',p.stdout):
        print(p.stdout[-3500:],flush=True)
        raise RuntimeError('Failure in '+str(cmd[:5]))
    return p.stdout, round(time.perf_counter()-start,3)
def replay(order,target,log):
    cmd=[lean.exe,*lean.flags,'--run','scripts/Replay.lean',*order]
    data,t=execute(cmd,target,timeout=1200)
    log.write_text(data,encoding='utf8',newline='\n')
    passed=re.findall(r'^KERNEL_PASS modules=(\d+) constants=(\d+) theorem_declarations=(\d+)$',data,re.M)
    check(len(passed)==1 and int(passed[0][0])==len(order),'Replay summary missing')
    aux=re.findall(r'^NONLOGICAL (\S+) (.*)$',data,re.M)
    ax=set(re.findall(r'^AXIOM (\S+)$',data,re.M))
    check(ax<=ALLOW,'Replay axiom list '+str(ax))
    print('REPLAY',passed[0],'axioms',sorted(ax),'time',t,flush=True)
    return dict(status='PASS',seconds=t,modules=len(order),constants=int(passed[0][1]),
                theorem_declarations_including_auxiliary=int(passed[0][2]),axioms=sorted(ax),
                nonlogical_compiler_entries=len(aux),log=log.name,log_sha256=sha(log))
def audit_public(order,target,log):
    names=[]
    for m,n in re.findall(r'^THEOREM (\S+) (\S+)$',log.read_text(encoding='utf8'),re.M):
        if re.fullmatch(r'LEL(?:\.[^\W\d_][\w\']*)+',n) and '.eq_' not in n and '.match_' not in n:
            names.append(n)
    names=sorted(set(names))
    check(set(MAIN)<=set(names),'Missing main result '+str(set(MAIN)-set(names)))
    code='import LEL\n'+'\n'.join('#print axioms '+n for n in names)+'\n'
    audit=target/'AxiomCheck.lean'
    audit.write_text(code,encoding='utf8')
    raw,t=execute([lean.exe,*lean.flags,audit],target,timeout=1800)
    named={n: [x.strip() for x in s.split(',') if x.strip()] for n,s in
           re.findall(r"'([^\s]+)' depends on axioms:\s*\[([^\]]*)\]",raw)}
    for n in re.findall(r"'([^\s]+)' does not depend on any axioms",raw): named[n]=[]
    check(set(named)==set(names),'Axiom report failed to cover '+repr(set(names)-set(named)))
    check(all(set(s)<=ALLOW for s in named.values()),'Nonstandard axiom')
    print('PUBLIC',len(names),'theorems in',t,'s',flush=True)
    return dict(seconds=t,commands=len(names),report=named)
def run():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--label',default='rebuild')
    a.add_argument('--inventory',action='store_true',help='List required external cache targets, no compilation')
    a.add_argument('--dev-replay',action='store_true',help='For development only. Recheck existing build products.')
    opt=a.parse_args()
    check(re.fullmatch('[a-zA-Z0-9_-]+',opt.label),'Invalid label')
    order,entries,ext=discover(opt.dev_replay)
    if opt.inventory:
        print('lake exe cache get '+' '.join(ext));return
    p=ROOT/'work' if opt.dev_replay else ROOT/'evidence'
    p.mkdir(exist_ok=True)
    if opt.dev_replay:
        replay(order,ROOT/'.lake/build/lib/lean',p/'devReplay.log')
        return
    version=subprocess.check_output([lean.exe,'--version'],encoding='utf8').strip()
    check('version 4.19.0,' in version,'Toolchain version')
    dependency_files=['lean-toolchain','lakefile.toml','lake-manifest.json','scripts/lean.py','scripts/Replay.lean','scripts/verify.py']
    out=dict(start_utc=utc(),lean=version,lean_executable_sha256=sha(lean.exe),
             controls={name:sha(ROOT/name) for name in dependency_files},flags=lean.flags,
             pins=deps(),external_modules=ext,modules=entries,
             source_theorems=sum(len(e['source_theorems']) for e in entries.values()),
             source_lines=sum(e['lines'] for e in entries.values()))
    with tempfile.TemporaryDirectory(prefix='lel-lean-') as tmp:
        target=Path(tmp)
        for i,k in enumerate(order,1):
            e=entries[k]; src=ROOT/e['path']
            check(sha(src)==e['sha256'],'Source changed mid-build')
            cmd=lean.command(src,target)
            raw,t=execute(cmd,target)
            e.update(seconds=t,olean_sha256=sha(Path(cmd[-2])),output=raw.strip(),status='PASS')
            print(f'{i:02d}/{len(order)} {k} {t:.2f}s',flush=True)
        log=p/(opt.label+'_kernel.log')
        out['replay']=replay(order,target,log)
        out['public']=audit_public(order,target,log)
        check(all(sha(ROOT/e['path'])==e['sha256'] for e in entries.values()),'Changed source')
        check(all(sha(ROOT/n)==h for n,h in out['controls'].items()),'Changed control')
    out.update(status='PASS',end_utc=utc())
    (p/(opt.label+'.json')).write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n',encoding='utf8',newline='\n')
    print('VERIFIED',out['source_theorems'],'source theorems in',len(order),'modules',flush=True)
if __name__=='__main__': run()
