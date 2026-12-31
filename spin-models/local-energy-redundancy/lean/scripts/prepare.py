"""Populate a private Lake project from the lockfile, then request the exact mathlib cache subset.

With no --seed this fetches pinned commits from the public repositories. A
previously populated project may be used as a local source with --seed PATH.
No source files in the seed are edited. Re-run after an interrupted fetch.
"""
from pathlib import Path
import subprocess, os, sys, argparse, json, time, re
import lean, verify

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--seed',type=Path,help='Optional root of an existing compatible Lean project')
    a=p.parse_args()
    root=lean.root
    env=dict(os.environ,GIT_TERMINAL_PROMPT='0')
    def run(cmd,check=True):
        return subprocess.run(list(map(str,cmd)),check=check,cwd=root,env=env)
    def git(path,*args):
        run(['git','-c','core.longpaths=true','-c','core.autocrlf=false','-C',path,*args])
    pkgs=root/'.lake/packages'
    pkgs.mkdir(exist_ok=True,parents=True)
    for item in lean.pins['packages']:
        name,rev,url=item['name'],item['rev'],item['url']
        if not url.startswith('https://github.com/'):raise ValueError('Unexpected remote')
        to=pkgs/name
        if not (to/'.git').is_dir():
            if to.exists() and any(to.iterdir()):raise FileExistsError(to)
            if a.seed:
                src=(a.seed.resolve()/'.lake/packages'/name).resolve(strict=True)
                verify.check(verify.git(src,'rev-parse','HEAD')==rev,'Wrong seed revision '+name)
                git(root,'clone','--quiet','--no-checkout','--local',src,to)
                git(to,'remote','set-url','origin',url)
                git(to,'checkout','--quiet','--detach',rev)
            else:
                to.mkdir(exist_ok=True)
                git(to,'init','--quiet')
                git(to,'remote','add','origin',url)
        origin=verify.git(to,'remote','get-url','origin')
        verify.check(origin.removesuffix('.git')==url.removesuffix('.git'),'Different origin '+name)
        ready=subprocess.run(['git','-C',str(to),'rev-parse','--verify','HEAD'],
                             text=True,capture_output=True)
        if ready.returncode:
            if subprocess.run(['git','-C',str(to),'cat-file','-e',rev],capture_output=True).returncode:
                git(to,'fetch','--no-tags','--depth=1','origin',rev)
            git(to,'checkout','--quiet','--detach',rev)
        verify.check(verify.git(to,'rev-parse','HEAD')==rev,'Checkout mismatch '+name)
        # The release asset used by the mathlib cache is resolved by tag.
        if name == 'proofwidgets':
            tag=item['inputRev']
            if not re.fullmatch(r'v\d+\.\d+\.\d+',tag):raise ValueError('Unexpected tag')
            if tag not in verify.git(to,'tag','--points-at','HEAD').splitlines():
                git(to,'fetch','--no-tags','--depth=1','origin','refs/tags/'+tag+':refs/tags/'+tag)
            verify.check(verify.git(to,'rev-list','-1',tag)==rev,'Tag revision')
        print(name,rev,flush=True)
    verify.deps()
    _,_,mods=verify.discover()
    if not (pkgs/'proofwidgets'/'.lake'/'build'/'js').is_dir():
        run(['lake','-v','build','proofwidgets:release'],check=False)
    for attempt in range(3):
        result = run(['lake','exe','cache','get',*mods],check=False)
        if result.returncode==0: break
        if attempt==2: result.check_returncode()
        print('Retrying cache retrieval after a failed attempt',flush=True)
        # A temporary release-download failure can leave the mathlib cache untouched.
        if not (pkgs/'proofwidgets'/'.lake'/'build'/'js').is_dir():
            run(['lake','-v','build','proofwidgets:release'],check=False)
        time.sleep(3)
    print('Prepared',len(mods),'direct mathlib imports')
if __name__=='__main__': main()
