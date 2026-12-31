"""Quick single-file checker. For a clean checked build run verify.py."""
import os
import sys
import subprocess
import pathlib
import json
root = pathlib.Path(__file__).resolve().parents[1]
pins = json.loads((root/'lake-manifest.json').read_text(encoding='utf-8'))
tc = root.joinpath("lean-toolchain").read_text().strip()
local = pathlib.Path.home()/'.elan'/'toolchains'/tc.replace('/','--').replace(':','---')
exe = local / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
flags = ['-j1', '--trust=0', '-DwarningAsError=true']

def lean_env(target):
    libs = [root/'.lake'/'packages'/p['name']/'.lake'/'build'/'lib'/'lean' for p in pins['packages']]
    return dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in [target,*libs,local/'lib'/'lean'] if p.is_dir()))

def command(f, target, strict=True):
    src = (root / f).resolve()
    obj = target/src.relative_to(root).with_suffix('.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    return [str(exe), *(flags if strict else flags[:2]), '--root='+str(root), '-o',str(obj),str(src)]

if __name__ == '__main__':
    target = root/'.lake'/'build'/'lib'/'lean'
    strict = '--dev' not in sys.argv
    for f in sys.argv[1:]:
        if f.startswith('--'): continue
        cmd = command(f, target, strict)
        code = subprocess.run(cmd, env=lean_env(target),cwd=root).returncode
        if code: sys.exit(code)
        print('OK',f,flush=True)
