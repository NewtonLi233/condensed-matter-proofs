"""Compile main.tex and supplement.tex in a new directory, then export the PDF and bbl files."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tempfile, subprocess, shutil, sys, re
root=Path(__file__).resolve().parent
engine=shutil.which('pdflatex')
bib=shutil.which('bibtex')
if not engine or not bib:sys.exit('Install a TeX distribution with pdflatex, BibTeX and REVTeX 4.2.')
def run(cmd,work):
    r=subprocess.run(cmd,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=r.stdout.decode(errors='replace')
    if r.returncode:raise RuntimeError(out[-3000:])
    return out
def build(name):
    with tempfile.TemporaryDirectory(prefix='stripes_') as tmp:
        work=Path(tmp)
        for source in [*root.glob('*.tex'),root/'references.bib']:shutil.copyfile(source,work/source.name)
        for folder,kind in (('figures','*.pdf'),('sections','*.tex')):
            (work/folder).mkdir()
            for f in (root/folder).glob(kind):shutil.copyfile(f,work/folder/f.name)
        cmd=[engine,'-interaction=nonstopmode','-halt-on-error','-file-line-error',name+'.tex']
        run(cmd,work)
        report=run([bib,name],work)
        for _ in range(3):run(cmd,work)
        log=(work/(name+'.log')).read_text(errors='replace')
        notes=[x for x in log.splitlines() if 'Warning:' in x or 'Overfull' in x]+[x for x in report.splitlines() if x.startswith('Warning--')]
        if re.search(r'undefined (?:references|citations)|Citation .* undefined|Reference .* undefined|multiply defined',log,re.I):
            raise RuntimeError('Check citations and labels of %s: %s'%(name,notes))
        for f in (name+'.bbl',name+'.pdf'):shutil.copyfile(work/f,root/f)
        return '\n'.join(notes+[next(x for x in log.splitlines() if x.startswith('Output written on'))])
with ThreadPoolExecutor(2) as pool:
    for text in pool.map(build,('main','supplement')):print(text)
