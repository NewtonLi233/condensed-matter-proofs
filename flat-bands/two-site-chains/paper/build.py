"""Compile this REVTeX project in a new directory, then export main.pdf and main.bbl."""
from pathlib import Path
import tempfile, subprocess, shutil, sys, re
root=Path(__file__).resolve().parent
engine=shutil.which('pdflatex')
bib=shutil.which('bibtex')
if not engine or not bib:sys.exit('Install a TeX distribution with pdflatex, BibTeX and REVTeX 4.2.')
def run(cmd,work):
    r=subprocess.run(cmd,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=r.stdout.decode(errors='replace')
    if r.returncode:
        print(out[-3500:])
        sys.exit(r.returncode)
    return out
with tempfile.TemporaryDirectory(prefix='prl_letter_') as tmp:
    work=Path(tmp)
    for source in [*root.glob('*.tex'),root/'references.bib']:
        shutil.copyfile(source,work/source.name)
    (work/'figures').mkdir()
    mode=[]
    for i in (1,2):
        name=f'figures/fig{i}.pdf'
        if (root/name).exists():
            shutil.copyfile(root/name,work/name)
            mode.append('figure')
        else:mode.append('table')
    print('Display modes',mode)
    cmd=[engine,'-interaction=nonstopmode','-halt-on-error','-file-line-error','main.tex']
    run(cmd,work)
    report=run([bib,'main'],work)
    run(cmd,work)
    run(cmd,work)
    log=(work/'main.log').read_text(errors='replace')
    warnings=[x for x in log.splitlines() if 'Warning:' in x or 'Overfull' in x or 'Underfull' in x]
    print('\n'.join(warnings+[x for x in report.splitlines() if x.startswith('Warning--')]))
    if re.search(r'undefined (?:references|citations)|Citation .* undefined|Reference .* undefined|multiply defined|Overfull \\[hv]box',log,re.I):
        sys.exit('Check citations, labels or display sizes. Previous output preserved.')
    for f in ('main.bbl','main.pdf'):
        shutil.copyfile(work/f,root/f)
    print(next(x for x in log.splitlines() if x.startswith('Output written on')))
