"""Compile main.tex and supplement.tex in a temporary folder and copy the PDFs back.

Needs pdfLaTeX and BibTeX with REVTeX 4.2.
"""
from pathlib import Path
import os, re, shutil, subprocess, sys, tempfile

HERE = Path(__file__).resolve().parent
TEX, BIB = shutil.which('pdflatex'), shutil.which('bibtex')
if not TEX or not BIB:
    sys.exit('Install a TeX distribution with pdfLaTeX, BibTeX and REVTeX 4.2.')
ENV = dict(os.environ, SOURCE_DATE_EPOCH='1798675200', FORCE_SOURCE_DATE='1')


def run(cmd, work):
    r = subprocess.run(cmd, cwd=work, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        sys.exit(r.stdout.decode(errors='replace')[-3000:])


with tempfile.TemporaryDirectory(prefix='tex_') as tmp:
    work = Path(tmp)
    for f in [*HERE.glob('*.tex'), HERE / 'references.bib']:
        shutil.copyfile(f, work / f.name)
    shutil.copytree(HERE / 'figures', work / 'figures', ignore=shutil.ignore_patterns('*.py', '__pycache__'))
    for name in ('main', 'supplement'):
        tex = [TEX, '-interaction=nonstopmode', '-halt-on-error', name + '.tex']
        for cmd in (tex, [BIB, name], tex, tex):
            run(cmd, work)
        log = (work / (name + '.log')).read_text(errors='replace')
        bad = re.findall(r'.*(?:undefined|multiply defined|Overfull).*', log)
        if bad:
            sys.exit(name + '\n' + '\n'.join(bad))
        for ext in ('.pdf', '.bbl'):
            shutil.copyfile(work / (name + ext), HERE / (name + ext))
        print(re.findall(r'Output written on.*', log)[-1])
