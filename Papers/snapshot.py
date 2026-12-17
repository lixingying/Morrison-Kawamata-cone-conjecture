"""Bind the three generated TeX sources to the printings used by the review."""
import hashlib
import json
from pathlib import Path
import re

if __package__:
    from .manuscripts import BUILD, papers, require
else:
    from manuscripts import BUILD, papers, require

STAMP = BUILD / 'Article-Printings.json'
LABEL = re.compile(r"^\\newlabel\{(?!tocindent)([^}]+)\}\{\{([^}]*)\}\{(\d+)\}.*\}\{([^{}]+)\}\{.*\}\}$", re.M)


def manifest(articles):
    require(set(articles) == {'main', 'S', 'Q'}, "All three printings are required")
    result = {}
    for name, paper in articles.items():
        source = paper.out / 'main.tex'
        require(source.read_bytes() == paper.source.encode('utf-8'),
                f"Stale typescript {name}. Run Papers/build.py")
        files = [source, paper.pdf, paper.pdf.with_suffix('.aux')]
        if name == 'main':
            files.append(paper.pdf.with_suffix('.toc'))
        for f in files:
            result[str(f.relative_to(BUILD))] = hashlib.sha256(f.read_bytes()).hexdigest()
    return result


def save(articles):
    tmp = STAMP.with_suffix('.tmp')
    tmp.write_text(json.dumps(manifest(articles), indent=2, sort_keys=True) + '\n')
    tmp.replace(STAMP)


def current():
    articles = papers()
    require(STAMP.is_file() and json.loads(STAMP.read_text()) == manifest(articles),
            "Missing or stale set of three printings. Run Papers/build.py")
    labels = {}
    for name, paper in articles.items():
        aux = paper.pdf.with_suffix('.aux').read_text()
        labels[name] = {a:(b, d) for a,b,_,d in LABEL.findall(aux)}
        require(len(labels[name]) == len(re.findall(r"^\\newlabel\{(?!tocindent)", aux, re.M)),
                ("Duplicate or unparsed labels", name))
    return {name: paper.source for name, paper in articles.items()}, labels
