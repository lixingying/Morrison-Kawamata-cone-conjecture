"""Typeset one volume from the four current manuscripts. Requires TeX Live."""
from pathlib import Path
import os
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SMOOTH = ROOT / "Smooth-Case"
BUILD = HERE / "build"
NAME = "Morrison-Kawamata-Threefolds"
PDF = ROOT / (NAME + ".pdf")
NOTES = {
    "R": "Reduction-to-the-Smooth-Case",
    "S": "Specialization-of-Movable-Cones",
    "Q": "Smooth-Log-Canonical-Targets-in-Dimension-Three",
}
# Replace references to a stand-alone companion by live internal links.
REDUCTION = {
    r"\cite[Lemmas~5--6]{Red}": r"Lemmas~\ref{R:liftall} and~\ref{R:opens}",
    r"\cite[Lemma~5]{Red}": r"Lemma~\ref{R:liftall}",
    r"\cite[Lemma~6]{Red}": r"Lemma~\ref{R:opens}",
    r"\cite[\S2]{Red}": r"Section~\ref{R:smooth:S3}",
    r"\cite[Proposition~11]{Red}": r"Proposition~\ref{R:smooth:transfer}",
    r"Proposition~11 there": r"Proposition~\ref{R:smooth:transfer}",
    r"the degree criterion of that note": r"the degree criterion of Chapter~\ref{ch:R}",
    r"\cite[Proposition~10]{Red}": r"(Proposition~\ref{R:smooth:finite})",
}


def bibliography(text, items):
    start = text.index(r"\begin{thebibliography}")
    end = text.index(r"\end{thebibliography}", start)
    block = text[start:end].splitlines()[1:]
    for line in block:
        if not line.strip():
            continue
        key = re.fullmatch(r"\\bibitem\{([^}]+)\} .+", line).group(1)
        if key == "Red":
            continue
        if items.setdefault(key, line) != line:
            raise ValueError(f"Resolve two different entries for {key}")


def note(letter, stem, items):
    source = (ROOT / "Review" / (stem + ".tex")).read_text()
    bibliography(source, items)
    head, body = source.split(r"\begin{document}")
    definitions = head.split(r"\hypersetup{pdftitle=", 1)[1].split("\n", 1)[1]
    body = body.split(r"\begin{thebibliography}")[0].strip()
    title, body = body.split("\n", 1)
    if not title.startswith(r"\notetitle{"):
        raise ValueError(stem)
    # Local labels are not unique across the articles. Keep all aliases.
    body = re.sub(r"\\(?:label|ref|eqref|pageref)\{",
                  lambda m: m[0] + letter + ":", body)
    for old, new in REDUCTION.items():
        body = body.replace(old, new)
    body = body.replace(r"Completion of Theorem~\ref{Q:q:main} and proof of Corollary~\ref{Q:q:conditional}",
                        r"Conclusion of Theorem~\ref{Q:q:main} and Corollary~\ref{Q:q:conditional}")
    if "{Red}" in body:
        raise ValueError(f"Unmapped reference to Chapter R in {stem}")
    return definitions + "\n" + body.strip() + "\n"


def prepare():
    BUILD.mkdir(exist_ok=True)
    for name in ["volume", "title", "route"]:
        shutil.copyfile(HERE / (name + ".tex"), BUILD / (name + ".tex"))
    preamble = (SMOOTH / "main.tex").read_text().split(r"\begin{document}")[0]
    (BUILD / "preamble.tex").write_text(preamble)
    items = {}
    bibliography((SMOOTH / "refs.tex").read_text(), items)
    for letter, stem in NOTES.items():
        (BUILD / (letter + ".tex")).write_text(note(letter, stem, items))
    bib = r"\begin{thebibliography}{999}\small\raggedright" + "\n\n"
    bib += "\n\n".join(items.values()) + "\n\n" + r"\end{thebibliography}" + "\n"
    (BUILD / "references.tex").write_text(bib)
    # Use the actual chapter order and bodies. The smooth part keeps its numbering.
    for name in ["notation", "order"]:
        shutil.copyfile(SMOOTH / (name + ".tex"), BUILD / (name + ".tex"))
    (BUILD / "chapters").mkdir(exist_ok=True)
    for name in re.findall(r"\\input\{(chapters/[^{}]+\.tex)\}", (SMOOTH / "order.tex").read_text()):
        text = (SMOOTH / name).read_text()
        text = text.replace("The draft is intended for independent verification and uses no reduction",
                            "The proof in Chapters 1--25 uses no reduction")
        text = text.replace(r"The companion manuscript \emph{Reduction to the smooth simply connected case in dimension three}",
                            r"Chapter~\ref{ch:R}")
        text = text.replace("The argument here does not settle that question in general.",
                            r"Chapter~\ref{ch:Q} treats smooth targets for minimal threefolds.")
        # Keep a heading, its destination and the first line on the same page.
        for anchor in (r"\section{A jet determinant in characteristic zero}",
                       r"\section{Coordinates over the interior}",
                       r"\begin{theorem}\label{dominant:T2}"):
            text = text.replace(anchor, "\\Needspace{5\\baselineskip}\n" + anchor)
        (BUILD / name).write_text(text)
    print(f"Prepared Chapters 1–25, R, S, Q and {len(items)} references.")


def compile_volume():
    env = os.environ.copy()
    env.update(SOURCE_DATE_EPOCH="1797292800", FORCE_SOURCE_DATE="1", TZ="UTC")
    command = ["latexmk", "-pdf", "-g", "-halt-on-error", "-file-line-error",
               "-interaction=nonstopmode", "-jobname=" + NAME, "volume.tex"]
    with (BUILD / "compile.txt").open("w") as out:
        result = subprocess.run(command, cwd=BUILD, env=env, stdout=out,
                                stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit((BUILD / "compile.txt").read_text(errors="replace")[-2700:])
    log = (BUILD / (NAME + ".log")).read_text(errors="replace")
    issues = [s for s in log.splitlines() if re.search(
        r"undefined|multiply defined|duplicate ignored|Missing character|Overfull|Rerun to get", s)]
    if issues:
        raise SystemExit("\n".join(issues[:25]))
    out = BUILD / (NAME + ".pdf")
    print(re.search(r"Output written on .*?\(\d+ pages.*", log)[0])
    if not PDF.exists() or PDF.read_bytes() != out.read_bytes():
        shutil.copyfile(out, PDF.with_suffix(".pdf.tmp"))
        PDF.with_suffix(".pdf.tmp").replace(PDF)
    print(PDF)


if __name__ == "__main__":
    prepare()
    compile_volume()
