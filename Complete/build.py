"""Typeset a local draft by default. Refresh both tracked files only at a milestone."""
import argparse
import hashlib
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SMOOTH = ROOT / "Smooth-Case"
BUILD = HERE / "build"
NAME = "Morrison-Kawamata-Threefolds"
PDF = BUILD / (NAME + ".pdf")
HTML = BUILD / "Proof.html"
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
    r"\cite[\S1]{Red}": r"the opening discussion in Chapter~\ref{ch:R}",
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


def edition_sources():
    """Assemble the exact inputs in memory, also when testing a build for staleness."""
    files = {name: (HERE / (name + ".tex")).read_text() for name in ("volume", "title", "route")}
    files["preamble"] = (SMOOTH / "main.tex").read_text().split(r"\begin{document}")[0]
    items = {}
    bibliography((SMOOTH / "refs.tex").read_text(), items)
    for letter, stem in NOTES.items():
        files[letter] = note(letter, stem, items)
    bib = r"\begin{thebibliography}{999}\small\raggedright" + "\n\n"
    files["references"] = bib + "\n\n".join(items.values()) + "\n\n" + r"\end{thebibliography}" + "\n"
    for name in ("notation", "order"):
        files[name] = (SMOOTH / (name + ".tex")).read_text()
    for name in re.findall(r"\\input\{(chapters/[^{}]+)\.tex\}", files["order"]):
        text = (SMOOTH / (name + ".tex")).read_text()
        text = text.replace("The draft is intended for independent verification and uses no reduction",
                            "The proof in Chapters 1--25 uses no reduction")
        text = text.replace(r"The companion manuscript \emph{Reduction to the smooth simply connected case in dimension three}",
                            r"Chapter~\ref{ch:R}")
        text = text.replace("The argument here does not settle that question in general.",
                            r"Chapter~\ref{ch:Q} treats smooth targets for minimal threefolds.")
        files[name] = text
    return files


def edition_digest(files):
    """Refuse to match old labels, pages or review results to new TeX."""
    digest = hashlib.sha256()
    for name, source in sorted(files.items()):
        actual = (BUILD / (name + ".tex")).read_bytes()
        if actual != source.encode("utf-8"):
            raise ValueError(f"Stale draft input {name}.tex. Run python3 Complete/build.py")
        digest.update(name.encode("utf-8") + b"\0" + hashlib.sha256(actual).digest())
    for ext in (".aux", ".toc", ".pdf"):
        digest.update(hashlib.sha256(PDF.with_suffix(ext).read_bytes()).digest())
    return digest.hexdigest()


STAMP = BUILD / "Edition.sha256"


def prepare():
    BUILD.mkdir(exist_ok=True)
    STAMP.unlink(missing_ok=True)
    (BUILD / "chapters").mkdir(exist_ok=True)
    files = edition_sources()
    for name, source in files.items():
        (BUILD / (name + ".tex")).write_bytes(source.encode("utf-8"))
    print("Prepared Chapters 1–25, R, S, Q and",
          files["references"].count(r"\bibitem{"), "references.")
    return files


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
    print(re.search(r"Output written on .*?\(\d+ pages.*", log)[0])
    print(PDF)


def milestone(check_only):
    """Generate and validate the pair from one build before touching the root."""
    for script in (HERE / "check.py", ROOT / "Review/check_routes.py", ROOT / "Website/build.py"):
        subprocess.run([sys.executable, str(script)], cwd=ROOT, check=True)

    changed = [path for path in (PDF, HTML)
               if not (ROOT / path.name).is_file()
               or (ROOT / path.name).read_bytes() != path.read_bytes()]
    if not changed:
        print("The milestone PDF and reader match the draft.")
        return
    names = ", ".join(path.name for path in changed)
    if check_only:
        raise SystemExit("The draft differs from the milestone: " + names)
    with tempfile.TemporaryDirectory(dir=BUILD) as work:
        for path in changed:
            shutil.copyfile(path, Path(work) / path.name)
        for path in changed:
            (Path(work) / path.name).replace(ROOT / path.name)
    print("Updated milestone files for review: " + names)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--milestone", action="store_true",
                      help="check the volume and reader, then refresh the root pair")
    mode.add_argument("--check-milestone", action="store_true",
                      help="compare the rebuilt pair with the root files without replacing them")
    parser.add_argument("--require-review", action="store_true",
                        help="require a current mathematical review of every node before proceeding")
    args = parser.parse_args()
    sources = prepare()
    compile_volume()
    STAMP.write_text(edition_digest(sources) + "\n")
    review = [sys.executable, str(ROOT / "Review/recheck.py"), "--export"]
    if args.require_review:
        review.append("--check-final")
    sys.stdout.flush()
    status = subprocess.run(review, cwd=ROOT).returncode
    if status:
        raise SystemExit(status)
    if args.milestone or args.check_milestone:
        milestone(args.check_milestone)
