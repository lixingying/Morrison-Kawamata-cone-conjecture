"""Build self-contained AMS papers. Draft outputs stay under Papers/build/."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

from manuscripts import BUILD, NAMES, ROOT, papers
from snapshot import STAMP, save

ENV = dict(os.environ, SOURCE_DATE_EPOCH="1797465600", FORCE_SOURCE_DATE="1", TZ="UTC")


def compile_paper(article):
    article.out.mkdir(parents=True, exist_ok=True)
    source = article.out / "main.tex"
    source.write_text(article.source, encoding="utf-8")
    cmd = ["latexmk", "-pdf", "-g", "-halt-on-error", "-file-line-error",
           "-interaction=nonstopmode", "-jobname=" + article.pdf.stem, "main.tex"]
    report = article.out / "compile.txt"
    with report.open("w") as out:
        result = subprocess.run(cmd, cwd=article.out, env=ENV, stdout=out, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(report.read_text(errors="replace")[-2900:])
    log = article.pdf.with_suffix(".log").read_text(errors="replace")
    issues = [line for line in log.splitlines() if re.search(
        r"undefined|multiply defined|duplicate ignored|Missing character|Overfull|Rerun to get|Token not allowed", line)]
    if issues:
        raise ValueError(article.key + "\n" + "\n".join(issues[:35]))
    result = re.search(r"Output written on [^()]+\(\d+ pages?,\s*\d+ bytes\)\.", log)
    if not result:
        raise ValueError("No TeX output record for " + article.key)
    print(" ".join(result[0].split()), flush=True)


def compile_all(selected):
    errors = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        results = {a.key: pool.submit(compile_paper, a) for a in selected}
        for key, result in results.items():
            if result.exception():
                errors.append(f"{key}: {result.exception()}")
    if errors:
        raise SystemExit("\n".join(errors))


def run(script, *options):
    sys.stdout.flush()
    subprocess.run([sys.executable, script, *options], cwd=ROOT, check=True)


def distribution(articles, html):
    """One self-contained LaTeX file per directory and the matching reader."""
    path = BUILD / "Threefold-papers.zip"
    items = {}
    commands = []
    for paper in articles.values():
        folder = paper.pdf.stem
        for file in (paper.out / "main.tex", paper.pdf):
            items[folder + "/" + file.name] = file.read_bytes()
        commands.append(f"(cd {folder} && latexmk -pdf -halt-on-error -jobname={folder} main.tex)")
    items[articles["main"].pdf.stem + "/" + html.name] = html.read_bytes()
    items["Sources.md"] = (ROOT / "Papers" / "Sources.md").read_bytes()
    instructions = """The Morrison–Kawamata cone conjecture in dimension three

Each directory contains an English article and its complete LaTeX source.
Open Proof.html next to the main paper for offline reading and PDF page links.
The specialization paper and the paper on smooth log canonical targets cite
the main paper by number. The main argument does not use either paper.
Sources.md records the antecedents of the degree, period and descent arguments.

With TeX Live including latexmk and Latin Modern, run the following commands
from the extracted directory. The reader refers to the included printing.
A different TeX installation may produce different page breaks.

export SOURCE_DATE_EPOCH=1797465600 FORCE_SOURCE_DATE=1 TZ=UTC
"""
    items["README.txt"] = (instructions + "\n".join(commands) + "\n").encode()
    with zipfile.ZipFile(path, "w") as archive:
        for name, contents in items.items():
            info = zipfile.ZipInfo(name, date_time=(2026, 12, 17, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            archive.writestr(info, contents, compress_type=zipfile.ZIP_DEFLATED)
    with zipfile.ZipFile(path) as archive:
        if archive.namelist() != list(items) or any(archive.read(k) != v for k,v in items.items()):
            raise ValueError("Invalid distribution archive")
    print("Checked", path)


def milestone(publications, check_only):
    changed = [p for p in publications if not (ROOT / p.name).is_file()
               or p.read_bytes() != (ROOT / p.name).read_bytes()]
    if not changed:
        print("Both root PDFs and the reader match the checked drafts.")
        return
    if check_only:
        raise SystemExit("Root files differ from the checked drafts: " + ", ".join(p.name for p in changed))
    with tempfile.TemporaryDirectory(dir=BUILD) as work:
        for p in changed:
            shutil.copyfile(p, Path(work) / p.name)
        for p in changed:
            (Path(work) / p.name).replace(ROOT / p.name)
    print("Updated", ", ".join(p.name for p in changed))
    milestone(publications, True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--only", choices=NAMES, help="compile one PDF draft without the reader")
    mode.add_argument("--milestone", action="store_true", help="update the two root PDFs and the reader after review")
    mode.add_argument("--check-milestone", action="store_true", help="rebuild and compare, leaving the root untouched")
    parser.add_argument("--zip", action="store_true", help="package all three articles, sources and reader")
    args = parser.parse_args()
    if args.only and args.zip:
        parser.error("The archive requires all three articles. Omit --only.")
    articles = papers()
    STAMP.unlink(missing_ok=True)
    if args.only:
        compile_paper(articles[args.only])
        return
    release = args.milestone or args.check_milestone
    compile_all(articles.values())
    from check import check_all
    from compare import compare
    compare(check_all(articles))
    save(articles)
    flags = ["--export"]
    if release or args.zip:
        flags.append("--check-final")
    run("Review/recheck.py", *flags)
    run("Website/build.py")
    pdf = articles["main"].pdf
    html = pdf.with_name("Proof.html")
    if release or args.zip:
        # The reader runs a separate build. Recheck before changing any deliverable.
        run("Review/recheck.py", "--check-final")
    if args.zip:
        distribution(articles, html)
    if release:
        milestone((pdf, html, articles["Q"].pdf), args.check_milestone)


if __name__ == "__main__":
    main()
