"""Exercise all three layers of the release gate in a private checkout.

Run after the final review with the build dependencies installed. No simulated
review is ever recorded. All changes and builds use a private copy.
"""
import csv
from io import StringIO
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PUBLICATIONS = {"Morrison-Kawamata-Threefolds.pdf": "main", "Proof.html": "main",
                "Smooth-Log-Canonical-Targets-in-Dimension-Three.pdf": "Q"}
PROTECTED = (*PUBLICATIONS, "Review/Articles/ReviewLog.jsonl",
             "Review/Articles/MathFingerprints.tsv", "Review/Articles/Abstract-main.json",
             "Review/Articles/Abstract-S.json", "Review/Articles/Abstract-Q.json")


def run(directory, *args, reject=None):
    result = subprocess.run([sys.executable, *args], cwd=directory, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if reject:
        if result.returncode == 0 or reject not in result.stdout:
            raise RuntimeError("Expected a review rejection after compilation.\n" + result.stdout[-2000:])
    elif result.returncode:
        raise RuntimeError(result.stdout[-2000:])
    return result.stdout


def exercise(directory):
    for pattern in ("Papers/*.py", "Papers/*.tex", "Papers/*.md", "Smooth-Case/*.tex",
                    "Smooth-Case/chapters/*.tex", "Review/*.py", "Review/*.tex",
                    "Review/*.tsv", "Review/Articles/*.tsv", "Website/*.py", "Website/*.js",
                    "Website/*.cjs", "Website/*.html", "Website/*.tsv", "Website/*.css", *PROTECTED):
        for path in ROOT.glob(pattern):
            if not path.is_file():
                continue
            dest = directory / path.relative_to(ROOT)
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(path, dest)
    (directory / "Website/node_modules").symlink_to(ROOT / "Website/node_modules", target_is_directory=True)

    def unchanged():
        if (directory / "Papers/build/Threefold-papers.zip").exists() or (directory / "Complete").exists():
            raise RuntimeError("Unexpected archive or combined volume.")
        if any((directory / path).read_bytes() != (ROOT / path).read_bytes() for path in PROTECTED):
            raise RuntimeError("A build changed a publication or a review file.")

    # An editorial change still requires a new checked rendering, but no
    # mathematical or abstract decision. Test a real change in all three PDFs.
    template = directory / "Papers/manuscripts.py"
    text, count = re.subn(r"^EMAILS = (.+)$", r"EMAILS = tuple(reversed(\1))", template.read_text(), flags=re.M)
    if count != 1:
        raise RuntimeError("Locate the contact data again.")
    template.write_text(text)
    run(directory, "Papers/build.py")
    run(directory, "Review/recheck.py", "--check-final")
    run(directory, "Review/recheck.py", "--sync")
    for filename, article in PUBLICATIONS.items():
        local = Path("Papers/build") / article / filename
        if (directory / local).read_bytes() == (ROOT / local).read_bytes():
            raise RuntimeError("Missing new rendering for " + filename)
    unchanged()
    print("Reversed email order. The new PDF and reader retained every review.", flush=True)

    # An overclaim in the summary alone must stop the release, not flow back
    # into Theorem A or any other mathematical prerequisite.
    abstract = directory / "Papers/main-abstract.tex"
    original = abstract.read_text()
    if original.count("P^3=1") != 1:
        raise RuntimeError("Locate the normalization in the abstract again.")
    abstract.write_text(original.replace("P^3=1", "P^3=2"))
    run(directory, "Papers/build.py", "--milestone", "--zip",
        reject="main abstract-changed, S aligned, Q aligned")
    run(directory, "Review/recheck.py", "--check")
    run(directory, "Review/recheck.py", "--sync")
    run(directory, "Review/recheck.py", "--check-final", reject="main abstract-changed")
    unchanged()
    print("Changed the normalization in the abstract. Only its comparison expired.", flush=True)
    abstract.write_text(original)

    source = directory / "Smooth-Case/chapters/ang.tex"
    old = "a finite measurable scalar"
    text = source.read_text()
    if text.count(old) != 1:
        raise RuntimeError("Locate the hypothesis of Lemma 20.9 again.")
    source.write_text(text.replace(old, "a bounded continuous scalar"))
    run(directory, "Papers/build.py", "--milestone", "--zip", reject="Incomplete current mathematical review")
    unchanged()

    def preserved_table(mode):
        table = run(ROOT, "Review/articles.py", mode)
        if table != run(directory, "Review/articles.py", mode):
            raise RuntimeError(f"The test was meant to preserve the table for {mode}.")
        return table

    preserved_table("--citations")
    preserved_table("--references")
    edges = preserved_table("--edges")
    # Compute reachability independently from the review engine.
    pairs = list(csv.DictReader(StringIO(edges), delimiter="\t"))
    reached = {"20.9"}
    while True:
        more = {r["consumer"] for r in pairs if r["premise"] in reached} - reached
        if not more:
            break
        reached.update(more)
    changes = run(directory, "Review/recheck.py", "--changes")
    rows = list(csv.DictReader(StringIO(changes), delimiter="\t"))
    if (not {"Pairs-R", "Pairs-S", "Targets-Q"} <= reached or
            reached != {r["key"] for r in rows} or
            any(r["state"] != "stale" or r["unregistered_changes"] != "20.9" for r in rows)):
        raise RuntimeError("The stale set differs from the expected impact.\n" + changes)
    print(f"Changed one hypothesis with unchanged edges. All {len(rows)} affected reviews expired.")
    print("The milestone and archive were blocked. All root publications and the journal are unchanged.")


if __name__ == "__main__":
    run(ROOT, "Review/recheck.py", "--check-final")
    with tempfile.TemporaryDirectory() as temp:
        exercise(Path(temp))
