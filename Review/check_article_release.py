"""Exercise the real three-paper release gate on a temporary stronger hypothesis.

Run after the final review with the build dependencies installed. No simulated
review is ever recorded. Both the input change and all builds use a private copy.
"""
import csv
from io import StringIO
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROTECTED = ("Morrison-Kawamata-Threefolds.pdf", "Proof.html", "Review/Articles/ReviewLog.jsonl")


def run(directory, *args, reject=False):
    result = subprocess.run([sys.executable, *args], cwd=directory, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if reject:
        if result.returncode == 0 or "Incomplete current mathematical review" not in result.stdout:
            raise RuntimeError("Expected a review rejection after compilation.\n" + result.stdout[-2000:])
    elif result.returncode:
        raise RuntimeError(result.stdout[-2000:])
    return result.stdout


def exercise(directory):
    for pattern in ("Papers/*.py", "Papers/*.tex", "Papers/*.md", "Smooth-Case/*.tex",
                    "Smooth-Case/chapters/*.tex", "Review/*.py", "Review/*.tex",
                    "Review/*.tsv", "Review/Articles/*.tsv", *PROTECTED):
        for path in ROOT.glob(pattern):
            dest = directory / path.relative_to(ROOT)
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(path, dest)
    source = directory / "Smooth-Case/chapters/ang.tex"
    old = "a finite measurable scalar"
    text = source.read_text()
    if text.count(old) != 1:
        raise RuntimeError("Locate the hypothesis of Lemma 20.9 again.")
    source.write_text(text.replace(old, "a bounded continuous scalar"))
    run(directory, "Papers/build.py", "--milestone", "--zip", reject=True)
    if (directory / "Papers/build/Threefold-papers.zip").exists() or (directory / "Complete").exists():
        raise RuntimeError("Unexpected archive or combined volume.")
    if any((directory / path).read_bytes() != (ROOT / path).read_bytes() for path in PROTECTED):
        raise RuntimeError("The rejected build changed a publication or the journal.")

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
    print("The milestone and archive were blocked. Both root files and the journal are unchanged.")


if __name__ == "__main__":
    run(ROOT, "Review/recheck.py", "--check-final")
    with tempfile.TemporaryDirectory() as temp:
        exercise(Path(temp))
