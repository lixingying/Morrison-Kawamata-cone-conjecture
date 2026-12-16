# Building the manuscripts from Git

The repository tracks the LaTeX sources, review notes, verification scripts
and Lean project. Only the current combined PDF is tracked. Other PDF files,
intermediate build products and distribution archives stay local.

## Complete English volume

From the repository root run `python3 Complete/build.py` with Python 3.9+
and TeX Live including latexmk, TikZ, Latin Modern and Source Sans. This
typesets a local draft under `Complete/build/` directly from
the smooth manuscript and the three notes. It does not use their local
PDFs. `Complete/build/` holds the generated TeX, labels, contents and logs.
The date is fixed for this edition in `volume.tex` and the build environment.

For the separate navigation and coverage test, install `pypdf` and
`pypdfium2` in a Python environment, then run `python3 Complete/check.py`.
It compares the source counts with the PDF destinations and text, checks
the page numbers of labels and contents entries, and resolves internal
links. It does not check external sources or mathematical correctness.

## Offline reader

Opening [Proof.html](Proof.html) requires no installation or server. To rebuild it,
first run the volume build above. Use Python 3.9+ with `pypdf` and `pypdfium2`
(tested with 6.21.4 and 5.13.0), and Node.js 22.12+ with npm.

```sh
npm ci --prefix Website --ignore-scripts --no-audit --no-fund
python3 Website/build.py --zip
python3 Website/build.py --check
```

The locked npm packages are needed only for building. The generated page
embeds the reader, the citation map, all four manuscripts, seven Lean files,
KaTeX and local fonts. The optional archive contains the HTML and the
combined PDF. It is ignored by Git. The check compares a fresh build to
the local draft HTML without updating it. See [the editorial conventions](Website/README.md)
when updating a chapter, title, reading link or Lean companion.

## Review and milestones

See [the audit procedure](Review/Rechecking.md) for the dependency checks,
journal and complete review rounds. Draft builds produce the combined PDF and
reader under `Complete/build/`. The root pair stays at the last milestone.
The builder checks its inputs against the fresh TeX compilation. A changed
graph can require review and an update to the direct dependencies before
the review export runs.

```sh
python3 Complete/build.py
python3 Website/build.py
python3 Review/recheck.py --export
python3 Complete/build.py --require-review --check-milestone
```

A difference from the last milestone or an incomplete global recheck
fails the last command. For an approved milestone run
`python3 Complete/build.py --require-review --milestone` in an environment
with the PDF and website dependencies installed. Commit the new combined
PDF and reader together. Other generated documents remain local.

## Manuscripts and review notes

Run these commands from the repository root in a fresh checkout with TeX
Live, including Latin Modern and Source Sans. They produce the file names
used in the reading guides. Running them in an existing checkout will
replace any PDFs with the same names.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -jobname=Threefold-Cone-Argument main.tex
(
  cd Smooth-Case &&
  latexmk -pdf -interaction=nonstopmode -halt-on-error -jobname=Smooth-Threefolds main.tex
)
(
  cd Review &&
  latexmk -pdf -interaction=nonstopmode -halt-on-error *.tex
)
```

Each file in `Review/*.tex` also compiles independently. The bibliographies
for the two books are included in their respective `refs.tex` files.
Keep `Smooth-Case/notation.tex` with the main source. It supplies the
notation shared across chapters. The [revision guide](Review/Revision.md)
identifies the four current manuscripts and the links between them.

## Verification

Run the algebraic checks with Python 3.9 or later.

```sh
python3 Review/check_identities.py
python3 Smooth-Case/check_smooth.py
```

The [Lean guide](Review/DualRay.md) describes the hypotheses of the formal
convex argument and the commands to run from `Review/`. That directory
contains the pinned Lean toolchain and mathlib revision.

The two limits in Lemma 7.19 and the scale calculation for Proposition 7.20 are in
`Review/JointScale.lean`. In `Review/`, with the pinned packages and
precompiled mathlib available, run

```sh
lake env lean -DwarningAsError=true JointScale.lean
```

The file prints the axiom dependencies of its twelve lemmas. It is a
standalone Lean file. The default Lake target is still `DualRay`.

## Replaying the 190-page audit

The tag `smooth-190-audit` identifies the proof version used for the
chapter notes and dependency tables. Replay it in a freshly extracted
directory. The script checks source digests, and the working text has
changed since the audit.

```sh
audit_dir=$(mktemp -d)
git archive smooth-190-audit | tar -x -C "$audit_dir"
(
  cd "$audit_dir/Review/Verification-190/Logic" &&
  python3 check.py --root "$audit_dir" --test --check-tables &&
  python3 diagram.py --check
)
```

These commands check the frozen records, including the two issues they
report. They do not certify the revised arguments. A local copy of all
41 original inputs, including the PDFs and the old source archive, is in
`Review/Verification-190/Frozen-inputs.zip`. Like the other distribution
archives, this copy is outside Git.

## Earlier sources

Use `git tag --list 'tex-*'` to find standalone source snapshots.
The tag `tex-smooth-196-early` corresponds to the earlier 196-page draft
in `Review/Smooth-196.zip`. The later revision is `tex-smooth-196`.
To compare the two without switching branches, run

```sh
git diff tex-smooth-196-early tex-smooth-196 -- chapters/
```
