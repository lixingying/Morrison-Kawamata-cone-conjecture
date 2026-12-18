# Building the manuscripts from Git

## Current articles

Use Python 3.9 or later with `pypdf` and `pypdfium2`, TeX Live with
`latexmk`, Latin Modern, `xcolor` and the AMS packages, and Node.js 22.12 or later
with npm.
The [offline reader](Proof.html) itself only needs a browser.

From the repository root, install the locked web dependencies once and
build the three articles.

```sh
npm ci --prefix Website --ignore-scripts --no-audit --no-fund
python3 Papers/build.py
python3 -m unittest Papers.test_printing
```

The last command checks the text under the repository and email links
in the three PDFs. The output directories under `Papers/build/` are `main/`, `S/` and `Q/`.
Each contains a portable `main.tex` and its PDF. The main directory also
contains `Proof.html`. After a complete review the `--zip` flag packs these seven files,
the [source register](Papers/Sources.md) and compilation instructions in
`Papers/build/Threefold-papers.zip`.

For a single PDF draft, run `python3 Papers/build.py --only main`
or substitute `S` or `Q`. This command only needs Python and TeX.
It invalidates the review snapshot until all three articles are rebuilt.
The full build checks cross-references, PDF destinations, the comparison
with the original mathematical sources, the dependency graph, and the HTML and its math.
See the [article comparison](Papers/README.md).

## Offline reader

After the main PDF build, run the following commands to rebuild the
[reader](Website/README.md) on its own, optionally zip the reading pair
and check that the local HTML matches a fresh build.

```sh
python3 Website/build.py --zip
python3 Website/build.py --check
```

The two-file archive is `Papers/build/main/Threefold-Reading-Edition.zip`.
An optional end-to-end test requires a local Chrome installation and the
`playwright` Node package. Run `node Website/test-reader.cjs` for the
draft or `node Website/test-reader.cjs Proof.html` for the root pair.

## Milestones and review history

Draft builds leave the tracked publications in the repository root untouched.
At a milestone, the first command updates the main PDF, its reader and
[the PDF on smooth targets](Smooth-Log-Canonical-Targets-in-Dimension-Three.pdf).
The second rebuilds and compares all three without changing the root files.

```sh
python3 Papers/build.py --milestone --zip
python3 Papers/build.py --check-milestone
```

These commands and both archive options require a successful replay of
the [article review](Review/Rechecking.md) and current comparisons for all
three abstracts. Mathematical revisions require a fresh complete round
except for the [Section 8.4 release](Review/Rechecking.md#section-84-release).
A change of contact details requires a new checked printing.
A draft build updates the queue without granting passes. The specialization
PDF and the generated archives stay local. Compare PDF bytes with the same
TeX toolchain.

```sh
python3 Review/articles.py
python3 Review/recheck.py --export
python3 Review/recheck.py --abstracts
python3 -m unittest discover -s Review -p 'test_*.py'
python3 Review/recheck.py --check-final
python3 Review/check_article_release.py
```

The last command runs isolated builds with changed email order, an
incorrect normalization in the main abstract and a stronger mathematical
hypothesis. See [the three checks](Review/Rechecking.md#what-a-change-reopens)
for the expected outcomes and how to update one abstract.

The historical volume and reader remain at `threefolds-226`. No build
of that volume is used. The legacy `Complete/build.py` command forwards
to `Papers/build.py`.

## Earlier manuscripts and review notes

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
identifies the four texts in the combined volume and the links between them.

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
