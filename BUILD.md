# Building the manuscripts from Git

The repository tracks the LaTeX sources, review notes, verification scripts
and Lean project. PDF files and distribution archives stay local.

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

## Verification

Run the algebraic checks with Python 3.9 or later.

```sh
python3 Review/check_identities.py
python3 Smooth-Case/check_smooth.py
```

The [Lean guide](Review/DualRay.md) describes the hypotheses of the formal
convex argument and the commands to run from `Review/`. That directory
contains the pinned Lean toolchain and mathlib revision.

## Earlier sources

Use `git tag --list 'tex-*'` to find standalone source snapshots.
The tag `tex-smooth-196-early` corresponds to the earlier 196-page draft
in `Review/Smooth-196.zip`. The later revision is `tex-smooth-196`.
To compare the two without switching branches, run

```sh
git diff tex-smooth-196-early tex-smooth-196 -- chapters/
```
