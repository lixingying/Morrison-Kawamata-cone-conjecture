# A ball estimate and the fourth period

The note is a six-page review of the size estimates used in Chapters 8, 10, 24 and 25 of the proposed smooth threefold argument. The file `FourthLength.lean` proves the metric, probabilistic and numerical implications. All declarations are in namespace `FourthLength`.

## Reproduction

The package uses Lean 4.32.2 and mathlib commit `905b95818eb32af7874a58b427f50c1711a5e96c`. From the extracted project run

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true FourthLength.lean
latexmk -pdf -interaction=nonstopmode -halt-on-error A-Ball-Estimate-and-the-Fourth-Period.tex
```

The log in `Lean-check.txt` uses that Lean executable and an existing build of this mathlib revision via `LEAN_PATH`. The SHA-256 digest of the Lean source is `d08aef6c576daa20b501b433ff5c4120c53bec0c1c442b2f1ff9db6f5959dabc`. Each of twenty dependency reports lists only propositional extensionality, classical choice and quotient soundness.

## Declarations

| Names | Contents |
|---|---|
| `BallBounds` | Relative comparison and Euclidean upper bound in real dimension six. W is the volume of a Euclidean unit six-ball. |
| `BallBounds.linear`, `BallBounds.tenth` | The inclusion in a distant annulus and the tenth power of the test norm bound. A pair of points at distance at least L suffices. |
| `BallBounds.at_diameter`, `BallBounds.two_bounds` | Comparison at open radii tending to the diameter and both period bounds at one center. E is the volume of a Euclidean unit four-ball. |
| `separated`, `angular`, `angular_limit`, `product_gap` | The degree-three test and the additional scale estimates in Sections 5 and 6. |
| `large_patch`, `common_center`, `unique_patch` | Fubini on the independent law, intersection and uniqueness of majority labels. The type of labels can vary with the space and need not be countable. The absent label is `none`. |
| `trimmed_agreement`, `leader_large`, `negligible_complement` | A choice of trimming fraction in dimension six, eventual majority and convergence to zero of the mass of the complement. |
| `avoids_of_limit`, `detect` | Passage from a subsequential limit on selected centers outside negligible sets to eventual witnesses carrying the majority label. |
| `period_estimates` | Theorem 4 given the preceding trimming and selection hypotheses. This works with a probability for choosing centers and a separate finite measure for volumes. |
| `diameter_control`, `period_vanishes`, `positive_limit`, `sign_at_wall` | Diameter control on a positive superlevel, vanishing in a collapse and the numerical sign argument at one wall. |

## Remaining geometric work

The file does not prove Bishop–Gromov comparison, interior continuity of balls along geodesics, concentration of Euclidean charts, convergence of the Kähler plane, the transport of four-classes across a flop, the Hodge estimates or the cone conjecture. The main geometric inputs for detection and the sign are Theorem 24.2, the geometric part of Theorem 25.2 and Lemma 25.6 in the smooth threefold manuscript. The package concerns implications between precisely stated data, independently of the validity of those geometric inputs.
