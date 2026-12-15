# Period tests and local exactness

The accompanying seven-page note gives the statement and the intended geometric application in Chapter 7 of the smooth threefold manuscript. Lean verifies the abstract theorem with varying spaces, scales and centers. All declarations are in the namespace `ScaleSelection`.

## Verification

The archive pins Lean 4.32.2 and mathlib commit `905b95818eb32af7874a58b427f50c1711a5e96c`. In the extracted project use

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true ScaleSelection.lean
```

The check recorded in `Lean-check.txt` used that toolchain and an existing build of the pinned mathlib revision via `LEAN_PATH`. All seventeen dependency reports list only propositional extensionality, classical choice and quotient soundness. The SHA-256 digest of `ScaleSelection.lean` is `a52566f5bbba892d94865a4852bd7bfbc45428e5d3c68ad7957ea3794ab1f04a`.

## Statements to inspect

| Lean declaration | Content |
|---|---|
| `Family` | A sequence of spaces indexed by natural numbers, with varying centers, real-valued data, volume ratios, the size bound and the comparison at bounded larger radii. The initial error can have either sign in the formal theorem. |
| `Family.Limits` | Two geometric inputs stated in terms of sequences. The test number k corresponds to radius multiplied by 2^(k+1). In the drop condition k corresponds to the interval from r/2^k to 2^k r. |
| `finite_range`, `small_drop` | Diagonal extraction for an arbitrary index type. |
| `Family.window`, `Family.close_scales` | Uniform comparisons from the two sequential inputs. The shifted volume ratio used for the comparison moves the sum of 2j terms to indices beginning at zero. |
| `Ratios.drop`, `Comparisons.inward` | A finite sum of volume ratios bounds the total loss in passing from a larger radius to an arbitrary smaller one. |
| `choose_ball`, `interpolate`, `holder` | Choice of a controlled ball, multiplication of real powers, and the resulting inequality on one space. |
| `Family.uniform` | Theorem 1 of the note with a single threshold and constant along the entire tail of the sequence. |
| `Family.no_bad` | Contradiction with positive errors b at the initial points and measurements bounded by b²/(i+1) at the moving threshold i. |
| `centered`, `decay`, `mass_ratio` | Auxiliary steps for the geometric application. These prove the numerical consequences of the recurrences in Sections 5 and 6. |
| `dyadic_tail` | Two indices with a fixed jump and no uniform cutoff in the smooth index. The recurrence in Section 7 applies to dyadic radii tending both to zero and to infinity. |

## Geometric scope

One still needs to construct the two measurements, prove their scaling properties, obtain the sequential comparisons from singular limits, and supply the initial data from a bad point. In particular `Family.Limits.detect` uses transverse intersections, the propagation of regular periods, and the gluing estimate along singular curves. The numerical consequence of the earlier harmonic residual argument is retained as a separate calculation. The file contains no formal proof of those geometric steps, of the local primitive theorem, or of the cone conjecture.

The source of the note can be built with `latexmk -pdf -interaction=nonstopmode -halt-on-error Period-Tests-and-Local-Exactness.tex`.
