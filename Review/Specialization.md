# Specialization and a finite-index subgroup

These proofs in Lean 4.32.2 accompany *Specialization of movable cones of Calabi–Yau threefolds*. They verify the linear algebra, order and group arguments. Geometric hypotheses are explicit inputs. An input may apply well beyond the setting of smoothings.

## Verification

The package pins mathlib to commit `905b95818eb32af7874a58b427f50c1711a5e96c`. After obtaining the matching cache, run the following commands in the extracted project.

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true Specialization.lean
```

The verification here used the same Lean executable and an existing build of that exact mathlib commit, via `LEAN_PATH`. The nine dependency reports are recorded in `Lean-check.txt`. All declarations are in the namespace `Specialization`.

The SHA-256 digest of `Specialization.lean` is `e0e0d5482204112189d338c5b793eaa3ef25cc2fc7d992521323167e7745f383`.

## Dictionary

| Lean | Application |
| --- | --- |
| `G`, `K` | Groups of pseudo-automorphisms of the geometric generic and special fibres |
| `V`, `W` | Their real numerical divisor spaces with pushforward actions |
| `sp`, `s` | A linear map on classes and a group homomorphism |
| `U`, `C`, `ℓ` | Inverse image of the special movable interior, effective cone on the special fibre, degree against a very ample square |
| `Comparison` | Stability of the effective cone, strict positivity there away from zero and the inequality in Lemma 7 |
| `transport`, `compatible` | The linear map F indexed by a group element and the subgroup H in Theorem 1 |
| `cone v`, `IntegralDegrees` | Cone on a finite list of generators and nonnegative integral values of the transported degrees on this list |

## How to read the file

- Lines 23–137 give the finite selection and the one-sided comparison. Dickson's lemma is used in its finite-product form in mathlib. Given a translate, the selected element works for all points in the cone sent into the test set. The support of a point may vary.
- Lines 139–152 and 266–279 prove the algebraic implication in Proposition 8. An overlap of open sets gives equality of linear maps by variation in an arbitrary direction.
- Lines 221–265 and 280–301 give Proposition 11 and the finite cover used in Theorem 2. Full dimension is expressed as a span condition. The perturbation works also when a point lies on a face.
- Lines 153–195 and 302–325 prove an alternative finite-index implication from a polyhedral covering and properness on just one orbit. A second application of Dickson's lemma deals with degrees on that orbit.
- Lines 196–220 and 326–381 prove the group arguments in Theorem 1. Theorem `Comparison.lift_of_types` assumes a single lifted orbit with finitely many types, a finite stabilizer, injectivity of the linear map and the triviality of a specified kernel. The output is an injective group homomorphism from a finite-index subgroup, right inverse to specialization there and compatible on the entire vector space.

## Boundary of the verification

The construction of specialization, the extension of line bundles, the lifting of flops, the cycle inequality, polarized finiteness, geometric triviality of the kernel, descent to the fraction field, the clipping by Mori chambers and the remaining reduction to pairs are proved or cited in the accompanying paper. None of these steps is formalized here. The smooth threefold conjecture is an independent question.
