# The dual ray criterion in Lean

The file [DualRay.lean](DualRay.lean) gives a formal proof of the convex theorem in Section 1 of [A dual ray criterion for bounded lattice minima](A-Dual-Ray-Criterion.pdf). The implication stops at a bounded lattice minimum. The geometric input on threefolds, the analytic construction of the assignment and the conversion of boundedness into fundamental domains remain outside the file.

## Statements

All names below are in the `DualRay` namespace. Let `U` be the data in `Gauge`, a concave homogeneous function on a solid closed cone. The derivatives are taken on the interior. The cone has a strictly positive dual form, as is automatic for pointed cones in finite dimension. The last field of `Gauge` requires uniqueness of a minimizer of a strictly positive linear form on the hypersurface of value one. Existence is proved. Values of the function away from the cone do not enter.

The points `U.Point` are the points on this hypersurface where the derivative is strictly positive on every nonzero cone vector. The quantity `U.b L` is the infimum of the derivative on all nonzero points of an actual full lattice `L` inside the cone, including those on the boundary. The infimum is attained.

Above the cutoff B₀, let a(P) be a locally constant integral form, positive at P, and write τ(P) = a(P)(P). The domination hypothesis is a(P)(v) ≤ K τ(P) du(P)(v) on the cone. Choose B greater than B₀ and zero, and 0 < η < 1/(KB).

| Statement | Compactness up to transformations preserving the cone, lattice and function | Conclusion |
| --- | --- | --- |
| `Gauge.below` | Just the set b > B and τ = η | Bounded b where b > B and τ < η |
| `Gauge.bounded` | The same set, with τ tending to zero as b tends to infinity | Bounded b everywhere |
| `Gauge.bounded_of_one_superlevel` | Just the set b > B and τ ≥ η | Bounded b everywhere |
| `Gauge.bounded_of_superlevels` | The sets b ≥ B and τ ≥ η for all B > B₀ and η > 0 | Bounded b everywhere |
| `Gauge.bounded_of_step` | The preceding compactness with a short displacement condition in place of domination | Bounded b everywhere |

`Gauge.Step` requires a common step ε in directions −v with du(P)(v) = 1 and v in the cone. After positive rescaling the endpoint is in the same connected component as P above the original cutoff. A larger cutoff for the starting points is allowed. This is the interface with Lemma 1.4 of the proposed smooth proof.

## Reading the proof

The definition of `Gauge` begins around line 1805. The statements for homogeneous functions begin around line 2122. To check the new compactness argument, read `Data.level_positive`, then `Data.compact_slice`, `Data.marks_unique` and `Frame.no_compact_slice`. None of these assumes a group action on the contact face with compact quotient. No equivariance of the integral assignment is used.

The formal proof handles all dimensions together. `Cone.extra_direction` uses rounding after an integral projection instead of invoking a theorem about rational hyperplanes. `Cone.rigid` uses the finite differences of integral operators. `Data.single_bound` gives a bound separately for each of the finitely many transported forms.

## Reproduction

Lean 4.32.2 and mathlib revision `905b95818eb32af7874a58b427f50c1711a5e96c` were used. In a Lean workspace with these dependencies available, check the single source file with

```sh
lake env lean -DwarningAsError=true DualRay.lean
```

The accompanying archive includes a pinned Lake configuration for a separate checkout. In a fresh directory with a working Lean installation and network access, use

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true DualRay.lean
```

The recorded check used the Lean binary directly with the local prebuilt mathlib dependencies on `LEAN_PATH`. The file is self-contained apart from mathlib and its dependencies. The compiler treats warnings as errors. The final eight `#print axioms` commands report only `propext`, `Classical.choice` and `Quot.sound`. No custom axioms or proof placeholders occur.

The source SHA-256 is `94cdea8ca9433c8357686f0236e2db4212857b7945759690496e2939beae0d1e`.
