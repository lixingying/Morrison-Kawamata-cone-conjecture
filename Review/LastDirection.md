# Lower bounds for the last direction

See [Two heat times and the last direction](Two-Heat-Times-and-the-Last-Direction.pdf) and [LastDirection.lean](LastDirection.lean). The file checks the real-variable argument ending the proof of Theorem 13.1 in the smooth-case manuscript. It also proves a version with a sharp scalar threshold.

## Inputs and outputs

The three differentiable functions are the log energy `e` at time t, the log projected energy `p` at time t/c and the normalized mixed term `m`. In the scalar comparison the derivatives obey equations (2) to (4) of the note with one integrable error. There is no regularity or differentiability assumption at zero.

- `absorb` and `Estimates.majorize` give a one-sided derivative bound for the combination p − e/2 − Bm.
- `endpoint` uses the fundamental theorem of calculus away from zero. An upper bound on the derivative yields a lower bound for the function near zero.
- `Estimates.lower` and `energies` prove positivity of both energies and the rescaled density under the indicated hypotheses.
- `sharp_absorb` and `sharp_lower` allow a nonzero mixed term with a uniform gap below C²m = 4.
- `equality_example` checks a failure at equality with both energies vanishing linearly. The example on page 3 of the note shows why pointwise strict inequality is also insufficient.

The code takes the geometric and analytic estimates as hypotheses. It does not verify regularity of the underlying spaces, existence of harmonic maps, transfer of capacity estimates, or the geometric inequalities used as input. The examples are functions of time.

## Reproduction

Use the pinned Lean 4.32.2 with mathlib commit `905b95818eb32af7874a58b427f50c1711a5e96c`. Run the following in a Lake project with that dependency.

```sh
lake env lean -DwarningAsError=true LastDirection.lean
```

Eight declarations report dependencies only on `propext`, `Classical.choice` and `Quot.sound`. The SHA-256 digest of the Lean source is `dad9ac44564b08dbc70b4aa6ac10283cb8d0153cbfa1d35fb22c8ba93b14a706`.
