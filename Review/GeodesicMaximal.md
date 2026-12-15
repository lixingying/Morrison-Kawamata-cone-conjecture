# A maximal estimate for whole segments

See sections 4 to 6 of [Equal-radius balls along geodesics](Equal-Radius-Balls-along-Geodesics.pdf) and [GeodesicMaximal.lean](GeodesicMaximal.lean). This is the measure-theoretic part of Proposition 9.13 in the smooth-case manuscript.

## From a contraction to a bound on pairs

- `Step` is a measurable map F, a discount 0 < w ≤ 1 and a measure inequality w F∗μ ≤ μ. We use the same map repeatedly on each grid. The map and discount can change with the grid and target.
- `discrete` bounds the probability of a positive weighted partial sum for an indicator minus a positive constant a by μ(B)/a. It allows noninvertible maps.
- `positive_of_block` and `grids` detect a single interval of visits to B on every sufficiently fine grid. Its length can depend on the point. With grid time in [0,1], an interval [c,e) must satisfy e a < (e − c) W, where W is a common lower bound on the full-grid discount.
- `limit_bound` and `maximal` pass to the limit. `whole_segment` treats both orientations and proves the product bound 2 μ(B)/a.

## Specialization to the note

Use the convex Borel region itself with its probability measure. Take D to consist of pairs (target y, initial point x) with a unique segment and a violation on the first half measured from x. Put B = {Q > b}. On a grid of m ≥ 1 steps, move x a fraction 1 − exp(−log(2)/m) towards y, and use discount exp(−N log(2)/m). Off the measurable set of points with a unique segment to y extend the map by the identity. For m = 0 take the identity and discount 1.

The bound W = 2⁻ᴺ works on all grids. For t in the proof set e = −log(1 − t)/log(2) and c = −log(1 − (1 − δ)t)/log(2). Then e − c ≥ δ e/2, so a = W δ/8 works. The persistence interval is obtained before taking any limit in m.

The Lean file takes the pushforward bound and interval condition as inputs. The curvature estimates, geodesic facts, measurability of the geometric event and the applications to coordinates and integral classes are in the paper argument.

## Reproduction

Use Lean 4.32.2 and mathlib commit `905b95818eb32af7874a58b427f50c1711a5e96c`. In that Lake project run

```sh
lake env lean -DwarningAsError=true GeodesicMaximal.lean
```

Eight declarations report dependencies only on `propext`, `Classical.choice` and `Quot.sound`. The SHA-256 digest of the Lean file is `521aa5da9f7f562960ed3e13da6ecc71d65bd640f18c9f7adb0dc91f27084669`.
