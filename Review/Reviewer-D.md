# Response to the second audit, 17 December 2026

The audit used the 224-page manuscript at `12ed8b0` on `audit_1216`.
The source revision at `04a6a9b` produces the
[226-page edition](Revision.md) tagged `threefolds-226` on `main`. It keeps the
numbered results and introduces three separately reviewed arguments in
Section 14.4. No simplifications from `short_1215` enter this revision.

## Two references to convexity

The proof of [Proposition 6.2](../Smooth-Case/chapters/slice.tex) and the
[limit setup in Chapter 7](../Smooth-Case/chapters/short2.tex) both use
the same regular-set theorem of Colding and Naber. It is
[Theorem 1.7 on page 1176 of the published paper](https://annals.math.princeton.edu/wp-content/uploads/annals-v176-n2-p10-p.pdf#page=4)
and [Theorem 1.5 of arXiv:1102.5003v2](https://arxiv.org/pdf/1102.5003v2#page=4).
The two citations on pages 42 and 45 now use the published numbering.
Entry [27] on page 223 gives both versions. Both limits are
noncollapsed with a two-sided Ricci bound. The segments are limits of
minimizing segments on the approximating spaces. A regular endpoint
suffices to obtain regularity of the interior. In Proposition 6.2 the radial
segments stay in the ball used for unique continuation.

## The local argument before Proposition 14.8

For the operator norm the sum of the norms of a matrix and its inverse
is at least two. The right side of
[(5.21) in Brena–Bruè–Pigati](https://arxiv.org/pdf/2412.19288v1#page=18)
tends to one as the radius tends to one. The new
[Section 14.4](../Smooth-Case/chapters/five.tex) on pages 113–116 proves
the local inputs on a noncollapsed RCD(0,5) space. Proposition 14.8
uses the coordinates on page 118.

1. `HarmonicScales` chooses the approximations afresh at each fixed-ratio
   step. On the Euclidean limit the inverse derivative normalizes a
   harmonic map on the next smaller ball. The norm and inverse norm each
   grow by at most the scale ratio to the power −1/20. The two bounds
   hold separately on the selected radii.
2. `OpenChart` first obtains an inverse continuity bound. A fixed point
   omitted from the image and a nearest image point give an upper bound
   of order r^(2−1/20) on one component in the adjusted coordinates. The
   approximation of the half-radius sphere gives a lower bound of 3r/8.
   This proves openness on the smaller ball.
3. `LocalOrientation` controls the inverse fourth power of the Jacobian
   by a constant times (1 + M)^(5/9), where M is the weak L¹ maximal
   function of the squared gradient of the Gram matrix. Integrability
   permits normalization of the top form. A heat-semigroup test gives
   a Sobolev bound for its pairings even though one differential error
   tends to zero only in L¹.

Theorem 5.8 and Proposition 5.11 of that preprint now serve as a
comparison only. The test-form identity of Lemma 5.7 has a separate
proof and is used at the patching step. The parallel tensors in
Proposition 14.8 are assumptions of the local regularity assertion.
The construction of those tensors in the five-dimensional limit still
requires the capacity and rank arguments, recorded under `Patching`.

## Impact review at `5d7023d`

The [impact table](Reviewer-D-Impact.tsv) lists the 96 distinct nodes in
batch 2833. The two path columns indicate reachability from the changed
citation uses and the local proof, respectively, on either the old or
the revised dependency graph. A changed node counts as reachable from
itself. Each path contains 52 nodes and they share eight. The union
contains 51 numbered results, 41 arguments, one observation and three
applications. Five existing nodes changed, three were added, and the
other 88 were checked again because a premise changed.

The line numbers refer to the append-only [journal](ReviewLog.jsonl).
The `journal_line` and `verdict` columns identify the first post-repair
decisions. The 96 records cover 523 direct premise checks and 61
external citation checks. The three batches overlap.

| Batch | Trigger | Current decisions at the end of the impact review |
| --- | --- | ---: |
| 2831 | Reopened Proposition 14.8 | 46 / 46 |
| 2832 | Reopened the construction of parallel tensors | 49 / 49 |
| 2833 | Registered all eight source and dependency changes | 96 / 96 |

The convexity uses feed into the noncollapsed estimate in 8.3.
The local regularity argument reaches both the compact and cylindrical
five-dimensional cases in 15.1 and 16.1, then 24.2 and 25.4. The paths
meet at 25.5. The wall argument in 25.6 uses actual contraction maps
and a positive limiting scale at each fixed rational wall. Both
specializations and the conditional application to smooth targets
depend on 25.7. Their agreement gives no independent test of that theorem.

## Whole-volume review at `a9187ff`

Round four reopened every node after the impact review. The text and
the [direct dependencies](Direct.tsv) stayed unchanged throughout this
round. The final decisions cover 183 numbered results, 192 arguments,
14 guides, four observations, 14 statement-only inputs and three
applications. The 337 citation occurrences refer to 111 bibliography
entries. Two occurrences belong to both Q.1 and Q.2, giving 339 checks
by citing node.

The [impact table](Reviewer-D-Impact.tsv) gives the final decision on
each affected node in `round_4_line` and `round_4_verdict`. For example,
the two decisions on 14.8 appear at lines 2893 and 3215. The second
includes the interior difference-quotient argument. The decisions on
14.9 and 14.2 were renewed after that assessment.

| Batch | Scope | Current decisions at close |
| --- | --- | ---: |
| 2937 | Entire revised volume | 410 / 410 |
| 2981 | Reference check for 2.10 and its dependents | 7 / 7 |
| 3037 | Annular comparison in 7.3 and its dependents | 31 / 31 |
| 3107 | Density normalization in Chapter 11 and its dependents | 153 / 153 |
| 3172 | Regularity argument in 14.8 and its dependents | 46 / 46 |

The four reassessments overlap the full round. Some downstream entries
were still awaiting their first decision in that round. In total, 427
decisions were recorded on 410 nodes. A separate reconstruction from
both versions of the direct graph and the journal recovered the same
96 affected nodes. On all 1,482 direct edges the consumer's final record
postdates the latest record of its premise. The version hashes agree.
All 101 historical batches have current decisions for their surviving
nodes. The [review procedure](Rechecking.md) gives the replay commands.

Two distinctions matter when tracing the final applications.

* In Chapter 19 the coordinates in Section 19.4 are constructed over the
  open interval, with endpoints omitted. The estimate in Lemma 19.3
  enters the exclusion of a fixed orbit in Proposition 19.4. The
  [reader connection](../Website/reading.tsv) from 19.1 to 19.4 should
  be read with this order in mind.
* For [Question 1.5 of Li and Li](https://arxiv.org/pdf/2609.03305v2#page=3),
  Q.1 treats positive Kodaira dimension and the Kodaira dimension zero
  case with an irregular finite étale cover independently. Q.2 uses the
  smooth simply connected premise on the remaining finite cover. The
  application concerns smooth projective threefolds with nef canonical
  bundle. It makes no assertion in higher dimension.

These decisions record AI judgments. Independent mathematical review
remains necessary. The seven Lean files verify selected auxiliary
arguments only.
