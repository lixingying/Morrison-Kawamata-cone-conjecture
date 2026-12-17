# Three-article review, 17 December 2026

Reviewer E examined the 196-page main paper at `10fec9e`. The report
identified three compressed arguments without finding a counterexample to
Theorem A. The checks below explain why those arguments stand as printed.
The [revision](../../Smooth-Case/chapters/nil.tex#L8) at `2602c7b` changes
two normalization conventions. Only the first arose in the report. The
second came from a separate reading of the coordinate comparison.

## Changes to the main text

**Section 18, p. 132.** The report reads the probability measures as
normalized Riemannian volumes. The first sentence now says “volume
probabilities”. The integration by parts for `WeakFrames` can fail if
the measures are arbitrary and divergence is Riemannian.

For example, take flat tori with angles $x,\theta$ of period $2\pi$,
metric $a_i^2\,dx^2+r_i^2\,d\theta^2$, $a_i^2=\pi^{-2}-r_i^2$ and
$r_i\downarrow0$. They have diameter one. Weight volume probability by
$1+\epsilon\cos\theta$ for fixed $0<\epsilon<1$. The measured limit is
a uniform circle. Away from $\cos x=0$, use the gradient of $\sin x$
and the parallel vertical unit field $r_i^{-1}\partial_\theta$. The
scalars $r_i\sin\theta$ tend uniformly to zero with bounded energy.
Their vertical derivatives $\cos\theta$ have fiber average $\epsilon/2$.
For volume probability the same average is zero and the Riemannian
divergence formula applies. The threefold application already uses this
normalization.

**[Section 24, p. 174](../../Smooth-Case/chapters/fourth.tex#L38).**
On a complex two-plane, doubling the first of four orthonormal real
coordinates multiplies the evaluation of $\omega^2/2$ on their gradients
by two. The gradients remain bounded and the Gram matrices are constant.
An orientation choice cannot correct the magnitude. The comparison
`PlaneIndependence` now requires centered maps with isometric linear
limits and mean Gram limit $I_4$. A circle coordinate in turns is
converted to arclength. Orthogonal alignment then gives uniform
convergence of the difference on smaller balls. Integration by parts
against a cutoff and the uniform gradient and Laplacian bounds give
convergence of its gradient in mean square. Only the orientation sign
remains. The scale selection on p. 177 uses these normalized coordinates.

These examples test intermediate assertions under the broader readings.
Neither gives a counterexample to the cone conjecture.

## Questions resolved by the existing arguments

| Main paper | Check |
| --- | --- |
| Proposition 18.4, p. 137 | Use the lifts of Lemma 10.2 for integration by parts before extending by density. Boundedness alone would not control gradients. If $V'=\chi V$ and $\eta=1$ near the support of $\chi$, then $V'F=V'(\eta F)=\eta V'F$. Localize the whole variation at the original vertex before expanding the quotient. Keep the inverse Gram cutoff at the insertion vertex. Lemma 18.3 treats the two cycles joined at the old vertex. At fixed time fraction the strong coefficients pair with one weak factor. The two end intervals together cost $O(\sqrt\delta)$. |
| Lemma 20.5, pp. 153–154 | The period identity is exact on the auxiliary family $(I-\epsilon D_\perp)G$. The local inverse for finitely many moments transfers the first derivative to the actual path. The derivative of the character is $D_\perp^{\mathsf t}\lambda$. The argument needs no exact linear motion of that path. |
| Lemma 26.6, p. 187 | The Hilbert point fixes the embedded special graph in the product, including both projections. After pullback to the normalized curve, flatness excludes vertical components. The common dominating component found over the curve therefore answers the original question on the same special graph. |

The finite degree in §5 accounts for all distinct inverse branches off
the discriminant. Dilation extends the local splitting of the cone in
§14. In §26 the proof of Lemma 26.4 uses the closed supports of
cokernels and properness. Proposition 26.7 keeps the original threefold
fixed. No new hypotheses were needed here. Some proposed shortcuts give
weaker conclusions, so the original arguments were retained. The review
of the two companion papers was separate from Reviewer E's report.

## Audit trail

All line numbers in the [impact table](Reviewer-E-Impact.tsv) refer to
the [new journal](ReviewLog.jsonl), starting at one. Columns `from_18`
and `from_24` mark reachability from the edited passages, counting each
passage itself. The two sets have 76 and 13 elements, with 12 in common.
The union includes Theorem 25.7, Theorem A (`Pairs-R`) and the
applications in S and Q. The conditional statements retain their own
hypotheses.

As a reverse check, restoring just the two earlier passages in a temporary
copy reproduced the PDF of `10fec9e` byte for byte. All reference,
citation and dependency tables stayed fixed. Exactly the 77 entries listed
here expired, with the indicated causes, and the release check failed.

| Stage | Record |
| --- | --- |
| First reading, `68354ec` | 415 decisions. Two gaps and 75 dependent arguments remained open. The other 338 passed. |
| Repair batch 835, `136e87a` | All 77 were reassessed, with 475 premise checks and 39 checks of external uses. |
| Second reading, `99b482f` | Batch 914 reopened all 415 arguments. Batch 953 added the formulations of 2.6 and 8.1 and reopened the affected set of 21, including those two. All 417 had current decisions. The graph had changed, so a further full reading was required. |
| Final reading, `d01de59` | Batch 1336 reopened all 417. Each was assessed on the fixed graph, including 1,526 direct dependencies and 327 assigned checks of 323 external citation occurrences. |

Batch numbers omit graph snapshots. The [verification procedure](../Rechecking.md)
also checks the 1,134 internal references and 14 references between
papers. The [source notes](Source-Locators.tsv) distinguish original
statements, supplied manuscripts and corroborating sources. Several book
results were checked through other statements of the result. This record
does not establish that every cited edition has been checked word for
word. All three rounds were performed by the same AI reviewer. The graph
can miss an implicit premise. Neither the journal nor the release checks
certify a proof of Theorem A.

## File identifiers

| File | SHA-256 |
| --- | --- |
| Reviewer E, `Threefolds-Audit-1217.pdf` | `b06f189315d870fb744692dd5075de95d77458259cd0f20cfb684cacf50ada26` |
| Main paper at `10fec9e` | `bf3e6a50f5ff63bef497192d3ccb9fbf68289ac12c352eb0a258f06cad8ae6c7` |
| Revised main paper at `e6ea45c`, 196 pages | `52c6734e7cc402de7f2071a255a666e88270985d1ae3a53063d01d873060fd34` |
| Specialization, 7 pages | `fcde593cee49ae11d73d0fdc580fb71ec07151898694e5e2bb6fd06b1e53b30b` |
| Smooth targets, 8 pages | `6a166d7bd52fb5c2cc5cccd8d55337449a984edb8edcd8834789405bff9a6703` |
