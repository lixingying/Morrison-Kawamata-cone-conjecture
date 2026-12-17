# Threefold manuscripts after the 190-page review

## Revision after the second audit on 17 December 2026

The [response](Reviewer-D.md) and [impact table](Reviewer-D-Impact.tsv)
describe the two citation changes, the new local argument in Section 14.4
and the 96 affected decisions at `5d7023d`. A fourth round of AI review
ended at `a9187ff140d68cbef976fcd4b607e861caa684f4`. All 410 nodes have
current decisions on the unchanged source revision at `04a6a9b`.

The tag `threefolds-226` identifies the [226-page manuscript](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/blob/threefolds-226/Morrison-Kawamata-Threefolds.pdf)
and [offline reader](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/blob/threefolds-226/Proof.html).
The 166 commits from `7f117c0` (exclusive) through `1cf522a` are preserved
on the local `audit_1216` branch. For the separate articles see the
[comparison with the combined text](../Papers/README.md).
The manuscript retains the 15 December cover date.

| File | SHA-256 |
| --- | --- |
| `Morrison-Kawamata-Threefolds.pdf` | `daede992f8c13505c2ffc587b976730663e956d682ed6f72278ad18d3d3b2ff3` |
| `Proof.html` | `c33c6dea04baaa1b8609a6809446b63d8350f2576c001ebf29a40ca476ddc7e7` |

## Combined volume review on 16 December 2026

The mathematical sources and [journal](ReviewLog.jsonl) at
`7fdb5a58fca76e8d334f4fdadc4ce5a61d8a5a4d` produce the 224-page
[combined manuscript](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/blob/12ed8b0ae5a7b6cd8820060050fa9c1607c60836/Morrison-Kawamata-Threefolds.pdf) and its
[offline reader](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/blob/12ed8b0ae5a7b6cd8820060050fa9c1607c60836/Proof.html). The manuscript retains its 15 December
cover date. The review started with the 215-page text at `7f117c0`.
This checkpoint includes no proof simplifications from `short_1215`.

| AI review round | Closing commit | Nodes with current decisions at close | Changes during the round |
| --- | --- | ---: | --- |
| 1 | `2787f50` | 403 | Corrected the text and traced the affected conclusions |
| 2 | `141165e` | 407 | Added implicit dependencies and separated statement uses from proofs |
| 3 | `7fdb5a5` | 407 | Reviewed the revised arguments again without changing the text or graph |

The final graph records 1,477 direct dependencies among 183 numbered
results, 207 passages, 14 formulation-only inputs and three applications.
The review covers 332 citation occurrences referring to 111 entries.
All 93 recorded review batches have current decisions for their surviving
nodes. The [replay instructions](Rechecking.md) explain how to inspect the
individual mathematical arguments, including superseded decisions.

The seven initial gap records concerned strict decrease across a genuine
flop in Lemma 1.2, a missing wall-positivity dependency in Chapter 1,
positive limiting dimension in Lemma 9.7, the scope of the periodic
identities in Lemma 16.3, the positive Gram region in Proposition 18.4,
the point limit in Lemma 18.6, and orientation in the fourth-period
comparison. All seven were addressed and their downstream uses rechecked.

All three rounds were conducted by Codex. The two specializations share
the smooth assertion in Theorem 25.7. The seven Lean files check selected
auxiliary arguments. Independent mathematical review of the proposed
proof remains necessary.

The combined PDF has SHA-256
`a97f5a14ac7fe55bc9510cce1f3aefeb638316328ec04cf56af6e049bfddb83e`.
The offline reader has SHA-256
`06be5a32580a94a8e0d95c6622ce4bf97dc62ea69333a983217405e374e02749`.

## Earlier revisions through 15 December 2026

The checkpoint is `smooth-190-audit` at `a53778f`. The [report](Verification-190/Verification.pdf), [register](Verification-190/Claims.tsv) and [dependency graph](Verification-190/Graph.html) describe that text. The revision changes both proofs and numbering. It remains a proposed proof for independent mathematical review.

## Follow-up to the review of Chapters 18–24

Relative to `1635aaf`, the changes concern the estimates used in Theorem 24.2. The numbering is unchanged.

- [Section 18.4](../Smooth-Case/chapters/nil.tex) imposes $\sup_i(\|V_i\|_\infty+\|\nabla V_i\|_2)<\infty$ and derives weak compactness of the brackets. The projected fields with Gram cutoffs and the lifted heat gradients satisfy this bound. For moving poles, the proof of Lemma 18.2 uses [Ambrosio–Honda–Portegies–Tewodrose, Theorem 2.19](https://arxiv.org/pdf/1812.03712#page=14) for strong $H^{1,2}$ convergence and the end of Proposition 10.3 for the frame components.
- [Section 20.2](../Smooth-Case/chapters/ang.tex) includes the maximal functions of the **squared** derivatives in the joint laws. The weak $(1,1)$ estimate gives tightness at sampled centers. Lemma 20.4 separately uses (20.10) for all centers along an edge. Lemma 20.5 takes the transpose of the restriction of $D$ to the normal space.
- [Lemmas 21.2 and 21.4](../Smooth-Case/chapters/sph.tex) apply (21.5) on the product strip and integrate against a normalized axial weight. This gives the factor $1/2$ even when $|P|$ varies along the axis.
- [Section 23.2](../Smooth-Case/chapters/flux3.tex) takes $A_v$ to be the Hilbert–Schmidt norm of the weak ambient Hessian. Its orthogonal blocks and (20.2) give (23.5) and the hypotheses of Theorem 22.2. Weak lower semicontinuity supplies the required norm bound.
- [Theorem 24.2](../Smooth-Case/chapters/fourth.tex) now identifies the source of component convergence in the three-dimensional branch. The absolute value already present in (24.4) makes the period estimate independent of orientation.

## Changes since the combined edition at `9bd6e89`

- In [Chapter 7](../Smooth-Case/chapters/short2.tex), a smooth orbifold metric need not give the product chart along a single singular curve. The quotient $w^2=xyz$ illustrates the distinction. Lemma 7.3 proves the annulus estimate at all exceptional points, including quotient points with a nonfree action on the link. Proposition 7.5 treats the regular locus of a general quotient ball separately.
- In Lemma 7.19 fix the exceptional balls at radius proportional to $t$ before choosing the net scale $h$. The available chart radius can shrink with $t$. The bound of $Ch^{-2}$ for the number of centers and the scaled estimates on the shells are uniform. After taking the smooth limit, the error is at most $C(h^{-1}D(Lh)+D(9t))$. First take the lower limit in $h$ and then send $t$ to zero. Proposition 7.20 uses the resulting bound with $D(u)=O(u^p)$ and $p>1$.
- Lemma 7.4 uses a real four-dimensional symplectic submanifold with trivial normal bundle. The regular fibres in Proposition 7.10 satisfy these conditions. [Lemma R.3](Reduction-to-the-Smooth-Case.tex) requires a normal projective target, and R.5 checks this for each step of the factorization.
- [Chapter 2](../Smooth-Case/chapters/flat.tex) specifies the incidence component in Lemma 2.8 and gives the slope bound on the flag curve. [Lemma Q.3](Smooth-Log-Canonical-Targets-in-Dimension-Three.tex) records the surface cone theorem over the function field.
- Chapters [12](../Smooth-Case/chapters/cap.tex) and [13](../Smooth-Case/chapters/lastdir.tex) give the capacity estimates for the quasi-everywhere conclusions. In [Chapter 18](../Smooth-Case/chapters/nil.tex) the cyclic integral is evaluated with a single weak factor at a fixed vertex. [Chapter 20](../Smooth-Case/chapters/ang.tex) separates cancellation modulo integers from the uniform error estimate over all steps of an edge. Chapters [23](../Smooth-Case/chapters/flux3.tex) and [25](../Smooth-Case/chapters/dominant.tex) expand the covolume derivative and the estimate for $L_i^2\tau_i^5$.

These changes address specific steps in the proposed proof. The scale calculation in [JointScale.lean](JointScale.lean) assumes the geometric estimates. The two specialization arguments still share both the smooth case and the lifting lemmas.

## Two corrections from the register

| Frozen finding | Revised argument |
| --- | --- |
| `9.Unrestricted` | [Section 9.3](../Smooth-Case/chapters/lengths.tex) states measured product splitting under a nonnegative Ricci bound. If distances are divided by $s_i\to0$, a fixed lower bound $K<0$ becomes $s_i^2K\to0$. Thus the limit satisfies the required hypothesis. No other step used the unrestricted statement in the frozen proof. |
| Lemma 10.4 | [Theorem 10.1(2)](../Smooth-Case/chapters/frame.tex) now argues directly. If the unit balls at the base points have volumes bounded away from zero, volume comparison gives the same uniform lower bound up to a fixed factor throughout the closed strip. The Hessian estimate holds on a fixed enlargement. Theorem 4.1 therefore supplies the local primitives at **every** center of the net. No inference from the support of the bump to the whole strip is needed. |

The [old dependency table](Verification-190/Logic/results/IssueGroups.tsv) lists 31 steps affected by Lemma 10.4, including the lemma itself. In the revised argument the first use outside Chapter 10 is in [Theorem 24.2](../Smooth-Case/chapters/fourth.tex). If the block containing the third length has one preceding length and ends at the sixth, its typical ball of radius $R$ has volume comparable to $R^6$. Rescaling by $R^{-1}$ would give a positive lower bound for the unit ball volume, contrary to Theorem 10.1(2). This excludes that block. Proposition 25.4 uses Theorem 24.2 to detect an integral period, and Lemmas 25.5–25.6 transport it across chambers for input C. The status labels on the old chain do not transfer automatically to these proofs.

Section 10.5 treats two Euclidean directions separately by lifting coordinates on expanding balls and using the translation action. Theorem 10.1 now states only the two cases used in Chapter 24.

## Reading the revised proof

- [Chapter 1](../Smooth-Case/chapters/intro.tex) separates the bound on the lattice minimum from its application to fundamental domains. The period argument for the third Hodge lattice precedes its first use. The two rank-two statements are available in the frozen text and the [conditional note](Smooth-Threefolds-Conditional-Core.tex). The minimization formula in Section 1.4 is established before the high-minimum contradiction and independently of inputs A–C.
- [Lemma 2.1](../Smooth-Case/chapters/flat.tex) extends the given tensor to all smooth marked models and tests its twisting class by slope semistability there. Only the preceding minimization formula is needed for closed-cone duality. Proposition 2.3 gives input B, which is used in Lemma 1.4 and Theorem 3.2. The nonvanishing proof leading to input A states explicitly the case of maximal nef dimension.
- [Chapter 7](../Smooth-Case/chapters/short2.tex) uses one weighted supremum in Proposition 7.20. Lemma 7.18 now records the consequence of outward decay for renormalized tests. The selected ball controls both the periods and the error on smaller balls. For each exponent $0<\gamma<1$ the weight may be decreased so that $3-(2+\epsilon)\gamma>1$, the strict inequality needed in Lemma 7.19.
- [Corollary 9.10](../Smooth-Case/chapters/lengths.tex) takes geometric means $M_k$ of the functions $\sup_{t>0} V_x(t)/t^k$. Successive ratios give a single ordered list of lengths after fixing the first one to be the diameter. [Lemma 25.3](../Smooth-Case/chapters/dominant.tex) proves continuity and uses $s^2=M_3/M_5=\ell_4\ell_5$.
- [Lemmas 11.3–11.4](../Smooth-Case/chapters/density.tex) now differentiate the mass of the kernel $(r^2-\operatorname{dist}^2)_+/2$. For each fixed endpoint we use [Gigli–Tamanini, Theorems 1.1–1.2](https://doi.org/10.4171/JEMS/1042) on a truncated optimal plan and reverse direction to reach the other endpoint. After division by the mass, the segment average of the Hessian tends strongly to its trace. Equation (11.8) yields both the density formula and Lemma 11.7 for the full Laplacian domain. The earlier proof using a heat kernel tensor is available at commit `24c9eec`. The finite-scale identity in Chapter 20 still uses the smooth heat commutator from Chapter 18.
- The local weak divergence rule after [Lemma 20.9](../Smooth-Case/chapters/ang.tex) serves both [the cylinder](../Smooth-Case/chapters/sph.tex) and [the compact case](../Smooth-Case/chapters/flux3.tex). Only the latter uses the transverse trace and the Poisson solution. Theorem 17.1 gives the real potential directly, replacing Corollary 20.11. The old first two estimates in Chapter 22 are absorbed into [Proposition 22.1](../Smooth-Case/chapters/bmo.tex) using Section 11.5. The transverse trace is now Theorem 22.2 and uses the splitting-coordinate proof of Lemma 9.6.
- [Chapters 24](../Smooth-Case/chapters/fourth.tex) and [25](../Smooth-Case/chapters/dominant.tex) make the choice of centers and comparison of the chart classes simultaneous on the intermediate interval. Theorem 25.7 treats real boundaries using the fixed part on a common resolution. Corollary 25.8 pushes a minimizing class down a finite étale cover of degree $d$ with the factor $d^{2/3}$.

## Passing to pairs and to targets

[Reduction to the smooth case](Reduction-to-the-Smooth-Case.tex) contains the common algebraic arguments. Lemma 5 lifts a marking over a fixed trait. Lemma 6 treats specialization on common opens and polarized separatedness. Proposition 7 gives bounded polarizations, Proposition 9 the degree criterion and Proposition 10 finite quotient descent. Proposition 11 requires two inputs, the smooth simply connected movable assertion and the specialization implication.

Either Theorem 2 of the reduction or Theorem 2 of [Specialization of movable cones](Specialization-of-Movable-Cones.tex) supplies that implication. The second proof uses Lemmas 5–6 of the reduction and the order argument of Lemma 7 in the specialization note. It does not require the bounded polarization result. The finite-index lifting theorem has a separate use of polarized finiteness on the generic fibre. The specialization note invokes Proposition 11 only after proving its own Theorem 2.

[The application to Question 1.5](Smooth-Log-Canonical-Targets-in-Dimension-Three.tex) keeps the same ample target when passing from a real boundary to a rational one. Its Theorem 1 concerns positive Kodaira dimension and the case of a finite étale cover with positive irregularity. Corollary 2 for all smooth projective minimal threefolds still assumes the smooth simply connected cone assertion. The question in arbitrary dimension remains outside these arguments.

## Reproduction and scope

See [BUILD.md](../BUILD.md) for compilation, Lean and the replay of the frozen audit. The 360 exact checks in [check_smooth.py](../Smooth-Case/check_smooth.py) include the 62 checks of the reference script. The final four checks concern the algebra in the ball argument in Chapter 11. The twelve lemmas in [JointScale.lean](JointScale.lean) cover the choice of ball, the rescaling inequalities and the final limits. Given the estimate with two radii, `twoScale` takes the limits in order, `gluingLiminf` gives (7.17), and `excludeUnitError` rules out unit error under the power bound. The geometric comparison of tests, outward decay and the construction giving the estimate with two radii remain mathematical inputs. A successful build or replay does not establish these assertions.
