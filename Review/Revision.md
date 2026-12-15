# Threefold manuscripts after the 190-page review

15 December 2026

The checkpoint is `smooth-190-audit` at `a53778f`. The [report](Verification-190/Verification.pdf), [register](Verification-190/Claims.tsv) and [dependency graph](Verification-190/Graph.html) describe that text. The revision changes both proofs and numbering. It remains a proposed proof for independent mathematical review.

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

See [BUILD.md](../BUILD.md) for compilation, Lean and the replay of the frozen audit. The 360 exact checks in [check_smooth.py](../Smooth-Case/check_smooth.py) include the 62 checks of the reference script. The final four checks concern the algebra in the ball argument in Chapter 11. The nine lemmas in [JointScale.lean](JointScale.lean) check the choice of ball and the rescaling inequalities. The geometric comparison of tests, the vanishing lemma and the gluing theorem remain mathematical inputs. A successful build or replay does not establish these assertions.
