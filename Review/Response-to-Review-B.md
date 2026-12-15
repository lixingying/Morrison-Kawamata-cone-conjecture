# Response to the December 14 review

The supplied [review](../../reviewer-b/README.md) concerns the **first 195-page** version, with PDF SHA-256 prefix `924485ba2a34f852`. The [source snapshot](Before-Review-B.zip) contains all 98 files listed in its SHA-256 manifest. All 98 digests were checked before editing. The first revision described below is archived [with its audit](Smooth-Review-B.zip), with PDF SHA-256 starting with 50d6be318c8d37d9. Its chapter and theorem numbers are unchanged. The [current manuscript](../Smooth-Case/Smooth-Threefolds.pdf) and the [current audit](Smooth-Case-Audit.pdf) may include later changes.

The review found a false assertion with the ordinary norm in a companion paper. Several hypotheses in the main argument needed to be stated explicitly. The changes below address those issues. The geometric inputs of Theorem 25.7 still require independent mathematical verification.

## The norm in the ball estimate

In [A Ball Estimate and the Fourth Period](A-Ball-Estimate-and-the-Fourth-Period.pdf), (3), take $h=s^{-2}g$. The correct assumption is $|\alpha|_h\le A$ pointwise. A bound $A$ on the root mean square on the supporting ball $B=B_{Rs}(x)$ also works. In six real dimensions one has

$$
\|\alpha_{\rm harm}\|_{L^2(g)}
\le \|\alpha\|_{L^2(g)}
= s\|\alpha\|_{L^2(h)}
\le s^{-2}\sqrt{\operatorname{vol}_g B}\ A .
$$

The final inequality uses $\operatorname{vol}_h B=s^{-6}\operatorname{vol}_g B$. An ordinary $L^2(h)$ bound $A$ alone stops at $sA$. The old vanishing assertion under that reading is false.

To check the counterexample in the [review](../../reviewer-b/proof-details.md#ball3), take the torus with lengths $(T,T^{-1},1,1,1,1)$ and divide by the free involution that adds a half-turn in the first variable and reverses the last four. The invariant constant two-forms have an orthonormal basis of integral coordinate wedges upstairs, hence every nonzero integral two-class downstairs has harmonic norm at least $1/\sqrt2$. Put $u=x_1\bmod\frac12$, $v=x_2\bmod1$, $s=\sqrt T$. For a smooth unit-integral bump supported in $(-1/4,1/4)$, take

$$
\alpha=(T/s)\chi(Tu/s)\,du\wedge dv
$$

in that arc and extend by zero. The support lies in $B_s$ for $s\ge2$ since its squared distance is at most $(s/4)^2+T^{-2}/4+1$. This is the product of two integral classes. Its harmonic representative pulls back to $2\,dx_1\wedge dx_2$ and has norm $\sqrt2$ on the quotient. The square of the ordinary rescaled norm is $(T/s^3)\int\chi^2\to0$, while the rescaled pointwise supremum is $Ts\|\chi\|_\infty$. The example fails the corrected hypothesis.

Lemma 8.2 itself bounds the volume of a ball. Its two-form applications use pullbacks by maps with a uniform scaled Lipschitz bound. The introduction and the constructions in Chapters 10, 16 and 20 now spell out the pointwise bound. See also the hypothesis in Proposition 2 of the companion paper.

## Smooth manuscript

| Place | Correction and use |
|---|---|
| 7.10 | Require the two alternatives of 7.8. Use cones based at their vertices or blow-downs of a single good space of Euclidean volume growth at a fixed point. The smooth scales tend to zero for each fixed outer index. Goodness alone gives no global holomorphic approximation, as the compact Kummer example illustrates. The constants may depend on the chosen test. |
| 7.15 | First fix the intermediate index and the finite sweep. The homotopy and common collars work for all real classes simultaneously. The equalities along the sweep introduce no product of comparison factors. |
| 9.5 | Extract a subsequence when taking the weak limit of the restricted measures. The alternating radial example rules out a full-sequence conclusion. The next selection argument allows extraction. |
| 12.2–12.3 and 13.5 | The compact sets of fixed tolerance cover the Euclidean regular locus. They can also contain other points. The step using Euclidean tangents applies on the intersection with the regular locus. |
| 16.3 and 22.4 | The rank argument uses real dimension five or, in dimension three, vanishing of the horizontal complex volume form almost everywhere. The latter is an additional hypothesis supplied by the period tests in Sections 19.2 and 20.1 for the respective applications. Three-dimensional collapse alone cannot supply it. |
| 18.3–18.4 | The derivative of the denominator now has an explicit integral formula with a free insertion point. The two normalized cycles have only one common vertex. This keeps the weak factor outside the bracket of strongly converging factors. |
| Section 19.4 and Proposition 19.4 | Choose real lifts only on angular charts. Branches differ by locally constant multiples of the period. The differential inequalities therefore patch before the circle map is extended. |
| 20.4 and 20.6 | The end of the proof of Proposition 10.3 in Section 10.4 gives local strong convergence of gradient components. The angle argument below applies this to circle lifts. The same vertex maps realize the integral balance on all incident edges. |
| 25.1 | In addition to small distortion and close units, impose $d_N(Fx,y)<s'$. Then $F(B_{7s}(x))\subset B_{12s'}(y)$ and $F^{-1}(B_{2s'}(y))\subset B_{4s}(x)$. A global isometry interchanging two charts need not preserve their classes without control of the centers. In 25.6 the centers correspond exactly. The target can be singular. |

### The angle comparison

The Hessian of a nonconstant sine on a flat circle does not vanish. Lift the cosine and sine by the resolvent construction in Chapter 10. On interior regions $U_i=(u_i,v_i)$ stays away from zero. Test the derivatives in the nearly parallel fields against strong energy recoveries. Integration by parts gives weak convergence since the divergences tend to zero. Convergence of the Gram matrix, the uniform gradient bound and convergence of energy give convergence of the norms of the tuples, hence strong convergence. Apply this to both lifts in

$$
d\theta_i=\frac{u_i\,dv_i-v_i\,du_i}{2\pi |U_i|^2}.
$$

The quotient of the corresponding unit complex functions on an overlap has gradient tending to zero in mean square. Poincaré, the uniform Lipschitz bound and doubling give uniform closeness to one constant phase on a smaller ball. Choose the translation within half a turn. Uniformity in the step centers follows by extracting any offending sequence of times on the fixed closed frame interval. In the pairing, the aligned-coordinate error is at most $a_i\epsilon_i$ per step with a common $\epsilon_i\to0$. The bounded phase motion has zero limiting leading coefficient by horizontal vanishing. The sum of $O(1/a_i)$ errors therefore tends to zero. A finite number of frame changes costs only $O(a_i)$ in total.

## Companion papers

* In Proposition 13 of [Specialization of Movable Cones](Specialization-of-Movable-Cones.pdf) and the corresponding argument in [Reduction to the Smooth Case](Reduction-to-the-Smooth-Case.pdf), use the two ample Cartier polarizations $mH_0$ and $mg_*H_0$. Normality and strict transform identify their graded section rings. Taking Proj recovers the map. Numerical equivalence is used for ampleness, with no claim of linear equivalence after taking powers.
* In Lemma 3 of [Smooth Log Canonical Targets in Dimension Three](Smooth-Log-Canonical-Targets-in-Dimension-Three.pdf), the restrictions span the generic section space over $\mathbb C(S)$. This suffices for ratios because the base field is already in the generated field. A specified generic section can have poles elsewhere on the base. Lemma 6 asserts the existence of a common integer $n(p)>0$ obtained by clearing denominators in a rational splitting. Lemma 7 only needs that multiple.
* In [Prime Degrees and Intersection Cubics](Prime-Degrees-and-Intersection-Cubics.pdf), after Lemma 4 use $\tau_{\Omega_X^1}\le 4<a'$ to choose the generating slope. The old variable was undefined.

## Reproducibility and scope

The revised 199-page smooth source archive was extracted and compiled in a fresh directory. All 199 decoded page content streams agree with the distributed PDF. The Python script in that archive passes 234 exact checks, including the norm exponents, the angular differential identity and the two radius margins. These tests address arithmetic only.

The four Lean files have different hypotheses. In an environment with the matching mathlib dependencies, enter the Review directory and run

    for f in DualRay.lean ScaleSelection.lean Specialization.lean FourthLength.lean
    do
        lake env lean -DwarningAsError=true "$f" || exit 1
    done

The default Lake target at the time of the review was DualRay only. The four guides describe the exact scope. In particular no Lean file proves the compactness, regularity, convergence or algebraic-geometric inputs of the threefold conjecture.
