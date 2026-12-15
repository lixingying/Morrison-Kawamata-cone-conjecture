# Second review of the smooth case

The [second source comparison](../../reviewer-b/round-2/revision-check.md) refers to the **198-page** edition of the smooth manuscript, whose PDF hash starts with `f0676fd6abdbbb5d`. All 99 hashes in the second review manifest match the [archived edition](Before-Review-B2.zip). That edition includes the earlier proof using a harmonic residual in Chapter 7. The separate [first response](Response-to-Review-B.md) describes the corrections to the first reviewed edition.

## A rank statement needs a specified test family

The examples in the [report on heat tests](../../reviewer-b/round-2/heat-family.md) expose two ambiguities. I agree that neither almost everywhere generation nor density in the energy norm suffices to transfer a statement outside a set of zero capacity. Also, the two parameter projections of a family of heat kernels can be dense separately while the family misses an entire direction in $L^2$.

The proof of Corollary 13.5 now fixes a single time and a countable dense set of poles $D$ in the space under consideration. It uses

$$
\mathcal T=\operatorname{span}_{\mathbb Q}\{p_1(y,\cdot):y\in D\}.
$$

If $f$ is orthogonal to all the time-$1/2$ kernels with these poles, the continuous function $P_{1/2}f$ is zero on a dense set. Injectivity of the heat operator gives $f=0$. Applying the bounded map $P_{1/2}:L^2\to D(\Delta)$ to this dense span gives graph density in its range. For the nonnegative operator $A=-\Delta$ the range contains $1_{[0,R]}(A)u$ for every $u\in D(\Delta)$, by applying $P_{1/2}$ to $e^{A/2}1_{[0,R]}(A)u$. These truncations converge in graph norm. Rational coefficients suffice by continuity. The argument applies on noncompact spaces as well.

For $\Delta u_j\to\Delta u$ and $u_j\to u$ in $L^2$, the integrated Bochner inequality with nonnegative Ricci curvature gives

$$
\big\|\,|\nabla(u_j-u)|\,\big\|_{W^{1,2}}^2
\le \|u_j-u\|_2\,\|\Delta(u_j-u)\|_2+\|\Delta(u_j-u)\|_2^2 .
$$

For each tuple one can thus pass to a subsequence on which its Gram entries converge quasi-everywhere. Applying this to the countable families in both directions shows that all such graph cores give the same full-rank locus up to zero capacity. Chapters 14, 20, 21, 22 and 23 now use the family specified in 13.5 for this purpose. In particular Theorem 22.4 uses the very family defining $\mathcal U$. There is no enlargement of that locus in its proof. The time used to define this family is independent of the small times used in the heat-kernel integrals in Chapters 18 and 20.

To see the difference in norms on a flat circle, take

$$
b_N(x)=\frac1N\sum_{k=1}^N\frac{\sin(kx)}{k}.
$$

For probability measure, $b_N'(0)=1$, $\|b_N'\|_2^2=1/(2N)$ and $\|b_N''\|_2^2=(N+1)(2N+1)/(12N)$. Thus subtracting $b_N(x)\partial_x f(0,y,z)$ can remove the normal derivative of a trigonometric polynomial on a two-torus in the flat three-torus at arbitrarily small energy cost. The trace condition survives in graph norm. In the collapsing flat model of the review, all gradients in this smaller family lose a direction at $x=0$ whereas $|\partial_z\sin z|$ is positive on a patch of the same hypersurface. This refutes the weaker formulation of 22.4. These examples do not test the later period lower bound.

## A different argument in Chapter 7

The [direct gluing proof](Gluing-Two-Forms-along-Singular-Curves.pdf) works under the stated local geometric hypotheses. If the regular periods tend to zero, let $D(h)$ be the upper limit of the largest distance from exact forms on radius-$h$ balls at the specified centers. With distances in the new units, the estimate is

$$
\limsup_i E_i(y_i,1)\le C\liminf_{h\downarrow0}D(h)/h .
$$

The key step in Lemma 7.19 is to normalize differences of inner local primitives on a common regular shell before adding them using a partition of unity. This controls the additive constants on triple overlaps, including when the original two-forms have unbounded norms. There are $O(h^{-2})$ balls along the singular curves, with bounded overlap. The exponent $p>1$ in Proposition 7.20 is enough. The explicit example in the note has $D(h)$ comparable to $h$ and nonzero unit error.

The revision omits Proposition 4.5, the second assertion of 7.5 and the harmonic residual step in 7.20. For 7.12 the bounded primitive comes from the finite cocycle formula with a zero cocycle on a refinement. The local estimate in Lemma 5.3 now makes the lower volume ratio in its constant explicit. All versions still need the separate arguments about limits at moving centers and symplectic slices. The analytic steps remain open to verification.
