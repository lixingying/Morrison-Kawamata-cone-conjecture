# Smooth simply connected threefolds with trivial canonical bundle

This 230-page English manuscript is a proposed proof. It gives a shorter route through the threefold argument for mathematical checking. Theorem 1.1 is an implication with three explicitly stated hypotheses. Theorem 25.7 assembles the proposed proofs of those hypotheses. Neither the numerical tests nor the internal review establish the analytic or geometric claims.

## Reading order

1. Read Sections 1.1–1.5 for the conditional implication. In Lemma 1.2 the **destination** has to be kept fixed throughout the flop calculation. Proposition 1.3 controls classes of bounded degree modulo the numerical group. Proposition 1.5 isolates an unconditional rank-two statement about the divisor minimum.
2. For input A check Lemma 2.26 and the two uses of the characteristic-p argument in Chapter 2. For B check Theorem 3.1 and Proposition 3.4. It matters that the sloping line encounters the same labels as those counted by the local deformation.
3. For C read Chapter 25 and Theorem 24.2 first. The short-diameter case invokes Chapter 8, hence Chapters 4–7. The long-diameter case invokes Chapters 9–24. The dimension of a metric limit in those chapters is a real dimension. The Riemannian volume in the threefold application is 1/6.
4. For the passage to singular varieties and pairs see the separate English note *Reduction to the smooth simply connected case in dimension three*. The hypothesis there is the effective movable statement for every smooth simply connected projective threefold with trivial canonical bundle. That reduction does not supply any of the three inputs here.

## Correspondence with the 279-page reference text

| Smooth case | Reference | Change in reasoning |
|---|---|---|
| 1 | 1, 2.2, 5 | A maximum formula for volume and its second derivative gives the Hodge norm on real walls. A line in the kernel of the integral functional gives both exits. |
| 2–3 | 3–4 | Use the minimum of Chern degrees under flops. The strict cubic gap still uses splitting multiplicities. |
| 4–5 | 6–7 | Fix one center for the dyadic argument. Transfer to bounded one-forms on the regular locus. Use a penalized least squares problem for the successive corrections of the potential. |
| 6–8 | 8–10 | Use that transfer on the orbifold part and apply the uniform ball from Chapter 1. |
| 9–10 | 11–13, 22 | Use one frame argument for local translation quotients and products with lines. |
| 11–13 | 14–15, 24 | Use the same final gradient argument in the two dimensions. |
| 14–16 | 16–18 | Extend smooth charts by translating along the lifted flow. Control the remaining singular orbits. |
| 17 | 19, 25 | Prove the two moving-ball statements together. |
| 18 | 20–22 | Separate the differentiated heat kernels by blank kernels. The commutator acts at fixed time. |
| 19 | 23 | Apply scalar Bochner to the harmonic angle, then invert its squared gradient. |
| 20–24 | 26–31 | Use one calculation with the covolume of the leading character lattice. The rank-three case uses a real two-plane. |
| 25 | 32–33 | Use the common four-period, its sign and its size. The dual estimate follows already from the ball in Chapter 1. |

The changed proofs require verification in their own right. In particular a pointwise calculation on a flat quotient does not give strong convergence of the heat cycles. Lemma 18.3 addresses this extra step. Also, almost everywhere rank statements alone do not control the singular terms in Chapter 23. Check the capacity argument and the cutoffs in Chapters 12, 13 and 22.

## Reproduction

Extract the companion source archive. Its master file is `main.tex`. With a full TeX Live installation including Source Sans and Latin Modern run

    latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

The source includes its bibliography. Run the optional exact tests with Python 3.9 or newer, without third-party packages

    python3 check_smooth.py

The first 62 checks retain the chapter numbering of the 33-chapter reference text. The additional checks use the numbering above. They test identities, finite instances and inequalities between constants. In particular the Fourier test of the commutator concerns a smooth flat model. It does not test convergence under collapse.
