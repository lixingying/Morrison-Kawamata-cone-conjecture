# The cone conjecture in dimension three

This is a proposed argument for the absolute effective nef and effective movable conjectures for complex projective Q-factorial klt Calabi–Yau threefold pairs. Treat the new claims as research material for review. No external validation is implied.

## Audit of the combined volume

The [17 December 2026 edition](Review/Revision.md) is tagged
`threefolds-226`. The [226-page manuscript](Morrison-Kawamata-Threefolds.pdf)
and [offline reader](Proof.html) are in the repository root. The
[audit_1216 branch](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/tree/audit_1216)
preserves the 166 review commits through `1cf522a`.

The [revision](Review/Reviewer-D.md) updates two references and proves
the local chart and orientation used in Chapter 14.
The [impact table](Review/Reviewer-D-Impact.tsv) gives the journal lines
for both reviews of each of the 96 affected nodes. The subsequent
whole-volume AI review at `a9187ff` covered all 410 nodes on unchanged
text. See the [build instructions](BUILD.md) to reproduce this edition.

The [16 December 2026 checkpoint](Review/Revision.md#combined-volume-review-on-16-december-2026)
uses the mathematical sources and review journal at `7fdb5a5`. The 224-page
manuscript retains its 15 December cover date. Three rounds of AI review
are recorded. The final round covered all 407 nodes on unchanged text.
Independent mathematical review remains necessary.

The [current review procedure](Review/Rechecking.md) starts from the exact
manuscript at `7f117c0`. The [journal](Review/ReviewLog.jsonl) records
review decisions, corrections and reopened arguments. Rebuild and run
`python3 Review/recheck.py --export` for current coverage. The files at
the repository root are the last milestone. Local drafts are generated in
`Complete/build/`.

## Current edition

Open [Proof.html](Proof.html) locally in a browser. The map, text, mathematics, search and seven Lean companions work offline. Keep [Morrison-Kawamata-Threefolds.pdf](Morrison-Kawamata-Threefolds.pdf) in the same directory for page links. These are the two files in the [portable edition](Threefold-Reading-Edition.zip) when built locally.

Select a numbered result on the map or press `/` to search. Solid lines represent references in statements and identified proofs. Dashed lines are editorial reading links. See the [map conventions](Website/README.md) for the limits of this presentation.

Page 2 of the complete English manuscript gives the proposed statement and connects the four texts. Chapters 1–25 develop the smooth case. Chapter R treats threefold pairs, Chapter S gives a second proof of the specialization implication, and Chapter Q addresses smooth log canonical targets. The letters distinguish results such as Theorems R.2 and S.2. The PDF uses one continuous page count, internal links and a common bibliography.

The [volume driver](Complete/volume.tex) reads the latest chapter and note sources through [the build script](Complete/build.py). This PDF is the only tracked PDF. The older 279-page text and the review of the 190-page smooth draft are historical versions.

## Individual manuscripts

The local [revision package](Threefold-Revision.zip) contains the four English manuscripts, their sources and the companion checks. The [standalone source archive](Smooth-Case/Smooth-Threefolds-source.zip) contains only the smooth manuscript and its algebraic checks.

1. Start with the [smooth threefold manuscript](Smooth-Case/Smooth-Threefolds.pdf) and its [reading guide](Smooth-Case/README.md). Chapter 1 gives the conditional implication. Theorem 25.7 assembles the proposed geometric inputs, and Corollary 25.8 treats finite fundamental groups.
2. For the reduction to pairs, [Reduction to the smooth case](Review/Reduction-to-the-Smooth-Case.pdf) contains the common geometric lemmas and the argument by prime degrees. Proposition 11 states the specialization hypothesis used to finish the reduction. A second proof of that hypothesis is [Specialization of movable cones](Review/Specialization-of-Movable-Cones.pdf), Theorem 2. That note also treats lifting of a finite-index subgroup in Theorem 1 and detection of movability by volume in Proposition 9. Its abstract arguments have a [Lean proof](Review/Specialization.lean) and a [guide](Review/Specialization.md).
3. The [application to Li and Li’s Question 1.5](Review/Smooth-Log-Canonical-Targets-in-Dimension-Three.pdf) concerns smooth log canonical targets of a fixed smooth projective minimal threefold. The positive Kodaira dimension argument and the case of positive augmented irregularity are separate from the proposed smooth cone proof. The general threefold corollary is conditional.

The [revision notes](Review/Revision.md) record the proof changes, new numbering and scope of the checks. The [190-page audit](Review/Verification-190/Verification.pdf), [claims](Review/Verification-190/Claims.tsv) and [dependency graph](Review/Verification-190/Graph.html) apply to the Git tag `smooth-190-audit` at `a53778f`. Keep their status labels attached to that revision. See [BUILD.md](BUILD.md) for compilation and replay.

## Companion results and earlier drafts

The [earlier conditional implication](Review/Smooth-Threefolds-Conditional-Core.pdf) includes the separate Picard rank two argument. The [earlier internal review](Review/Smooth-Case-Audit.pdf) and the [first](Review/Response-to-Review-B.md) and [second](Review/Response-to-Review-B2.md) responses use the numbering of the drafts they discuss. The corresponding archives are [Before Review B](Review/Before-Review-B.zip) and [Before Review B2](Review/Before-Review-B2.zip).

[The cup product argument](Review/Cup-Products-of-Swept-Classes.pdf) treats both period tests in Chapter 17. Theorem 17.1 gives the real potential in Chapter 23 without a second Betti number bound. The proof of Theorem 22.2 uses the same countable heat family as Corollary 13.5.

[Weak endpoint estimates for angular fields](Review/Weak-Endpoint-Estimates-for-Angular-Fields.pdf) proves the common truncation bound in Chapters 20, 21 and 23. Its interval example tests the sharpness of the scalar hypothesis. Section 20.3 of the smooth manuscript uses a reflection to treat all ranks at once. The sixth page of the note gives a stronger weak third power bound.

The [dual ray criterion](Review/A-Dual-Ray-Criterion.pdf) gives the convex argument in arbitrary dimension and shows how to dispense with the lengthy chain of local deformations in Chapter 4 of the reference version. The abstract bound on lattice minima in that criterion has a [Lean proof](Review/DualRay.lean) with a [guide to its exact assumptions](Review/DualRay.md) and a [reproducible source archive](Review/DualRay-Lean.zip). This formal check ends before the passage to fundamental domains and takes the geometric estimates as hypotheses.

The [five-page note on ordinary jets](Review/A-Jet-Determinant-in-Characteristic-Zero.pdf) gives a characteristic-zero alternative to the two reductions modulo a prime in the reference manuscript. Proposition 2.3 now uses the maximal minors of the multiplication map for the polars of one plane form. The [quantitative prime estimate](Review/Prime-Degrees-and-Intersection-Cubics.pdf) improves the explicit constant in Proposition 2.3 and bounds the cubic in terms of the divisor minimum.

The [archived 212-page argument](Review/Smooth-212.zip) includes the full proof attempted for the second Chern bound in characteristic zero. The smooth case above now uses only the real cubic and the minimum on classes with zero square. The [201-page version](Review/Smooth-201.zip) keeps a separate global estimate on the surface in a cylindrical limit. Chapters 21 and 23 now use the common weak divergence formula in Chapter 20.

The [interior estimate for one-forms](Review/One-Forms-under-a-Lower-Ricci-Bound.pdf) proposes a stronger version of Chapter 4 with just a lower Ricci bound. The [previous Chapter 7](Review/Smooth-Qualitative.zip) contains the qualitative argument. [Gluing along singular curves](Review/Gluing-Two-Forms-along-Singular-Curves.pdf) gives details for Lemma 7.19. The revised proof of Proposition 7.20 uses a [single choice of ball](Review/JointScale.lean). The [previous proof](Review/Period-Tests-and-Local-Exactness.pdf) and the recurrence in Proposition 7.16 have a [Lean file](Review/ScaleSelection.lean), [guide](Review/ScaleSelection.md) and [source package](Review/ScaleSelection-Lean.zip). The [197-page version](Review/Smooth-197.zip) uses a weighted supremum and the earlier argument on the four-dimensional cylinder.

[Localized two-classes and transverse fibres](Review/Localized-Two-Classes-and-Transverse-Fibres.pdf) proves the radius powers in Lemma 7.4, tests them on a compact resolution and explains how to fix the ordinary fibre before choosing the small symplectic slices in 7.10.

A separate [uniform Sard estimate](Review/Uniform-Sard-Estimate.pdf) gives the harmonic-map input for the transverse surface even without a Betti number bound. The [estimate along geodesics](Review/Equal-Radius-Balls-along-Geodesics.pdf) gives an exponential moment for volume comparisons and the linear failure bound of Proposition 9.13. The measure argument has a [Lean proof](Review/GeodesicMaximal.lean), [guide](Review/GeodesicMaximal.md) and [source package](Review/GeodesicMaximal-Lean.zip). The [density estimate](Review/Densities-and-Mass-at-a-Change-of-Scale.pdf) compares every pair of nested radii under measured convergence. A zero mass in the chosen units is characterized by an additional line in the separately normalized limit. It is used in Chapters 9, 11, 13 and 20–22. The [determinant of the parallel volume form](Review/Detecting-the-Last-Gradient.pdf) gives a separate way to recover full rank in real dimension five.

[The fourth period and volume ratios](Review/The-Fourth-Period-and-Volume-Ratios.pdf) shows how to identify the fourth period by the supremum of volume ratios under the assumptions in Section 3 of that note. The proof in 24.2 and 25.4 of the smooth manuscript uses only the intermediate radii.

The [flat heat-kernel calculation](Review/Sixth-Derivatives-of-Flat-Heat-Kernels.pdf) gives a finite test for the last subgroup used in Chapter 18. The [ball estimate and the fourth period](Review/A-Ball-Estimate-and-the-Fourth-Period.pdf) isolate the last size and sign estimates in Chapters 8 and 24–25. The numerical and selection arguments have a [Lean proof](Review/FourthLength.lean), [guide](Review/FourthLength.md) and [source package](Review/FourthLength-Lean.zip). The [earlier proof of 25.4](Review/Smooth-195.zip) uses the product of the last two lengths.

[Sobolev estimates on random images](Review/Sobolev-Estimates-on-Random-Images.pdf) treats the analytic estimate in 20.4 with examples for the limiting exponents. Its last page gives the application to Chapters 20 and 21. [Heat coordinates on entire geodesics](Review/Heat-Coordinates-on-Entire-Geodesics.pdf) gives an independent proof of rank along typical geodesics with finitely many coordinates at a fixed time, even on compact spaces of arbitrary essential dimension with the stated synthetic Ricci bound. This conclusion alone does not give the capacity assertions in the full argument.

[Flat completions and Killing fields](Review/Flat-Completions-and-Killing-Fields.pdf) gives a direct proof of the extension statements in 15.2 and 15.3. It uses Hausdorff covers and includes an example showing the sharpness of the dimension hypothesis for arbitrary completions.

[Integral periods and finite affine systems](Review/Integral-Periods-and-Finite-Affine-Systems.pdf) checks the endpoint phases in 20.6 by inverse images of a regular value. It also gives the sharp finite consistency bound for abstract affine data and its application in the three angular ranks.

[Inverse densities and the regular Weyl law](Review/Inverse-Densities-and-the-Regular-Weyl-Law.pdf) studies the density in Chapter 11, including finite-scale estimates under possible dimension loss. Section 11 of this note gives the two-variable estimate for angular covolume in Lemma 20.2. The additional Weyl result is independent of the cone argument.

[Two heat times and the last direction](Review/Two-Heat-Times-and-the-Last-Direction.pdf) gives the real-variable argument completing Theorem 13.1 and determines its sharp scalar threshold. See the [Lean proof](Review/LastDirection.lean), [guide](Review/LastDirection.md) and [source package](Review/LastDirection-Lean.zip).

The [earlier treatment of the last direction](Review/Smooth-196.zip) includes the original entropy argument for 13.4. The [earlier 199-page version](Review/Smooth-199.zip) with its internal review preserves the previous proofs.

The [verification notes](Review/Verification-Notes.pdf) concern the 33-chapter reference text.

## The 279-page reference text


Start with Chapter 1 for the statement, quantities, dependency map and review priorities. Chapter 5 is the convex argument, Chapter 32 applies it, and Chapter 33 states the consequences and limitations. The later proof of the smooth case is independent of the smoothing construction used to pass to singular pairs. The segment on Question 1.5 of Li and Li only concerns the numerically trivial canonical class in dimension three.

The companion source archive contains a standalone LaTeX project. The master file is `main.tex`. In the extracted directory run `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex` with a full TeX Live installation that includes Source Sans and Latin Modern. All bibliographic entries and chapter files are included. External papers and supplied drafts are cited, without embedding their PDFs.

The manuscript uses local notation within chapters. The first minimum in degree two is computed with ordinary Riemannian volume unless a chapter explicitly normalizes the measure. In particular do not substitute a probability normalization in the final application. The proof uses both genuinely effective integral divisors and, after a nonvanishing argument, integral classes in the closed pseudo-effective cone.

The 279-page text records the original synthesis. Use the current edition above for the revised proof.

## Proof review

The degree reduction gives an alternative to the constructibility input of Chapter 2 in the reference text. Lemmas 5–6 and Proposition 7 there concern lifting marked models, separatedness and the finiteness of bounded polarizations.

In the reference manuscript the shortest route through the logical dependencies is Section 2.2, Chapters 3 through 5, and Chapter 32. Check the metric assertions invoked there against Chapters 6 through 31. Only then use the passage to pairs and the consequences of Chapter 33. The companion Python script tests explicit algebraic identities and small combinatorial examples. The tests do not verify the geometric or analytic arguments.
