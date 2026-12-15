# The cone conjecture in dimension three

This is a proposed argument for the absolute effective nef and effective movable conjectures for complex projective Q-factorial klt Calabi–Yau threefold pairs. Treat the new claims as research material for review. No external validation is implied.

## Suggested reading order

[The cup product argument](Review/Cup-Products-of-Swept-Classes.pdf) gives a common proof of the degree-two and degree-three period tests by moving balls in Chapter 17. The real potential in Corollary 20.11 now requires no bound on the second Betti numbers. The separate disjoint graph argument remains in the earlier versions.

The [second response](Review/Response-to-Review-B2.md) specifies the graph core in Corollary 13.5 and Theorem 22.4. The [second archived edition](Review/Before-Review-B2.zip) matches all 99 hashes from that review. Lemma 7.19 now uses [direct gluing along singular curves](Review/Gluing-Two-Forms-along-Singular-Curves.pdf), including a critical-rate test in the companion note.

The [response to the December 14 review](Review/Response-to-Review-B.md) records the incorrect norm hypothesis, restrictions on the intermediate spaces and marked centers, and details of the new argument for angular coordinates. The [reviewed sources](Review/Before-Review-B.zip) are preserved with their checksums.

Begin with [the ten-page conditional implication](Review/Smooth-Threefolds-Conditional-Core.pdf). Then check the proposed proofs of its inputs in [the 190-page smooth case](Smooth-Case/Smooth-Threefolds.pdf). The [21-page internal review](Review/Smooth-Case-Audit.pdf) checks the implications and flags steps for independent verification. The [reading guide](Smooth-Case/README.md) gives the correspondence with the 279-page reference. 

After checking the smooth statement, see [the direct 12-page reduction to pairs](Review/Specialization-of-Movable-Cones.pdf). Theorem 1 there proposes a lifting result for a finite-index subgroup independently of the conjecture. Proposition 10 detects movability by comparing volumes on two fibres. Theorems 2 and 3 give the conditional descent. The abstract steps have a [Lean proof](Review/Specialization.lean), [statement guide](Review/Specialization.md) and [source package](Review/Specialization-Lean.zip). An [alternative reduction](Review/Reduction-to-the-Smooth-Case.pdf) uses prime degrees and the finiteness of polarized models.

[Weak endpoint estimates for angular fields](Review/Weak-Endpoint-Estimates-for-Angular-Fields.pdf) proves the common truncation bound in Chapters 20, 21 and 23. Its interval example tests the sharpness of the scalar hypothesis. Section 20.3 of the smooth manuscript uses a reflection to treat all ranks at once. The sixth page of the note gives a stronger weak third power bound.

The [dual ray criterion](Review/A-Dual-Ray-Criterion.pdf) gives the convex argument in arbitrary dimension and shows how to dispense with the lengthy chain of local deformations in Chapter 4 of the reference version. The abstract bound on lattice minima in that criterion has a [Lean proof](Review/DualRay.lean) with a [guide to its exact assumptions](Review/DualRay.md) and a [reproducible source archive](Review/DualRay-Lean.zip). This formal check ends before the passage to fundamental domains and takes the geometric estimates as hypotheses.

The [five-page note on ordinary jets](Review/A-Jet-Determinant-in-Characteristic-Zero.pdf) gives a characteristic-zero alternative to the two reductions modulo a prime in the reference manuscript. Proposition 2.3 now uses the maximal minors of the multiplication map for the polars of one plane form. The [quantitative prime estimate](Review/Prime-Degrees-and-Intersection-Cubics.pdf) improves the explicit constant in Proposition 2.3 and bounds the cubic in terms of the divisor minimum.

The [archived 212-page argument](Review/Smooth-212.zip) includes the full proof attempted for the second Chern bound in characteristic zero. The smooth case above now uses only the real cubic and the minimum on classes with zero square. The [201-page version](Review/Smooth-201.zip) keeps a separate global estimate on the surface in a cylindrical limit. The latest proof treats that case with the same vector field as in Chapter 23.

The [interior estimate for one-forms](Review/One-Forms-under-a-Lower-Ricci-Bound.pdf) proposes a stronger version of Chapter 4 with just a lower Ricci bound. The [previous Chapter 7](Review/Smooth-Qualitative.zip) contains the qualitative argument. The [estimate in Proposition 7.20](Review/Period-Tests-and-Local-Exactness.pdf) holds for arbitrary exponents below one under the geometric hypotheses there. The abstract selection theorem and the new recurrence of 7.16 have a [Lean proof](Review/ScaleSelection.lean), [guide](Review/ScaleSelection.md) and [source package](Review/ScaleSelection-Lean.zip). The [197-page version](Review/Smooth-197.zip) uses a weighted supremum and the earlier argument on the four-dimensional cylinder.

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

The [application to Question 1.5](Review/Smooth-Log-Canonical-Targets-in-Dimension-Three.pdf) treats smooth log canonical targets for a fixed smooth minimal threefold. It separates a proposed proof in positive Kodaira dimension from the remaining use of the smooth cone assertion in Kodaira dimension zero. The [verification notes](Review/Verification-Notes.pdf) refer to the 33-chapter reference text and describe the status of the internal review.

## The 279-page reference text


Start with Chapter 1 for the statement, quantities, dependency map and review priorities. Chapter 5 is the convex argument, Chapter 32 applies it, and Chapter 33 states the consequences and limitations. The later proof of the smooth case is independent of the smoothing construction used to pass to singular pairs. The segment on Question 1.5 of Li and Li only concerns the numerically trivial canonical class in dimension three.

The companion source archive contains a standalone LaTeX project. The master file is `main.tex`. In the extracted directory run `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex` with a full TeX Live installation that includes Source Sans and Latin Modern. All bibliographic entries and chapter files are included. External papers and supplied drafts are cited, without embedding their PDFs.

The manuscript uses local notation within chapters. The first minimum in degree two is computed with ordinary Riemannian volume unless a chapter explicitly normalizes the measure. In particular do not substitute a probability normalization in the final application. The proof uses both genuinely effective integral divisors and, after a nonvanishing argument, integral classes in the closed pseudo-effective cone.

This consolidated manuscript supersedes the individual exploratory drafts in the project for the threefold argument. The original source papers and working notes are unchanged.

## Proof review

The first revision has 279 PDF pages. The review folder, distributed alongside this source project, contains a separate seven-page review and a standalone eleven-page algebraic reduction. The reduction includes a proof of finiteness of bounded polarizations on the lifted special models, with a direct argument for polarized separatedness. It provides an alternative to the constructibility input of Chapter 2 in the threefold application. Its Theorem 1 is conditional on the movable assertion in the smooth simply connected case.

In the reference manuscript the shortest route through the logical dependencies is Section 2.2, Chapters 3 through 5, and Chapter 32. Check the metric assertions invoked there against Chapters 6 through 31. Only then use the passage to pairs and the consequences of Chapter 33. The companion Python script tests explicit algebraic identities and small combinatorial examples. The tests do not verify the geometric or analytic arguments.
