# The Morrison–Kawamata cone conjecture in dimension three

**[Proof map](https://www.xingyingli.com/Morrison-Kawamata-cone-conjecture/)** · [Main paper (PDF)](Morrison-Kawamata-Threefolds.pdf) · [Offline reader](Proof.html) · [Question 1.5 in dimension three (PDF)](Smooth-Log-Canonical-Targets-in-Dimension-Three.pdf) · [Three articles and their dependencies](Papers/README.md) · [Build instructions](BUILD.md)

The main paper treats the conjecture for complex projective ℚ-factorial klt
Calabi–Yau threefold pairs with effective real boundary.
[Theorem A](https://www.xingyingli.com/Morrison-Kawamata-cone-conjecture/#read/theorem.A) on
page 1 states the effective nef, effective movable and effective cone
assertions. The argument remains open to independent mathematical review.

> ### How the proof took shape — [**My conversation with Codex**](https://chatgpt.com/s/cx_6b2d2c6e7ed08191b69e09101367967f)
>
> The Codex conversation and GitHub records indicate that both the
> [281-page original manuscript](https://chatgpt.com/s/cx_6b2d2c6e7ed08191b69e09101367967f#item-58-1642)
> and its [279-page revision](https://chatgpt.com/s/cx_6b2d2c6e7ed08191b69e09101367967f#item-58-1763)
> existed by **14 December 2026**. Both archived versions contain the main theorem and its proof.
>
> Codex reported recompiling the revision at least **21 h 20 min 39 s** before GitHub recorded the
> [creation of the `main` branch](https://api.github.com/repos/lixingying/Morrison-Kawamata-cone-conjecture/activity?activity_type=branch_creation)
> at 18:33:17 on 15 December 2026 (Beijing time).
>
> **[How to verify Xingying Li’s research timeline](Research-timeline.md)** · [Source excerpts](Source-excerpts.md)

[![Dependencies among the 166 numbered results in the main paper](Website/proof-map.svg)](https://www.xingyingli.com/Morrison-Kawamata-cone-conjecture/)

## Reading the main paper

The contents on page 3, the PDF bookmarks and the reader follow the
[same outline](Papers/README.md#structure-of-the-main-article). Section 1
and Parts I–VII treat smooth simply connected threefolds with trivial
canonical bundle. Theorem 25.7 assembles the geometric estimates. Part VIII
gives the reduction to this case for threefold pairs. The last proof on
page 192 applies Theorems 25.7 and 26.1 to prove Theorem A.

The root PDF and reader match the undated [build](BUILD.md) of the main paper.
The [editorial comparison](Review/Rechecking.md#undated-drafts) matched
all 417 mathematical arguments to the reviewed text. After the notation in
[Section 8.4](Review/Rechecking.md#section-84-release) was clarified, all
11 affected arguments were reassessed. Each abstract has a separate
comparison with the results it summarizes.

*AI disclosure and author note* on page 192 describes how the author used
OpenAI Codex (GPT-6.3 Astra) to develop the proofs and write the paper, and
how GPT-6.3 Astra and Claude Opus 5.5 served as independent AI reviewers.
Each paper links to this repository.

The note also describes the independent work of
[Jihao Liu](https://jihaoliu.org/abs/2612.0044/) and the author on the nef
and movable cone conjectures in dimension three. It records the chronology
of the two manuscripts, including the [first version of this paper on Hexagon](https://hexagonmath.org/2612.03531v1).

Select Theorem A on the [dependency map](https://www.xingyingli.com/Morrison-Kawamata-cone-conjecture/#map/A)
or press `/` to search. The [reader guide](Website/README.md) explains how
the map distinguishes dependencies from citations. To read offline, save
`Proof.html` and the 195-page PDF in the same folder and open `Proof.html`
in a browser. The [source register](Papers/Sources.md)
records earlier work on the degree, period and descent arguments.

## Two separate papers

* **Specialization of movable cones of Calabi–Yau threefolds** gives a lifting
  theorem and an alternative proof of specialization. The main argument
  uses the comparison of prime degrees in Theorem 26.2.
* **[Smooth log canonical targets of minimal threefolds](Smooth-Log-Canonical-Targets-in-Dimension-Three.pdf)**
  addresses [Li and Li’s Question 1.5](https://arxiv.org/html/2609.03305v2)
  in dimension three.

Run `python3 Papers/build.py` after installing the [build dependencies](BUILD.md).
The [article review](Review/Rechecking.md) covers all three typescripts and
their [shared dependency graph](Review/Articles/Direct.tsv). Its [journal](Review/Articles/ReviewLog.jsonl)
starts without transferred approvals. The [review of the three papers](Review/Articles/Reviewer-E.md)
records the corrections in Sections 18 and 24 and the checks on
[77 affected arguments](Review/Articles/Reviewer-E-Impact.tsv).

The optional `--zip` flag requires a complete review of the current text.
The local archive at `Papers/build/Threefold-papers.zip` contains all three
PDFs, three self-contained LaTeX files and the reader. The repository
tracks the main PDF, its HTML reader and the PDF on smooth targets.

## Combined volume and review history

The [226-page manuscript](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/blob/threefolds-226/Morrison-Kawamata-Threefolds.pdf)
and [original reader](https://github.com/lixingying/Morrison-Kawamata-cone-conjecture/blob/threefolds-226/Proof.html)
belong to the tag `threefolds-226`. The full audit history runs from
`7f117c0` (exclusive) to `1cf522a` on `audit_1216`.

The [17 December revision](Review/Reviewer-D.md) corrected two citations and
proved the local chart and orientation used in Section 14.4. Its
[impact table](Review/Reviewer-D-Impact.tsv) identifies both reviews of the
96 affected nodes. The fourth round of AI review at `a9187ff` covered all
410 nodes of that combined text. The [earlier journal](Review/ReviewLog.jsonl)
applies to that text. The [article
comparison](Papers/README.md) describes the separate checks on the split.

The [revision history](Review/Revision.md) also documents the 224-page
checkpoint. The [190-page audit](Review/Verification-190/Verification.pdf),
[claims](Review/Verification-190/Claims.tsv) and
[dependency graph](Review/Verification-190/Graph.html) apply to the tag
`smooth-190-audit` at `a53778f`.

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
