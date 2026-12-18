# Three articles from the threefold argument

The [main paper](../Morrison-Kawamata-Threefolds.pdf) and its
[reader](../Proof.html) concern the cone conjecture in dimension three.
The [build](../BUILD.md) also produces two short papers. Each has a separate
title, abstract, numbering, bibliography and self-contained LaTeX source.
The short papers cite the main paper where they use one of its results.

[The shared template](article.tex) prints Xingying Li as the author, with
the affiliation and two email addresses after the bibliography. The
mathematics Gmail address comes first. Before the references, the main
paper has an unnumbered section *AI disclosure and author note*. Its
[second paragraph](author-note.tex) credits Jihao Liu’s independent work
and gives the chronology in Beijing time. The citation to Liu’s Theorem 1.3
is [98], preserving the numbering of the 97 sources cited in the argument.
The short papers retain *AI assistance and review*.
[The article builder](manuscripts.py) supplies the author information,
the review text and the repository link to both formats.
The PDF author and the repository address are distinct fields.

## Structure of the main article

The introduction states Theorem A. The printed contents on page 3, PDF
bookmarks and reader follow the same order. Section 1 sets out the
conditional argument before Part I. The [heading styles](main-headings.tex)
place the introduction, the eight parts, the author note and the references
at the same level. Each part opens on a new page with its first section.

| Part | Title | Sections | First page |
| --- | --- | --- | ---: |
| I | Divisor degrees and harmonic norms | 2–3 | 12 |
| II | The noncollapsed case | 4–8 | 22 |
| III | Scales and frames in a collapse | 9–13 | 65 |
| IV | Limits of real dimension five and four | 14–17 | 100 |
| V | The vertical space in real dimension three | 18–19 | 131 |
| VI | Angular periods and the fourth length | 20–24 | 145 |
| VII | The integral functional | 25 | 177 |
| VIII | Reduction to threefold pairs | 26 | 182 |

The first seven divisions come from [the original order](../Smooth-Case/order.tex).
Part VIII contains only the reduction used by the main article.

## Where the arguments went

| Combined volume at `threefolds-226` | Article | Role |
| --- | --- | --- |
| Chapters 1–25 | Main, Sections 1–25 | The smooth simply connected case |
| Chapter R | Main, Section 26 | Reduction from klt pairs to the smooth case |
| Application `Pairs-R` | Main, Theorem A | Joint application of Theorems 25.7 and 26.1 |
| Chapter S | *Specialization of movable cones of Calabi–Yau threefolds* | Lifting pseudo-automorphisms and a second specialization argument |
| Chapter Q and the target argument in 25.7–25.8 | *Smooth log canonical targets of minimal threefolds* | Smooth targets in Li and Li’s Question 1.5 |

The main article has no premise in either short paper. The 165 numbered
results from Chapters 1–25 and R retain their order, with R.n becoming 26.n.
Theorem A states the former final application on page 1. Its proof is the
last proof of Section 26. The graph contains 163 other numbered results
upstream of A. Results 7.21 and 25.8 are consequences outside that chain.

## Checks at the boundaries of the split

* **Theorem 25.7.** The degree bound and the effective, effective movable
  and effective nef conclusions precede the old paragraph on real
  boundaries. The proof of these assertions ends with Theorem 1.1. No step
  in it requires finiteness of log canonical targets. Corollary 25.8 now
  invokes Section 1.6 after descending the bound and effectivity. Its
  statement inherits exactly the narrower scope of Theorem 25.7.
* **Theorem A.** Theorem 26.1 requires the effective movable assertion for
  every smooth simply connected projective complex threefold with linearly
  trivial canonical bundle. Theorem 25.7 has the same scope and supplies
  this assertion. Section 26.1 fixes the coefficient-preserving actions,
  numerical images, and intersections with the effective cone for real
  boundaries. In Section 26.7 the specialization needed by Proposition
  26.11 is supplied by Theorem 26.2. This proves the conditional reduction
  before the final application.
* **Specialization.** Theorem 1 concerns lifting a finite-index subgroup in
  a fixed smoothing. Theorem 2 obtains descent by a one-sided comparison
  of movable classes. It uses the lifting of marked models and common opens
  in Lemmas 26.5–26.6. It needs neither the group index assertion of
  Theorem 1 nor the prime-degree comparison of Theorem 26.2. Theorem 3
  supplies Theorem 2 as the specialization premise of Proposition 26.11.
  Its smooth-case hypothesis remains explicit.
* **Smooth targets.** Theorem 1 covers positive Kodaira dimension and the
  case of Kodaira dimension zero with a finite étale cover of positive
  irregularity. The remaining case in Corollary 2 uses the smooth
  simply connected hypothesis on the universal cover and Proposition
  26.10 for finite quotient descent. Only an application of this corollary
  needs the movable assertion of Theorem 25.7. The last paragraph of
  Section 9 preserves the direct real-boundary argument from the old
  Theorem 25.7, including its finite fundamental group variant. It uses the
  cone assertions of 25.7–25.8 and Section 1.6 and is separate from the proof
  of the corollary.

## Sources and review

[manuscripts.py](manuscripts.py) uses the mathematical sources in
[Smooth-Case](../Smooth-Case) and [Review](../Review). The new main
[introduction](intro.tex) and [final proof](conclusion.tex) are ordinary
LaTeX. [article.tex](article.tex) sets the common AMS article format.
[transitions.tex](transitions.tex) contains the revised connecting passages.
[editing.py](editing.py) checks their positions and applies a small spelling
list without changing formulae, labels or citation keys. The
[source register](Sources.md) preserves the titles, locators and uses of
the ten previously listed unpublished sources. It accompanies the portable
source distribution.

[compare.py](compare.py) compares 183 statements and 178 proof blocks with
the current chapter and companion sources, allowing the changes listed
above and updated locators. These sources include the
[normalizations in Sections 18 and 24](../Review/Articles/Reviewer-E.md).
The comparison does not require an earlier printing. It checks the
transfer of the argument for real boundaries
and compares all 641 displays in Sections 1–26, including displays outside
proofs. The list of actions formerly repeated in Section 26.1 is compared
with Theorem A after expanding the four operator names.
[check.py](check.py) resolves every numbered citation from the short papers
against the compiled main paper and checks the parts, printed contents,
page destinations and hierarchy of the bookmarks. [dependencies.py](dependencies.py) checks
the recorded graph for cycles and checks the full set of numbered
prerequisites for each displayed result after projecting through intervening
passages.

The [article register](../Review/Rechecking.md) covers the actual three
generated sources, including the introduction, delayed proofs, unnumbered
arguments and applications across articles. The [direct graph](../Review/Articles/Direct.tsv)
and [new decisions](../Review/Articles/ReviewLog.jsonl) are separate from
the four rounds on the historical volume. Changes to a premise invalidate
dependent judgments even when the printed reference list stays the same.
The [printing and abstract checks](../Review/Rechecking.md#what-a-change-reopens)
keep contact details and summary text separate from those judgments.
Each abstract depends on the results it describes. The mathematical
arguments never use the abstract as a premise.

## Notation for the movable cone

The main article uses $\overline{\operatorname{Mov}}(X)$ for the closed
movable cone throughout, following the opening of the combined volume
and Section 1. Section 26 and the specialization article previously used
an unbarred operator for this same closed cone. In the specialization
article the notation for the effective part remains
$\operatorname{Mov}^{e} = \overline{\operatorname{Mov}}\cap\operatorname{Eff}$.
The five interiors in its proofs are compared with the original formulas
after inserting the bar over the operator. Neither intersection in
Theorem A takes the closure of the effective cone.

The source checks cover the two local macro definitions in the main
article and distinguish the two notations in the specialization article.
The reader checks the rendered operator after expanding local macros.
Its overview uses the display from Theorem A.

## Editorial comparison of `ff10da4` and `85af9df`

The comparison of those two commits precedes the notation change and includes
Theorem A and its final proof. The 184 statements and 179 proof blocks
match after the spelling changes and the single citation change in
Lemma 2.4. All formulae in those blocks agree literally. Theorem A and
its proof agree verbatim. All 781 previous labels retain their numbers
and destinations. The only added labels are the eight parts. The 97
remaining entries in the main bibliography retain their authors, titles,
original links and order. Seven now print the arXiv identifier from the
link, and five give more precise source information. The two short papers
also print preprint identifiers and preserve the original links.
The reader preserves the 911 original projected dependencies and adds a direct
use of 10.2 in 18.4. There are 268 citation pairs and 31 reading links.

The reference to Alexander, Kapovitch and Petrunin in Section 19 uses
the [294-page text](https://www.math.utoronto.ca/vtk/Alexandrov.pdf).
The numbering in [arXiv v6](https://arxiv.org/abs/1903.08539v6) differs.

| Result | Linked manuscript | arXiv v6 |
| --- | --- | --- |
| Globalization | 8.30 | 8.31 |
| One-dimensional spaces | 15.18 | 15.18 |
| Line splitting | 16.21 | 16.22 |

For the other expanded entries, the [Scuola Normale record](https://ricerca.sns.it/handle/11384/81586)
and [Milne’s publication list](https://www.jmilne.org/math/articles/abstracts.html)
give publication details. [Hatcher’s text](https://pi.math.cornell.edu/~Hatcher/VBKT/VB.pdf)
specifies version 2.2. The numbering in the
[translation of Kawamata](https://chenjiangfudan.github.io/home/pdf/kawamata_book_2024.4.pdf#page=155)
is retained. The bibliography gives additional links to
[Kapovitch and Wilking](https://arxiv.org/abs/1105.5955),
[SGA 2, XI, Corollaire 3.14](https://arxiv.org/pdf/math/0511279#page=113)
and [Stacks, Tag 0C5R](https://stacks.math.columbia.edu/tag/0C5R).

The following checks concern the changed attribution in Lemma 2.4.
The table covers its downstream entries in [the article graph](../Review/Articles/Direct.tsv).
The cited method is now located at Lemmas 4.4–4.6 of the public preprint.
The proof still constructs the component, proves the order by
differentiation and proves both numerical inequalities.

| Passage or result | Use checked against the revised text |
| --- | --- |
| `JetSlice` | The restriction uses the given generic order on a smooth slice with a component of positive codimension. It imposes no new Seshadri hypothesis on the slice. |
| 2.8 | The bundle has dimension seven. The term 140q(P³)² exceeds 56⁷, giving strict volume slack at t = 8. The degree bound on slices and adjunction on the resolution are both retained. |
| 2.6 | The second use is on the original threefold with t = λ/3 and P³ > λ³. The jet determinant and the conclusion of semiampleness are unchanged. |
| 2.10 | The nef part after clearing denominators uses 2.6. The conclusion still gives effectivity of a multiple. |
| 25.7 | This supplies hypothesis A of 1.1. The prime estimate and integral functional remain separate hypotheses. |
| 25.8 | The argument for finite fundamental group still uses 25.7 on the cover and pushes down an effective multiple from 2.10. |
| `Pairs-R` | Theorem A applies the smooth movable assertion of 25.7 to the conditional reduction 26.1. |
| `Pairs-S` | The smooth hypothesis of Theorem 3 in the specialization paper remains explicit. |
| `TargetApplication` | The application of Corollary 2 in the targets paper needs the smooth movable assertion in the remaining case. |
| `New-RealTarget` | The real-boundary paragraph assumes the cone assertions and uses the good-model argument on the small modification. |
| `Targets-Q` | The smooth conclusion is used only for the conditional consequence of Corollary 2. Theorem 1 retains its unconditional scope. |
