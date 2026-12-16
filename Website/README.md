# The local reading edition

Open [Proof.html](../Proof.html) next to the [complete PDF](../Morrison-Kawamata-Threefolds.pdf).
The page is a single static file. It makes no requests to a server for data,
fonts or scripts. External bibliography links open only when followed.

## Using the map

Select a point to view its exact statement and to open its proof, its
surrounding text or its PDF page. Select a chapter group to enlarge that
region and list its results. The map supports dragging, wheel and pinch
zoom, keyboard navigation between results and a fit control. A focus
button isolates the selected result and its immediate neighbors.

Press `/` or `Ctrl/Cmd + K` for search. Try `25.7`, `specialization` or
`Question 1.5`. The index can also be filtered by title, type and chapter
group. Chapter links use fragments, so browser history works locally.
For example, `#map/25.7` shows the result on the map and
`#read/theorem.25.7` opens the manuscript at the same statement.

## Reading the connections

* **Solid curves** record internal references within a numbered statement
  or a proof block attributed to it. A reference to an equation within a
  single identified block also counts. Multiple references from one result
  to another have one entry. The Cites and Cited by lists distinguish their
  directions. The eye icon locates a supporting reference in context.
* **Dashed curves** use [reading.tsv](reading.tsv). These are editorial
  connections across passages or alternative arguments. The Reading tab
  records the reason for each link and points to the relevant passage.
* The colors reflect subject groups. Node sizes help locate key results and
  results with more connections. Position has no logical significance.

This is a citation map for the revised edition. A reference may invoke
only a hypothesis, identify the result being proved or occur in a proof
shared by two results. For example, Proposition R.11 states a specialization
hypothesis using the setting of Theorem R.2. Either Theorem R.2 or
Theorem S.2 supplies that implication. A cycle in these references alone
says little about logical dependence. Unnumbered transitions, dependencies
on external theorems and the validity of hypotheses still require review.
The frozen 190-page audit and its labels belong to a different revision.

The [audit procedure](../Review/Rechecking.md) describes the separate
proof graph, its journal and the review of unnumbered arguments. The
reader links include a role for the audit. Rebuild the local draft
under `Complete/build/` while checking corrections. The PDF and reader
at the root change together at a manuscript milestone.

## Maintaining the edition

Follow [BUILD.md](../BUILD.md). The PDF and the reader share the generated
TeX in `Complete/build/`. First update the manuscripts, then rebuild the PDF.
The reader uses the LaTeX labels, contents, bibliography and actual PDF
pages. The builder checks proof headings against the PDF in order, including
proofs delayed to later sections. It also checks citation locations, math
rendering, internal anchors and a digest of the companion PDF.

* [edition.py](edition.py) handles this manuscript's TeX conventions. Extend
  the parser when adding a new environment. The `READING` entries locate
  arguments that span sections or precede the formal result.
* [results.tsv](results.tsv) supplies editorial titles. Preserve the LaTeX
  label when renumbering and review the numerical links in the other tables.
  [map.js](map.js) defines chapter groups and the layout of the overview.
* [lean.tsv](lean.tsv) associates auxiliary files in `Review/` with
  related passages. The relation conveys subject matter only. It does not
  assert that a Lean declaration proves the corresponding geometric
  statement. Future verification badges should refer to the precise
  formal statements, their hypotheses and an independently replayable build.
* [app.js](app.js), [style.css](style.css) and [index.html](index.html)
  provide the interface. The template is compiled by [build.py](build.py).
  Commit the resulting root HTML and PDF together with changed sources.
  Keep all generated intermediates and the portable ZIP outside Git.

The HTML includes the software licenses for KaTeX, Inter and Source Serif 4
in the information dialog.
