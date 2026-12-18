# Offline reader for the main article

Open [Proof.html](../Proof.html) locally with the [main PDF](../Morrison-Kawamata-Threefolds.pdf)
in the same directory. The HTML contains its own text, fonts, mathematics,
search and map. Only following an external link needs internet access.

## Navigation

The map opens at Theorem A. Select a point for its statement, proof, PDF
page and connections. The two inputs of A are 25.7 and 26.1. Select a group
name to zoom in, drag to pan or zoom with a wheel or pinch. The focus button
isolates the neighborhood of a selected result. Use the arrow keys to
navigate the points and Enter to open one.

The current [draft build](../BUILD.md) writes the undated reader and its
matching PDF to `Papers/build/main/`. The root pair uses the same
[reviewed mathematical text](../Review/Rechecking.md#section-84-release).
The contents list the introduction, Parts I–VIII, *AI disclosure and
author note* and the references at the same level. Section 1 precedes
Part I. Sections 2–26 appear under their respective parts. The title
links to the note and the GitHub repository. The note cites Jihao Liu’s
Theorem 1.3 and links to reference [98], the original Git commit,
LiuXiv and the first version on Hexagon.
The author’s two email links appear with the byline and after the
references. Each part links to its first section. For example, searching for “Part IV” opens the group
*Limits of real dimension five and four* at Section 14, page 100, via
`#read/part.4`. The map groups results by topic independently of these
divisions.

Press `/` or `Ctrl/Cmd + K` to search by number, part, title or phrase. The index
also filters by type and section group. Local fragments work with browser
history. For example `#map/A` selects Theorem A, `#read/theorem.A` opens the
statement and `#read/theorem.25.7` opens its smooth input.

## What the lines mean

* **Dependencies** shows the [recorded graph](../Review/Articles/Direct.tsv)
  projected onto the 166 numbered results of the main article. If a
  premise is an intervening passage, the projection follows it to the
  first numbered inputs along each path. The overview hides links already
  represented by a longer path. Selecting a point reveals all its inputs
  and uses among the 912 projected links. The display preserves the full
  set of numbered prerequisites for every result.
* **Citations** shows 268 references between results in their statements
  and attributed proofs. Each ordered pair occurs once. The eye icon
  locates the reference. The 31 dashed curves are editorial reading links
  to passages with a short explanation. They are separate from both the
  citations and the recorded proof dependencies.

The coordinates indicate subject groups. A citation can introduce a
hypothesis or occur in a shared proof. For example, Proposition 26.11
takes a specialization hypothesis. The proof of Theorem 26.1 supplies it
using Theorem 26.2. The [review procedure](../Review/Rechecking.md)
covers unnumbered arguments and the conditions on these applications.
Neither view certifies mathematical validity.

## Maintenance

Follow [BUILD.md](../BUILD.md). The reader consumes the generated
`Papers/build/main/main.tex`, the LaTeX labels and the PDF destinations.
The builder checks statement and proof pages, cross-references, math
rendering, and the SHA-256 of the accompanying PDF.

* [paper.py](paper.py) adapts the article to the shared [TeX parser](edition.py).
  The historical review uses the volume entry point in that parser.
* [results.tsv](results.tsv) and [reading.tsv](reading.tsv) retain the
  original labels and numbers. The adapter maps R to Section 26, adds
  Theorem A and its proof, and excludes the two separate papers.
  [dependencies.py](../Papers/dependencies.py) checks the projection.
* [map.js](map.js), [app.js](app.js), [style.css](style.css) and
  [index.html](index.html) provide the interface. [build.py](build.py)
  embeds KaTeX, Inter and Source Serif 4 together with their licenses.
* [test-reader.cjs](test-reader.cjs) exercises navigation, search,
  graph controls, desktop page jumps and mobile section links in an
  offline browser. A local draft and the root files can be checked
  independently.
