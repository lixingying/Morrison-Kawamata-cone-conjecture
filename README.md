# The cone conjecture in dimension three

This is a proposed argument for the absolute effective nef and effective movable conjectures for complex projective Q-factorial klt Calabi–Yau threefold pairs. Treat the new claims as research material for review. No external validation is implied.

## Suggested reading order

Begin with [the ten-page conditional implication](Review/Smooth-Threefolds-Conditional-Core.pdf). Then check the proposed proofs of its inputs in [the 230-page smooth case](Smooth-Case/Smooth-Threefolds.pdf). Its [reading guide](Smooth-Case/README.md) gives the correspondence with the 279-page reference. Only after the smooth result use [the separate reduction to pairs](Review/Reduction-to-the-Smooth-Case.pdf). The [verification notes](Review/Verification-Notes.pdf) refer to the 33-chapter reference text and describe the status of the internal review.

## The 279-page reference text

Start with Chapter 1 for the statement, quantities, dependency map and review priorities. Chapter 5 is the convex argument, Chapter 32 applies it, and Chapter 33 states the consequences and limitations. The later proof of the smooth case is independent of the smoothing construction used to pass to singular pairs. The segment on Question 1.5 of Li and Li only concerns the numerically trivial canonical class in dimension three.

The companion source archive contains a standalone LaTeX project. The master file is `main.tex`. In the extracted directory run `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex` with a full TeX Live installation that includes Source Sans and Latin Modern. All bibliographic entries and chapter files are included. External papers and supplied drafts are cited, without embedding their PDFs.

The manuscript uses local notation within chapters. The first minimum in degree two is computed with ordinary Riemannian volume unless a chapter explicitly normalizes the measure. In particular do not substitute a probability normalization in the final application. The proof uses both genuinely effective integral divisors and, after a nonvanishing argument, integral classes in the closed pseudo-effective cone.

This consolidated manuscript supersedes the individual exploratory drafts in the project for the threefold argument. The original source papers and working notes are unchanged.

## Proof review

The first revision has 279 PDF pages. The review folder, distributed alongside this source project, contains a separate seven-page review and a standalone eleven-page algebraic reduction. The reduction includes a proof of finiteness of bounded polarizations on the lifted special models, with a direct argument for polarized separatedness. It provides an alternative to the constructibility input of Chapter 2 in the threefold application. Its Theorem 1 is conditional on the movable assertion in the smooth simply connected case.

In the reference manuscript the shortest route through the logical dependencies is Section 2.2, Chapters 3 through 5, and Chapter 32. Check the metric assertions invoked there against Chapters 6 through 31. Only then use the passage to pairs and the consequences of Chapter 33. The companion Python script tests explicit algebraic identities and small combinatorial examples. The tests do not verify the geometric or analytic arguments.
