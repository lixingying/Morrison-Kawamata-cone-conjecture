# Reviewing the three articles

The unit of review is an argument in a printed article. All three
articles share a [dependency graph](Articles/Direct.tsv) and a new
[decision journal](Articles/ReviewLog.jsonl). The journal starts with
source registrations only. No judgment was carried over from the former
volume or a preliminary comparison.

The [December 17 article review](Articles/Reviewer-E.md) explains both
text changes and the disposition of Reviewer E's comments. The
[impact table](Articles/Reviewer-E-Impact.tsv) links every affected
argument to its decisions in the journal.

The controls check attribution, versions, chronology and the presence of
reasons. A reviewer must still identify implicit dependencies, test each
hypothesis and justify each transition. AI assessments are identified in
the journal. A complete register cannot certify the conjecture.

## What a change reopens

| Change | Required check | Effect on mathematical reviews |
| --- | --- | --- |
| Author, address, email, date, disclosure or a recognized layout setting | Rebuild the three printings and the reader. The build checks the displayed text, PDF destinations and links. | None |
| Abstract only | Compare the revised abstract with the indicated results in that paper. | None |
| Definition, hypothesis, proof, unnumbered argument, substantive citation or dependency | Register the change, reassess its entire downstream scope and complete a new full reading. Recheck any summaries relying on changed judgments. | The affected judgments expire before registration. |

[The front matter parser](frontmatter.py) recognizes specific complete
template commands with restricted text fields. Unrecognized preamble
commands stay in the mathematical context. The abstract must be a single
environment in the expected position. Unclassified commands, definitions
or citations there stop the check. The introduction following it remains
assigned to `Claim`, `MapSetup` or `TargetSetup`. For the short papers'
citation of the main paper in the same build, only the known author credit
and calendar date are presentation details. The title, link and locators
remain protected. External bibliography entries retain their complete text.

In the main paper, the [author note](../Papers/author-note.tex) cites
Liu’s Theorem 1.3 for attribution. The checker counts this occurrence
separately from the citations in the argument and verifies the full
bibliography entry. A citation in a proof still belongs to its proof
block, even if it cites the same work. The [heading definitions](../Papers/main-headings.tex)
are recognized by their exact content together with the Part style in
the template. A change inside that block enters the mathematical check
until the typesetting commands have been inspected.

`--check` concerns the mathematical register. `--abstracts` shows the
presentation digest, abstract status, text digest and supporting results
for each printing. `--check-abstracts` requires all three comparisons.
`--check-final` requires verified printings, current mathematical decisions
and all three comparisons. The full-round rule has one
[documented exception](#section-84-release). A rebuild or `--sync` never signs off an
abstract. The [comparison rules](abstracts.py) bind it to the exact
abstract text and the versions and latest decisions of its supporting
results, including their prerequisites. These are one-way links outside
the 417-node mathematical graph.

To update a summary, rebuild and inspect the affected article. For
example, for S, run

```sh
python3 Review/recheck.py --abstracts
python3 Review/recheck.py --abstract-template S > Papers/build/compare-S.json
```

Compare each claim with the result, checking quantifiers and hypotheses.
Record the reviewer, ISO date, outcome (`aligned` or `revise`) and a
reason for each named result. If the scope changes, update the list of
results in [abstracts.py](abstracts.py) before preparing the template.
Keep the completed comparison in the corresponding tracked file for
[main](Articles/Abstract-main.json), [S](Articles/Abstract-S.json) or
[Q](Articles/Abstract-Q.json). Git retains the previous comparison.
Run `python3 Review/recheck.py --check-abstracts`. The comparison concerns
the scope of the summary and grants no mathematical verdict.

## Section 8.4 release

In the 195-page printing, Section 8.4 defines the pseudo-effective cone
of a marked model as the closure of its effective cone. This replaces the
observation that the cone is closed. The definition agrees with Section 1.1.
The author approved release after reassessment of all 11 arguments in
batch 2588 and a new comparison of the main abstract. No fourth full
round was performed.

The exception applies only to the requirement for a further full round.
The [checker](recheck.py) matches the digest of the entire 2,606-entry
journal after replay and still requires every mathematical decision and
abstract comparison to be current. A change to a mathematical fingerprint,
an incomplete batch or any further journal entry prevents reuse of the
exception. Run `python3 Review/recheck.py --check-batch 2588` to check
the affected arguments.

## Undated drafts

The third round at `e6ea45c` covered 417 arguments. Adding the byline,
contact details and disclosure triggered batch 1754 under the former
fingerprints. All 417 were reassessed by `44e433c`. Removing the dates,
revising the abstracts and disclosure and reordering the emails then
caused the old rule to flag all 417 again.

The independent AI reviews described by the author are distinct from
the [three rounds recorded by Codex](Articles/Reviewer-E.md). The count
of 77 covers the [arguments affected by the changes in Sections 18 and
24](Articles/Reviewer-E-Impact.tsv) across all three papers.

Rebuilding `e6ea45c` and `44e433c` on `paper_1217` and comparing them
with `3788fad` gave byte-identical TeX from the end of each abstract to
the bibliography. All three versions agree on 596 mathematical blocks,
1,526 dependencies, 789 labels, 1,148 references and 323 external citation
occurrences, allowing for line shifts. The three abstracts have separate
comparisons. That migration left the root PDF and reader unchanged.

The [migration](migration.py) recognizes only the exact 2,593-line
journal prefix through `44e433c`. It requires a completed final round
before batch 1754 and identical obligations, then replays every recorded
decision. The [frozen table](Articles/MathFingerprints.tsv) gives the
mathematical content IDs reproduced by both reviewed editions. At this
one boundary it changes the basis for comparing content. All verdicts,
local revision chains, versions and batch numbers survive. The journal
was left byte-for-byte intact. This operation grants no new pass and
does not count as a fourth round. Later registered changes and reverts
always advance the local revision.

To reproduce the mapping with the two historical three-paper builds,
pass their `Papers/build` directories in chronological order. The verifier
checks all original fingerprints against the journal before comparing
the new fingerprints. Ordinary builds need neither historical checkout.

```sh
python3 Review/migration.py /path/to/e6ea45c/Papers/build /path/to/44e433c/Papers/build
```

## Rebuild and examine a claim

Run these commands at the repository root after installing the
[build dependencies](../BUILD.md).

```sh
python3 Papers/build.py
python3 Review/articles.py
python3 Review/articles.py --order > Papers/build/Order.tsv
python3 Review/articles.py --edges > Papers/build/Edges.tsv
python3 Review/articles.py --references > Papers/build/References.tsv
python3 Review/articles.py --citations > Papers/build/Citations.tsv
python3 Review/articles.py --source GT
python3 Review/articles.py --needs Pairs-R
python3 Review/articles.py --impact PlaneIndependence
python3 Review/recheck.py --export
python3 Review/recheck.py --show 18.4
python3 Review/recheck.py --ready
python3 -m unittest discover -s Review -p 'test_*.py'
```

The draft build exports `Review-Status.tsv`, `Review-Queue.tsv`,
`Review-Batches.tsv`, `Review-Editions.tsv` and `Review-Record.md` under `Papers/build`.
These are local views. Read the journal for the earlier verdicts and their
exact versions. The two older graph commands now invoke `articles.py`.

## Ownership of the text

* [Blocks](Articles/Blocks.tsv) assigns every statement, proof and passage
  in the three generated LaTeX files. The initial map has 184 statements,
  179 proof environments and 208 passages. Seven results have distributed
  proofs. Two proofs of a result are both checked. The conditional
  paragraph in the shared proof in Q belongs only to Q.2. Four arguments
  within longer blocks, 18 formulations and three application passages
  have additional owners. A formulation supplies hypotheses only. For
  instance Lemma 7.4 uses the setting of 7.1 without assuming its conclusion.
  The nef reduction in §2, change of volume in §8, rank estimate in §13
  and coordinate comparison in §24 have separate inputs for their
  respective statements. Changing a hypothesis
  reopens those steps, while changing just the subsequent proof leaves
  their assumptions intact.
* Main keys R.n denote 26.n. Pairs-R is the printed Theorem A and its
  proof. S.3 and Q.2 retain their hypotheses. Pairs-S and Targets-Q
  check their applications with the smooth case supplied. No part of the
  main proof depends on a companion paper.
* [References](Articles/References.tsv) identifies the owner, target,
  function and multiplicity of each printed internal reference. The
  [cross-article table](Articles/Cross.tsv) handles numbered references to
  the main paper. A guide, hypothesis or explicit exclusion is distinguished
  from an application. Exterior sources are indexed by occurrence, including
  repeated occurrences and shared proofs. The preliminary
  [source locators](Articles/Source-Locators.tsv) are reading aids only.
  Record a fresh assessment of each use in the journal, including the
  hypotheses and the actual conclusion used.
* The initial [direct list](Articles/Direct.tsv) gives the prerequisites
  of each consumer, including direct uses already reachable by longer
  paths. The [retirements](Articles/Retired.tsv) remove three editorial
  notes. The [supplement](Articles/Supplement.tsv) records six additional
  nodes and 31 links from the separate reading of `10fec9e`.
  [Changes](Articles/Changes.tsv) gives the reasons for subsequent edits.
  Check proposals against the source in both directions. Every substantive
  use needs a premise even if it has no printed reference.
* [Snapshot](../Papers/snapshot.py) requires that the printed TeX agree
  byte for byte with freshly expanded sources and validates the PDF,
  label files and main contents against the same build. Page shifts alone
  need no new judgments. [Article fingerprints](articles.py) include the
  mathematical preamble and shared macros, each assigned text, statement,
  proof and obligation, the roles and destinations of references and
  each cited bibliography entry. They distinguish the same macro name in
  different articles. Edits to shared definitions may invalidate a whole
  article and its consumers.

## Recording and correcting an argument

1. Inspect the text and all its direct premises in proof order. Check
   repeated uses, quantifiers, conventions and the original sources.
   Obtain a template with
   `python3 Review/recheck.py --template KEY > Papers/build/note.json`.
   Fill in reviewer, ISO date, verdict (`pass`, `gap` or `reopen`),
   statement, argument, and one reason for each input and source.
   Append with `python3 Review/recheck.py --record Papers/build/note.json`.
   The optional `--record-many FILE` takes individually completed,
   versioned JSON lines in prerequisite order. The entire submission is
   replayed before any line is written. Missing premises, expired versions
   and passes with open dependencies are rejected.
2. Record a gap or reopen a judgment promptly. Any new verdict, even a
   reassessment with no textual change, expires downstream decisions.
   Correct the mathematical source and rebuild. For new passages or uses
   update the maps. For a changed edge explain the edit in
   `Articles/Changes.tsv`, compare `python3 Review/articles.py --propose`
   with `Review/Articles/Direct.tsv` and update that file after review.
   A malformed or incompletely mapped edition stops the check.
3. Run `python3 Review/recheck.py --changes` before registration.
   Run `python3 Review/recheck.py --sync` and commit the changed text,
   maps and registration together. This step grants no passes. Registering
   a revert also creates a fresh local revision. The journal records
   the old and new impact together for every edit. Removed conclusions
   receive no credit.
4. Inspect `python3 Review/recheck.py --batch N`. Recheck every surviving
   member of the batch, including all affected downstream applications.
   Require `python3 Review/recheck.py --check-batch N` and then
   `python3 Review/recheck.py --check`. A scoped `--check 25.7` covers
   only that result and its prerequisites.
5. For subsequent revisions, once all current nodes have passed, use
   `python3 Review/recheck.py --advance` to reopen every node for a new
   reading. A fresh round on unchanged mathematical text is required for
   `python3 Review/recheck.py --check-final`, milestone builds and
   distribution archives. A further mathematical edit requires its own downstream
   checks followed by another complete round. Keep draft outputs local.

After a full review, run `python3 Review/check_article_release.py` to
test the release check in an isolated copy. Reversing the email order
must preserve all reviews. Changing `P^3=1` to `P^3=2` only in the main
abstract must block publication while leaving the mathematics current.
The test then strengthens a hypothesis of Lemma 20.9 while preserving all citation, reference and
dependency tables. It independently computes the downstream set,
checks that every affected verdict expires and verifies that the attempted
milestone leaves both root files and the journal untouched.

The [identity scripts](Articles/identities) check selected algebraic and
scalar computations with the Python standard library. They do not establish
the geometric hypotheses, convergence arguments or external theorems.

## Earlier records

The [original journal](ReviewLog.jsonl), [direct graph](Direct.tsv),
[passages](Passages.tsv), [reference roles](ReferenceRoles.tsv) and
[implicit uses](Uses.tsv) belong to the former combined manuscript. Its
first reviewed printing was the 215-page `7f117c0` on `audit_1216`.
The [December 16 record](Revision.md#combined-volume-review-on-16-december-2026)
covers the 224-page revision. For the [December 17 revision](Reviewer-D.md)
the [impact table](Reviewer-D-Impact.tsv) lists the edit batch 2833 and
the fourth round 2937. Its fields identify one-based lines in the
original journal. Batch numbers exclude graph snapshots. The last
combined printing and its historical tools remain at `threefolds-226`.
No build of that volume is needed for these articles.
