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

## Undated drafts

At `44e433c`, batch 1754 had current decisions for all 417 arguments.
The edit at `38602c7` removed the date from each title and the two references
to the main paper, and shortened the disclosure by one sentence. The generated
LaTeX between `\begin{document}` and the bibliography was byte-identical in
each comparison. All 596 argument blocks, 1,526 direct dependencies,
1,148 references and 323 external citation occurrences matched after
accounting for line shifts. The printed labels and citation numbers agreed.

The next edit revised the three abstracts, expanded the disclosure and
put the Gmail address first. Compared with `38602c7`, only the abstract
portions of `Claim`, `MapSetup` and `TargetSetup` changed among the 596
blocks. In each generated article the source after `\end{abstract}` was
byte-identical. All references, citation numbers and dependencies matched.

The independent AI reviews described by the author are distinct from
the [three rounds recorded by Codex](Articles/Reviewer-E.md). The count
of 77 covers the [arguments affected by the changes in Sections 18 and
24](Articles/Reviewer-E-Impact.tsv) across all three papers.

The root PDF and reader now record the undated editorial checkpoint.
Rebuilding `44e433c` on `paper_1217` and comparing all three articles confirmed
that the generated LaTeX from the end of each abstract to the start of
its bibliography is byte-identical. Only the three abstract passages
listed above changed among the 596 blocks. All 1,526 dependencies, 789
labels, 1,148 references and 323 external citation occurrences agree
after accounting for line shifts.

The shared preamble enters every version hash. The undated printings
therefore show 417 stale decisions. This comparison neither transfers
verdicts nor starts a new review round. The release check still requires
a fresh review. The previous reviewed root files remain at `e6ea45c` on
`paper_1217`.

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
`Review-Batches.tsv` and `Review-Record.md` under `Papers/build`.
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
  article preamble and shared macros, each assigned text, statement,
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
5. Once all current nodes have passed, use
   `python3 Review/recheck.py --advance` to reopen every node for a new
   reading. A fresh round on unchanged text is required for
   `python3 Review/recheck.py --check-final`, milestone builds and
   distribution archives. A further edit requires its own downstream
   checks followed by another complete round. Keep draft outputs local.

After a full review, run `python3 Review/check_article_release.py` to
test the release check in an isolated copy. The test strengthens a
hypothesis of Lemma 20.9 while preserving all citation, reference and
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
