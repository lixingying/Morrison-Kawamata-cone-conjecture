# Mathematical review of the combined threefold manuscript

The first source snapshot on `audit_1216` is the exact typeset manuscript of
`7f117c0a5c33e1a7d66ed2d0ce2877bf9388452d`. That initial build has 215 pages.
Its SHA-256 is `de5a1c11dca6c6567fa0e5d250da1d6fd850eacbdf8e58a26fc52005c8e95ddf`.
No verdict is inherited from the 190-page audit or another branch.
A pass is a reviewer's recorded mathematical judgment. The checks here do
not establish the conjecture. AI review is identified as such in the journal.

The [16 December checkpoint](Revision.md#combined-volume-review-on-16-december-2026)
records the 224-page revision and the scope of the three completed rounds.

For the [17 December revision](Reviewer-D.md), run
`python3 Review/recheck.py --batch 2833` for the scope of the repair
and `python3 Review/recheck.py --check-batch 2937` for the full fourth
round. The [impact table](Reviewer-D-Impact.tsv) preserves both sets of
decisions. Its `journal_line` and `round_4_line` are one-based line
numbers in [ReviewLog.jsonl](ReviewLog.jsonl). Batch numbers exclude
graph snapshots and therefore differ from journal line numbers.

## What is checked

The reader shows printed citations. The [audit](check_passages.py) follows
uses of results in the generated volume, including unnumbered arguments.
Edges run from a conclusion to a premise. The baseline covers 183 numbered
results, 204 passages, 10 statement-only inputs and three applications.
Always run the tools for the counts on the current text.

* [Passages.tsv](Passages.tsv) partitions prose between statements and proofs
  by literal markers. A record is attached to the next result, its proof
  (prefix `p`), or the end of a chapter. The start of a second passage must
  be unique in that gap. Seven distributed proofs have explicit conclusion
  nodes. A guide does not supply an inference. An observation is checked
  even if unused.
* [ReferenceRoles.tsv](ReferenceRoles.tsv) assigns section uses and special
  cases, with counts. A `Text-` node contains the formulation only. For
  example the metric hypotheses in (7.1) enter Lemma 7.4 regardless of
  whether Theorem 7.1 holds. The trace identity in 11.1 is proved before
  the entropy calculation, which in turn supplies the upper mass estimate.
  The common proof in Q is split at the conditional use of the simply
  connected cover. The application nodes combine the smooth assertion
  with R, S or Q. A successful specialization check cannot validate the
  shared smooth premise.
* [Uses.tsv](Uses.tsv) supplements specific unprinted uses. Its locations
  use the printed section numbers from the combined contents. The location
  check follows the consumer's statement, delayed proof and prose. For a
  distributed proof, a use can be located at the direct input supplying that
  part of the proof in the same chapter. For example 5.7 in §5.6 supplies
  the weighted estimate claimed in 5.1. Matching the location only checks
  where to read the argument. The
  [reader links](../Website/reading.tsv) distinguish a use, a route via
  prose, an application and a guide. The projection to numbered results
  must preserve reachability. [Direct.tsv](Direct.tsv) separately fixes
  **every direct edge**. Compare a proposed replacement with this file
  before accepting a graph change, even if the closure is unchanged.
* Printed external citations are indexed by occurrence and owner. Verify
  the actual source, edition, locus and hypotheses, distinguishing a
  motivation or historical comparison from an indispensable premise.
  Each entry and its locators are hashed for every citing passage. Empty
  separator lines between bibliography items do not count as shared text.
  A change to nonblank material outside the items still affects every node.
  Record implicit results and nontrivial transitions too. If a necessary
  reference or applicability check cannot be substantiated, keep it open.
  Include relevant computations, restrictions and limit orders in the note.

## Reproduce the current review

Run from the repository root after the [draft build](../BUILD.md).

```sh
python3 Review/check_passages.py
python3 Review/check_passages.py --order > Complete/build/Passage-Order.tsv
python3 Review/check_passages.py --references > Complete/build/Internal-References.tsv
python3 Review/check_passages.py --citations > Complete/build/External-Citations.tsv
python3 Review/check_routes.py --order > Complete/build/Proof-Order.tsv
python3 Review/check_routes.py --edges > Complete/build/Proof-Edges.tsv
python3 Review/check_passages.py --needs Pairs-R
python3 Review/check_passages.py --impact 7.19
python3 Review/check_passages.py --source GT
python3 -m unittest discover -s Review -p 'test_*.py'
python3 Review/recheck.py --export
python3 Review/recheck.py --ready
python3 Review/recheck.py --check 25.7
python3 Review/recheck.py --check-final
```

The final two commands fail while their requirements are unmet. Local
`Review-Status.tsv`, `Review-Queue.tsv`, `Review-Batches.tsv` and
`Review-Record.md` are generated under `Complete/build`. Git tracks
[the full journal](ReviewLog.jsonl), including expired decisions and
the requirements in force for each change. Each edit batch covers the
union of the old and new downstream closures. Retired results are displayed
separately and receive no pass. A deletion requires an explicit review of
the change in scope.

## Correcting the manuscript

1. Inspect `python3 Review/recheck.py --show KEY`. Independently read
   the surrounding text, all uses and original sources. A short note
   must explain why every direct premise applies. Use a separate reason
   for every cited source occurrence. Check all occurrences of a repeated
   internal premise. Record a gap or reopen a judgment as soon as it
   stops justifying an inference.
2. Obtain a blank record with
   `python3 Review/recheck.py --template KEY > Complete/build/note.json`.
   Fill in the statement, argument, reviewer, ISO date, verdict
   (`pass`, `gap` or `reopen`), inputs and sources. Then run
   `python3 Review/recheck.py --record Complete/build/note.json`.
   Each record binds to the previous decision and the current versions
   of all premises. Passing a blocked node is rejected.
3. Correct the original source. Rebuild. A changed partition or dependence
   may stop the audit after TeX compilation. Update the mapping and compare
   `python3 Review/check_passages.py --propose` with `Review/Direct.tsv`.
   Review the diff, update the pin if justified, rebuild and inspect
   `python3 Review/recheck.py --changes`. Record the new versions with
   `python3 Review/recheck.py --sync`. This grants no passes. Commit
   the source, graph and registration together. A registered textual
   revert still creates a new revision.
4. Recheck every affected node, prerequisites first. Changing even one
   judgment expires all dependent passes. Run
   `python3 Review/recheck.py --batch N` and
   `python3 Review/recheck.py --check-batch N` for each affected scope.
   Repeat until `python3 Review/recheck.py --check` succeeds globally.
5. Start a fresh review of the entire repaired text with
   `python3 Review/recheck.py --advance`. This requires a complete
   current review and reopens every node. Review each argument again in
   topological order. Any further correction requires a new full round
   after its downstream rechecks. Require `--check-final` before considering
   proof changes from `short_1215`. Evaluate each change on its merits,
   recheck its full impact and retain the last verified baseline.

The controls enforce coverage of the recorded graph, chronology and
nonempty evidence. They cannot recognize a mistaken mathematical argument,
a false citation, a missing implicit dependency or a superficial note.
Do not infer correctness from successful builds, test counts or a DAG.
