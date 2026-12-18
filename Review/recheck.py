"""Bind a mathematical review to the text and all its recorded premises.

This validates a record of work done by a reviewer. It cannot read mathematical
hypotheses, verify that the graph is complete or certify that a proof is sound.
"""
import argparse
from collections import Counter
import csv
import datetime
import hashlib
import fcntl
import json
from pathlib import Path
import re
import sys

import articles
import abstracts
import migration

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from Papers.manuscripts import BUILD, require

JOURNAL = articles.REGISTER / "ReviewLog.jsonl"
REPORT = BUILD / "Review-Status.tsv"
QUEUE = BUILD / "Review-Queue.tsv"
BATCHES = BUILD / "Review-Batches.tsv"
EDITIONS = BUILD / "Review-Editions.tsv"
NOTES = BUILD / "Review-Record.md"
HEX = re.compile("[0-9a-f]{64}")

# The author accepted the 11 reassessments in batch 2588 for the Section 8.4
# clarification. Match the entire journal, never a prefix or a batch number
# alone. Source checks, current decisions and abstract checks still apply.
PSEF_RELEASE = "3d4814de4c123d99d1ba9ba0ea582f6c2214253367a339a32147a781f9ae906e"


def encode(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def digest(*parts):
    return hashlib.sha256(encode(parts).encode("utf-8")).hexdigest()


def obligations(graph, cites):
    """An application note per premise, and a source check per citation occurrence."""
    result = {k: {"inputs": dict.fromkeys(sorted(deps), ""), "sources": {}}
              for k, deps in graph.items()}
    for _, _, _, owners, name, _, locator in cites:
        for key in owners.split():
            found = result[key]["sources"]
            found[f"{len(found)+1} {name} {locator}".rstrip()] = ""
    return result


def edition():
    return articles.edition()


def unique(pairs):
    d = dict(pairs)
    require(len(pairs) == len(d), "Duplicate JSON field")
    return d


def parse(line):
    value = json.loads(line, object_pairs_hook=unique)
    require(isinstance(value, dict), "Expected one JSON object")
    return value


def evidence(entry, expected=None):
    """Reject missing obligations. Quality of the answers still needs mathematical judgment."""
    fields = {"key", "version", "previous", "reviewer", "date", "verdict",
              "statement", "argument", "inputs", "sources"}
    require(set(entry) == fields, ("Check fields", fields ^ set(entry)))
    for k in fields - {"inputs", "sources"}:
        require(isinstance(entry[k], str) and entry[k].strip(), ("Fill in", k))
    require(HEX.fullmatch(entry["version"]) and
             (entry["previous"] == "-" or HEX.fullmatch(entry["previous"])), "Invalid version")
    datetime.date.fromisoformat(entry["date"])
    require(entry["verdict"] in ("pass", "gap", "reopen"), "Use pass, gap or reopen")
    for field in ("inputs", "sources"):
        values = entry[field]
        require(isinstance(values, dict), field)
        if expected is not None:
            require(values.keys() == expected[field].keys(), ("Missing or extra checks", field,
                     values.keys() ^ expected[field].keys()))
        if entry["verdict"] == "pass":
            for key, note in values.items():
                require(isinstance(note, str) and note.strip(), ("Missing reasoning", field, key))


class History:
    """Keep each local revision even on a textual revert. No global renumbering."""
    def __init__(self, events=()):
        self.local, self.revisions, self.last = {}, {}, {}
        self.round = 1
        self.changed_since_round = False
        for event in events:
            self.include(event)

    def next_round(self):
        keys = sorted(k for k, h in self.local.items() if h is not None)
        require(keys and all(self.last.get(k, {}).get("verdict") == "pass" for k in keys),
                 "Incomplete review before new round")
        return {"round": self.round + 1, "previous": digest([(k, self.previous(k)) for k in keys])}

    def include(self, event, *, mathematical=True):
        if "round" in event:
            require(event == self.next_round(), "Invalid review round")
            self.round = event["round"]
            self.changed_since_round = False
            for k, h in self.local.items():
                if h is not None:
                    self.revisions[k] = digest(self.revisions[k], event)
            return
        key = event["key"]
        if "content" in event:
            require(set(event) == {"key", "content"}, event)
            new = event["content"]
            require((new is None or HEX.fullmatch(new)) and new != self.local.get(key),
                     ("Invalid or repeated source change", key))
            self.revisions[key] = digest(self.revisions.get(key), key, new)
            self.local[key] = new
            self.changed_since_round |= mathematical
        else:
            evidence(event)
            require(self.local.get(key) and event["previous"] == self.previous(key),
                     ("Missing revision or broken review history", key))
            self.last[key] = event

    def previous(self, key):
        return digest(self.last[key]) if key in self.last else "-"

    def changes(self, raw):
        return [{"key": k, "content": raw.get(k)} for k in sorted(raw.keys() | self.local.keys())
                if raw.get(k) != self.local.get(k)]


class Review:
    def __init__(self, data, events):
        self.nodes, self.graph, self.order, self.upstream, self.expected, raw, self.blocks = data
        self.scoped_release = False
        self.history = history = events if isinstance(events, History) else History(events)
        self.changes = history.changes(raw)
        self.dirty = {c["key"] for c in self.changes}
        for change in self.changes:
            history.include(change)  # also invalidate before registration
        self.version, self.blockers, self.state = {}, {}, {}
        signatures = {}
        for key in self.order:
            deps = self.graph[key]
            self.version[key] = digest(history.revisions[key], {k: signatures[k] for k in deps})
            signatures[key] = digest(self.version[key], history.previous(key))
            self.blockers[key] = sorted(p for p in deps if self.state[p] != "passed")
            old = history.last.get(key)
            if not old:
                state = "pending"
            elif old["version"] != self.version[key]:
                state = "stale"
            elif old["verdict"] != "pass":
                state = old["verdict"]
            else:
                evidence(old, self.expected[key])
                require(not self.blockers[key], ("Attempt to pass with unresolved premises", key))
                state = "passed"
            self.state[key] = state

    def template(self, key):
        return dict(key=key, version=self.version[key], previous=self.history.previous(key),
                    reviewer="", date="", verdict="", statement="", argument="",
                    **self.expected[key])

    def accept(self, entry):
        key = entry["key"]
        require(not self.changes, "Register the new text with --sync first")
        evidence(entry, self.expected[key])
        require(entry["previous"] == self.history.previous(key) and
                 entry["version"] == self.version[key], ("Outdated review", key))
        if entry["verdict"] == "pass":
            require(not self.blockers[key], (key, "Unresolved premises", self.blockers[key]))

    def affected(self):
        return [k for k in self.order if k in self.dirty or self.upstream[k] & self.dirty]

    def unfinished(self, target=None):
        scope = self.upstream[target] | {target} if target else self.graph.keys()
        return [k for k in self.order if k in scope and self.state[k] != "passed"]

    def rows(self, keys):
        yield ("key", "kind", "state", "blocked_by", "unregistered_changes", "source",
               "last_reviewer", "last_date", "last_verdict", "last_version", "current_version", "inputs")
        for k in keys:
            node = self.nodes.get(k, {})
            old = self.history.last.get(k, {})
            changes = sorted((self.upstream[k] | {k}) & self.dirty)
            yield (k, node.get("kind", "application"), self.state[k], " ".join(self.blockers[k]),
                   " ".join(changes), node.get("loc", "-"),
                   *(old.get(s, "") for s in ("reviewer", "date", "verdict", "version")),
                   self.version[k], " ".join(self.graph[k]))

    def require_complete(self):
        require(not self.changes and not self.unfinished(), "Incomplete current mathematical review")

    def final_check(self):
        self.require_complete()
        require(self.history.round > 1 and (not self.history.changed_since_round or self.scoped_release),
                 "A full new round on the revised text is still required")

    def summary(self):
        counts = Counter(self.state.values())
        ready = sum(not self.blockers[k] for k in self.unfinished())
        print(f"Article review round {self.history.round} (review records only). " +
              f"{counts['passed']}/{len(self.order)} current passes, {ready} ready for review. " +
              ", ".join(f"{counts[k]} {k}" for k in ("pending", "stale", "gap", "reopen")) + ".")
        if self.changes:
            print(f"{len(self.changes)} unregistered changes affect {len(self.affected())} current nodes."
                  " Run python3 Review/recheck.py --sync to register text only.")
        if self.unfinished() or self.changes:
            print("Mathematical review incomplete. Draft only.")


def registration(first, changes, expected):
    """Record the direct inputs and source checks at this revision, including deletions."""
    patches = {c["key"]: expected.get(c["key"]) for c in changes}
    return {"batch": first, "requirements": patches, "hash": digest(first, changes, patches)}


def downstream(upstream, keys):
    return {k for k, deps in upstream.items() if k in keys or deps & keys}


def replay(data, events):
    """Replay every verdict against the obligations in force when it was issued.

    Batch numbers count content changes and decisions, excluding graph snapshots.
    This lets the original decisions keep their numbers when earlier snapshots
    are recovered from the source history.
    """
    records = [e for e in events if "batch" not in e]
    snapshots = {e["batch"]: e for e in events if "batch" in e}
    require(len(records) + len(snapshots) == len(events), "Duplicate batch")
    history, expected, batches, valid = History(), {}, {}, set()
    migrated = migration.versions(events)
    up, signatures = {}, {}

    def version(k):
        deps = expected[k]["inputs"]
        for p in deps:
            if p not in signatures:
                signatures[p] = digest(version(p), history.previous(p))
        return digest(history.revisions[k], {p: signatures[p] for p in deps})

    i = 0
    while i < len(records):
        event = records[i]
        first = i + 1
        if "round" in event:
            require(valid == expected.keys() and valid, "Incomplete historical review before new round")
            history.include(event)
            affected = set(expected)
            batches[first] = ("round", affected, affected)
            i += 1
        elif "content" in event:
            require(first in snapshots, ("Missing graph snapshot", first))
            snapshot = snapshots.pop(first)
            patch = snapshot["requirements"]
            require(isinstance(patch, dict) and patch, "Empty graph snapshot")
            group = records[i:i + len(patch)]
            keys = set(patch)
            require(len(group) == len(keys) and keys == {c["key"] for c in group}
                     and all("content" in c for c in group)
                     and snapshot == registration(first, group, patch),
                     ("Invalid graph snapshot", first))
            affected = downstream(up, keys)
            # This one historical reprinting triggered 417 real reassessments.
            # Replay every one. The fixed migration requires a completed final
            # round before it and exactly the same mathematical obligations.
            printing = migrated is not None and first == migration.BATCH
            if printing:
                require(history.round > 1 and not history.changed_since_round and
                        keys == valid == migrated.keys() and patch == expected,
                        "Unverified pre-migration round or altered obligations")
            for change in group:
                history.include(change, mathematical=not printing)
                k = change["key"]
                if change["content"] is None:
                    require(patch[k] is None, ("Retired node", k))
                    del expected[k]
                else:
                    checks = patch[k]
                    require(isinstance(checks, dict) and checks.keys() == {"inputs", "sources"}
                             and all(isinstance(v, dict) and all(x == "" for x in v.values())
                                     for v in checks.values()), ("Bad obligations", k))
                    expected[k] = checks
            graph = {k: checks["inputs"] for k, checks in expected.items()}
            require(all(p in graph for deps in graph.values() for p in deps),
                    'Missing historical premise')
            up = articles.closure(graph)
            affected |= downstream(up, keys)
            reason = "baseline" if first == 1 else "printing" if printing else "edit"
            batches[first] = (reason, keys, affected)
            i += len(group)
        else:
            k = event["key"]
            require(k in expected and version(k) == event["version"],
                     ("Outdated historical review", first, k))
            evidence(event, expected[k])
            affected = downstream(up, {k})
            if event["verdict"] == "pass":
                require(expected[k]["inputs"].keys() <= valid,
                         ("Unresolved historic premises", first, k))
                if k in valid:
                    batches[first] = ("reassessment", {k}, affected)
            else:
                batches[first] = (event["verdict"], {k}, affected)
            history.include(event)
            i += 1
        valid -= affected
        for k in affected:
            signatures.pop(k, None)
        if event.get("verdict") == "pass":
            valid.add(event["key"])
        if migrated is not None and i == migration.END:
            require(valid == migrated.keys() == history.local.keys(),
                    "Incomplete reviewed printing at content ID migration")
            # Only the comparison basis changes. Keep every local revision,
            # verdict, previous hash and dependent signature intact.
            history.local = migrated
    require(not snapshots, "Orphaned graph snapshot")
    review = Review(data, history)
    current = {k for k in review.state if review.state[k] == "passed"}
    require(valid - set(review.affected()) - review.dirty == current, "Inconsistent replay")
    require(all(expected.get(k) == review.expected.get(k)
                 for k in (expected.keys() | review.expected.keys()) - review.dirty),
             "Registered obligations disagree with the current edition")
    review.batches = batches
    review.next_number = len(records) + 1
    review.scoped_release = (not review.changes and len(events) == 2606
                             and digest(events) == PSEF_RELEASE)
    return review


def batch_rows(review):
    yield ("batch", "reason", "changed", "affected", "passed", "unresolved", "retired", "seeds")
    for number, (reason, keys, affected) in review.batches.items():
        remaining = affected & review.state.keys()
        passed = sum(review.state[k] == "passed" for k in remaining)
        yield (number, reason, len(keys), len(affected), passed, len(remaining) - passed,
               " ".join(sorted(affected - remaining)),
               "all articles" if reason in ("baseline", "round", "printing") else " ".join(sorted(keys)))


def check_batch(review, number):
    affected = review.batches[number][2]
    retired = sorted(affected - review.state.keys())
    missing = [k for k in review.unfinished() if k in affected]
    if retired:
        print("Retired without a pass on the current text:", *retired)
    if not affected.intersection(review.state):
        print(f"Batch {number} has no surviving conclusion to check.")
        return 1
    if review.changes or missing:
        review.summary()
        print(f"Batch {number}: {len(missing)} unresolved in the current text.", *missing)
        return 1
    print(f"Batch {number}: all {len(affected) - len(retired)} surviving nodes have current reviews.")
    return 0


def tsv(stream, rows):
    csv.writer(stream, delimiter="\t", lineterminator="\n").writerows(rows)


def evidence_report(review):
    yield "# Mathematical review of the three articles"
    total = len(review.order)
    yield (f"{total - len(review.unfinished())} of {total} nodes have current passes. "
           "Read each entry as the named reviewer's judgment, with the recorded premises. "
           "An expired judgment gives no credit to the new version.")
    if review.changes:
        yield f"**{len(review.changes)} source changes still need registration.**"
    for k in review.order:
        if k not in review.history.last:
            continue
        entry = review.history.last[k]
        yield f"## {k} · {review.state[k]}"
        if review.state[k] == "stale":
            yield "**The following review refers to a previous version.**"
        yield (f"{entry['reviewer']} · {entry['date']} · {entry['verdict']} · "
               f"version {entry['version'][:16]}")
        if review.blockers[k]:
            yield "Open premises include " + ", ".join(review.blockers[k]) + "."
        yield entry["statement"]
        yield entry["argument"]
        for title, field in [("Applications of premises", "inputs"), ("External results", "sources")]:
            if entry[field]:
                yield "### " + title
                yield "\n".join(f"- **{dep}**  {note or 'Open'}" for dep, note in entry[field].items())


def export(review, comparisons):
    for path, rows in ((REPORT, review.rows(review.order)), (QUEUE, review.rows(review.unfinished())),
                       (BATCHES, batch_rows(review)), (EDITIONS, abstracts.rows(comparisons))):
        temp = path.with_suffix(".tmp")
        with temp.open("w", encoding="utf-8", newline="") as f:
            tsv(f, rows)
        temp.replace(path)
    temp = NOTES.with_suffix(".tmp")
    temp.write_text("\n\n".join(evidence_report(review)) + "\n", encoding="utf-8")
    temp.replace(NOTES)


def inspect(review, key):
    print(key, review.state[key], "blocked by", *review.blockers[key])
    for file, line, body, owners, loc, _ in review.blocks:
        if key in owners:
            print(f"\nPapers/build/{file}/main.tex:{line} ({loc})\n{body.strip()}")
    print("\nRecorded premises")
    for p, loc in review.graph[key].items():
        print(p, review.nodes.get(p, {}).get("loc", "-"), *loc)
    for name in review.expected[key]["sources"]:
        print("External source", name)
    if key in review.history.last:
        print("\nLast review, which may be stale")
        print(json.dumps(review.history.last[key], indent=2, ensure_ascii=False))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--sync", action="store_true", help="register changed text without passing it")
    group.add_argument("--advance", action="store_true", help="reopen every node after a completed review")
    group.add_argument("--check-final", action="store_true", help="require final mathematical review and checked abstracts")
    group.add_argument("--abstracts", action="store_true", help="list display, abstract and supporting result versions")
    group.add_argument("--check-abstracts", action="store_true", help="require three current abstract comparisons")
    group.add_argument("--abstract-template", choices=abstracts.SUPPORT, help="blank comparison for one abstract")
    group.add_argument("--changes", action="store_true", help="show unsynced changes and dependents")
    group.add_argument("--ready", action="store_true", help="unfinished nodes without open premises")
    group.add_argument("--batches", action="store_true", help="review coverage of each revision")
    group.add_argument("--batch", type=int, metavar="N", help="surviving members of a frozen scope")
    group.add_argument("--check-batch", type=int, metavar="N",
                       help="require current reviews for the surviving scope of one revision")
    group.add_argument("--show", metavar="KEY", help="display current argument and latest review")
    group.add_argument("--template", metavar="KEY", help="prepare one blank review as JSON")
    group.add_argument("--record", type=Path, metavar="FILE", help="append one completed review")
    group.add_argument("--record-many", type=Path, metavar="JSONL",
                       help="append fully versioned reviews in prerequisite order, all or none")
    group.add_argument("--check", nargs="?", const="", metavar="KEY",
                       help="fail unless current passes cover KEY with its premises, or everything")
    cli.add_argument("--export", action="store_true", help="also refresh the local TSVs")
    args = cli.parse_args()
    raw = JOURNAL.read_bytes() if JOURNAL.is_file() else b""
    events = [parse(line) for line in raw.decode("utf-8").splitlines()]
    texts, labels = articles.current()
    data = articles.dependencies(texts, labels)[0]
    review = replay(data, events)
    for number in (args.batch, args.check_batch):
        if number is not None and number not in review.batches:
            cli.error(f"Unknown batch {number}")
    for k in (args.show, args.template, args.check):
        if k and k not in review.graph:
            cli.error(f"Unknown key {k}")
    if args.sync or args.record or args.record_many or args.advance:
        additions = list(review.changes)
        if args.advance:
            review.require_complete()
            additions = [review.history.next_round()]
        if args.sync and additions:
            additions.append(registration(review.next_number, additions, review.expected))
        previous_batches = review.batches.keys()
        if args.record:
            entry = parse(args.record.read_text(encoding="utf-8"))
            review.accept(entry)
            additions = [entry]
        if args.record_many:
            require(not review.changes, "Register the new text with --sync first")
            additions = [parse(s) for s in args.record_many.read_text(encoding="utf-8").splitlines()]
            require(additions, "Empty review set")
            keys = []
            for record in additions:
                key = record["key"]
                evidence(record, review.expected[key])
                keys.append(key)
            require(keys == [k for k in review.order if k in set(keys)],
                     "Use each key once in topological order")
        # Full replay enforces exact prerequisite versions, chronology and blockers
        # for every decision, including decisions within one atomic submission.
        review = replay(data, events + additions)
        if additions:
            require(edition()[5] == data[5], "Article or graph changed during review")
            require(not raw or raw.endswith(b"\n"), "Truncated review journal")
            with JOURNAL.open("a+b") as f:
                fcntl.flock(f, fcntl.LOCK_EX)
                f.seek(0)
                require(f.read() == raw, "Review journal changed, retry with current sources")
                f.write("".join(encode(e) + "\n" for e in additions).encode("utf-8"))
        if args.sync:
            print(f"Registered {max(0, len(additions)-1)} source changes. No approvals granted.")
        elif args.record_many:
            print(f"Recorded {len(additions)} article decisions.")
        elif args.advance:
            print(f"Reopened all three articles for round {review.history.round}.")
        else:
            print(f"Recorded {entry['verdict']} for {entry['key']}.")
        for number in review.batches.keys() - previous_batches:
            print(f"Batch {number} affects {len(review.batches[number][2])} nodes.")
    comparisons = abstracts.inspect(texts, review, parse)
    if args.export or args.sync or args.record or args.record_many or args.advance:
        export(review, comparisons)
    if args.changes:
        tsv(sys.stdout, review.rows(review.affected()))
        for k in sorted(review.dirty - review.graph.keys()):
            print("Removed:", k, file=sys.stderr)
    elif args.ready:
        tsv(sys.stdout, review.rows(k for k in review.unfinished() if not review.blockers[k]))
    elif args.batches:
        tsv(sys.stdout, batch_rows(review))
    elif args.batch is not None:
        affected = review.batches[args.batch][2]
        tsv(sys.stdout, review.rows(k for k in review.order if k in affected))
        for k in sorted(affected - review.state.keys()):
            print("Retired:", k, file=sys.stderr)
    elif args.check_batch is not None:
        return check_batch(review, args.check_batch)
    elif args.show:
        inspect(review, args.show)
    elif args.template:
        require(not review.changes, "Register the new text with --sync first")
        print(json.dumps(review.template(args.template), indent=2, ensure_ascii=False))
    elif args.abstracts:
        tsv(sys.stdout, abstracts.rows(comparisons))
    elif args.abstract_template:
        print(json.dumps(comparisons[args.abstract_template]["template"], indent=2, ensure_ascii=False))
    elif args.check_abstracts:
        abstracts.check(comparisons)
        print(abstracts.summary(comparisons))
    elif args.check_final:
        review.final_check()
        abstracts.check(comparisons)
        if review.scoped_release:
            print("Section 8.4 release approved after the 11 reassessments in batch 2588. "
                  "No additional full round was performed.")
        print(f"Three separate articles, review round {review.history.round}. "
              f"All {len(review.order)} mathematical reviews are current. "
              f"{abstracts.summary(comparisons)} "
              "No formal proof certification.")
    elif args.check is not None:
        missing = review.unfinished(args.check)
        if (not args.check and review.changes) or missing:
            review.summary()
            if missing:
                print("Unresolved in scope:", len(missing), "First in proof order:", *missing[:10])
            return 1
        print("Current mathematical reviews recorded for", args.check or "the three articles",
              "and all recorded prerequisites. This is not a proof certificate.")
    else:
        review.summary()
        print(abstracts.summary(comparisons))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, TypeError) as error:
        sys.exit(f"Review unavailable: {error}")
