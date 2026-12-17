"""Mutation tests for the mathematical review register. No reviews are written."""
from copy import deepcopy
import unittest
from unittest.mock import patch

import recheck as review


def fixture(data, key, events, verdict="pass"):
    return simulated_note(review.Review(data, events), key, verdict)


def simulated_note(v, key, verdict="pass"):
    # Fictional reviews for the test data only, never read or write ReviewLog.jsonl.
    event = deepcopy(v.template(key))
    event.update(reviewer="In-memory test", date="2000-01-01", verdict=verdict,
                 statement="Test statement only", argument="Test proof only")
    for group in ("inputs", "sources"):
        for k in event[group]:
            event[group][k] = "Test fixture for " + k
    return event


def seed(data):
    """Pass an in-memory test graph in topological order."""
    events = review.History().changes(data[5])
    # Work one topological layer at a time to keep the full-graph test fast.
    for _ in data[2]:
        audit = review.Review(data, events)
        if not audit.unfinished():
            return events
        for k in audit.unfinished():
            if not audit.blockers[k]:
                event = simulated_note(audit, k)
                audit.accept(event)
                events.append(event)
    raise AssertionError("Test graph did not resolve")


class Ledger(unittest.TestCase):
    def setUp(self):
        graph = {"A": {}, "B": {"A": ()}, "C": {"B": ()}, "D": {}}
        citations = [("", 1, "", "A", "X", "2", "Theorem 1")] * 2
        self.data = ({}, graph, list(graph), review.articles.closure(graph),
                     review.obligations(graph, citations), {k: review.digest(k) for k in graph}, [])
        self.blank = review.History().changes(self.data[5])
        self.done = seed(self.data)

    def test_new_is_not_verified(self):
        v = review.Review(self.data, self.blank)
        self.assertEqual(v.unfinished(), list(self.data[1]))
        self.assertEqual(v.blockers["C"], ["B"])
        with self.assertRaisesRegex(ValueError, "Unresolved premises"):
            v.accept(fixture(self.data, "C", self.blank))

    def test_gap_and_repair_without_edit(self):
        gap = fixture(self.data, "A", self.done, "gap")
        events = self.done + [gap]
        v = review.Review(self.data, events)
        self.assertEqual(v.state, {"A": "gap", "B": "stale", "C": "stale", "D": "passed"})
        self.assertFalse(v.unfinished("D"))
        old = fixture(self.data, "B", self.done)
        for k in ("A", "B", "C"):
            new = fixture(self.data, k, events)
            v.accept(new)
            events.append(new)
            v = review.Review(self.data, events)
            if k == "A":
                self.assertEqual(v.unfinished(), ["B", "C"])
                with self.assertRaisesRegex(ValueError, "Outdated review"):
                    v.accept(old)
        self.assertFalse(v.unfinished())

    def test_revert_does_not_restore_pass(self):
        data = deepcopy(self.data)
        data[5]["A"] = review.digest("stronger")
        v = review.Review(data, self.done)
        self.assertEqual(v.affected(), ["A", "B", "C"])
        self.assertEqual(v.unfinished(), v.affected())
        with self.assertRaisesRegex(ValueError, "Register"):
            v.accept(fixture(data, "A", self.done))
        events = self.done + v.changes
        events += review.Review(self.data, events).changes
        v = review.Review(self.data, events)
        self.assertFalse(v.changes)
        self.assertEqual(v.unfinished(), ["A", "B", "C"])

    def test_obligations_and_history(self):
        v = review.Review(self.data, self.done)
        for key, field in (("B", "inputs"), ("A", "sources")):
            e = fixture(self.data, key, self.done)
            name = next(iter(e[field]))
            e[field][name] = "  "
            with self.assertRaisesRegex(ValueError, "Missing reasoning"):
                v.accept(e)
            del e[field][name]
            with self.assertRaisesRegex(ValueError, "Missing or extra"):
                v.accept(e)
        self.assertEqual(len(v.expected["A"]["sources"]), 2)
        with self.assertRaisesRegex(ValueError, "Duplicate JSON"):
            review.parse('{"key":"A","key":"B"}')
        with self.assertRaisesRegex(ValueError, "history"):
            review.Review(self.data, self.done + [self.done[-1]])

    def test_batch_survives_changed_edges(self):
        events = self.done + [review.registration(1, self.blank, self.data[4])]
        changed = deepcopy(self.data)
        changed[5]["A"] = review.digest("stronger")
        audit = review.replay(changed, events)
        first = audit.next_number
        events += audit.changes + [review.registration(first, audit.changes, changed[4])]
        self.assertEqual(review.replay(changed, events).batches[first][2], {"A", "B", "C"})

        # Later removing B's use of A cannot remove B or C from this batch.
        changed[1]["B"].clear()
        changed[3].update(review.articles.closure(changed[1]))
        changed[4]["B"]["inputs"].clear()
        changed[5]["B"] = review.digest("independent proof")
        audit = review.replay(changed, events)
        second = audit.next_number
        events += audit.changes + [review.registration(second, audit.changes, changed[4])]
        for i, k in enumerate(["A", "B", "C"]):
            audit = review.replay(changed, events)
            self.assertEqual(audit.batches[first][2], {"A", "B", "C"})
            self.assertEqual(audit.batches[second][2], {"B", "C"})
            self.assertEqual(list(review.batch_rows(audit))[-2][4:6], (i, 3-i))
            with patch("builtins.print"):
                self.assertEqual(review.check_batch(audit, first), 1)
            events.append(simulated_note(audit, k))
        audit = review.replay(changed, events)
        with patch("builtins.print"):
            self.assertEqual(review.check_batch(audit, first), 0)
        events.append(simulated_note(audit, "B", "reopen"))
        after = review.replay(changed, events)
        self.assertEqual(after.batches[audit.next_number], ("reopen", {"B"}, {"B", "C"}))
        self.assertEqual(after.unfinished(), ["B", "C"])

    def test_replay_invalid_history(self):
        snap = review.registration(1, self.blank, self.data[4])
        events = self.done + [snap]
        first = review.replay(self.data, events)
        replacement = simulated_note(first, "A")
        latest = review.replay(self.data, events + [replacement])
        self.assertEqual(latest.batches[first.next_number],
                         ("reassessment", {"A"}, {"A", "B", "C"}))
        self.assertEqual(latest.unfinished(), ["B", "C"])
        corrupted = deepcopy(events + [replacement])
        corrupted[len(self.blank)]["version"] = "0"*64
        with self.assertRaisesRegex(ValueError, "Outdated historical"):
            review.replay(self.data, corrupted)
        with self.assertRaisesRegex(ValueError, "Duplicate batch"):
            review.replay(self.data, events + [snap])
        with self.assertRaisesRegex(ValueError, "Missing graph"):
            review.replay(self.data, self.done)
        with self.assertRaisesRegex(ValueError, "Invalid graph"):
            review.replay(self.data, self.done + [dict(snap, hash="0"*64)])
        premature = fixture(self.data, "B", self.blank)
        with self.assertRaisesRegex(ValueError, "Unresolved historic"):
            review.replay(self.data, self.blank + [snap, premature])

    def test_second_round(self):
        events = self.done + [review.registration(1, self.blank, self.data[4])]
        first = review.replay(self.data, events)
        with self.assertRaisesRegex(ValueError, "full new round"):
            first.final_check()
        marker = first.history.next_round()
        with self.assertRaisesRegex(ValueError, "Incomplete historical"):
            review.replay(self.data, self.blank + [events[-1], marker])
        events.append(marker)
        rerun = review.replay(self.data, events)
        self.assertEqual(set(rerun.state.values()), {"stale"})
        with self.assertRaisesRegex(ValueError, "Outdated"):
            rerun.accept(simulated_note(first, "A"))
        for key in self.data[2]:
            events.append(simulated_note(review.replay(self.data, events), key))
        review.replay(self.data, events).final_check()
        data = deepcopy(self.data)
        data[5]["A"] = review.digest("repaired")
        v = review.replay(data, events)
        events += v.changes + [review.registration(v.next_number, v.changes, data[4])]
        for key in ("A", "B", "C"):
            events.append(simulated_note(review.replay(data, events), key))
        v = review.replay(data, events)
        self.assertEqual(v.unfinished(), [])
        with self.assertRaisesRegex(ValueError, "full new round"):
            v.final_check()

    def test_retired_node(self):
        # A deleted conclusion is listed explicitly and contributes no pass.
        data = deepcopy(self.data)
        for i in (1, 3, 4, 5):
            del data[i]["C"]
        data[2].remove("C")
        events = self.done + [review.registration(1, self.blank, self.data[4])]
        a = review.replay(data, events)
        events += a.changes + [review.registration(a.next_number, a.changes, data[4])]
        a = review.replay(data, events)
        self.assertEqual(list(review.batch_rows(a))[-1][3:7], (1, 0, 0, "C"))
        with patch("builtins.print"):
            self.assertEqual(review.check_batch(a, max(a.batches)), 1)

if __name__ == "__main__":
    unittest.main()
