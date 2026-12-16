"""Mutation tests for the mathematical review register. No reviews are written."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import recheck as review
from test_routes import walk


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
    # Work one topological layer at a time to keep the full-volume test fast.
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
        self.data = ({}, graph, list(graph), review.routes.closure(graph, graph),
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
        changed[3].update(review.routes.closure(changed[1], changed[2]))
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

    def test_missing_or_stale_build(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            with patch.object(review.volume, "BUILD", folder):
                (folder / "chapter.tex").write_text("old")
                with self.assertRaisesRegex(ValueError, "Stale draft"):
                    review.volume.edition_digest({"chapter": "new"})


class Volume(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = review.edition()
        cls.events = seed(cls.data)
        _, cls.graph, _, _, _, cls.raw, cls.blocks = cls.data
        cls.files = review.require_build()
        cls.refs, cls.cites = review.passages.audit()[4:6]
        cls.links = review.ed.rows("reading.tsv")
        cls.reverse = {k: set() for k in cls.graph}
        for k, inputs in cls.graph.items():
            for p in inputs:
                cls.reverse[p].add(k)

    def mutate(self, files, blocks=None, graph=None, links=None):
        new = graph if graph is not None else self.graph
        raw = review.fingerprints(files, new, blocks or self.blocks, self.refs, self.cites,
                                  self.links if links is None else links)
        nodes, _, order, _, obligations, _, _ = self.data
        data = (nodes, new, order, review.routes.closure(new, order), obligations, raw, [])
        return review.Review(data, self.events)

    def edit_block(self, key, kind, change):
        files, blocks = self.files.copy(), self.blocks.copy()
        for j, (name, line, body, owners, loc, row) in enumerate(blocks):
            if key in owners and loc.startswith(kind):
                revised = change(body)
                self.assertNotEqual(revised, body)
                self.assertEqual(files[name].count(body), 1)
                files[name] = files[name].replace(body, revised)
                blocks[j] = (name, line, revised, owners, loc, row)
                return self.mutate(files, blocks)
        self.fail("No matching block for " + key)

    def test_stronger_hypothesis_same_graph(self):
        audit = self.edit_block("20.9", "theorem.", lambda s: s.replace(
            "finite measurable scalar", "bounded continuous scalar", 1))
        self.assertEqual(audit.dirty, {"20.9"})
        self.assertEqual(audit.graph, self.graph)
        expected = walk(self.reverse, "20.9")
        self.assertTrue({"20.9", "20.1", "FrameDivergence", "21.1", "23.1",
                         "24.2", "25.7", "Pairs-R", "Pairs-S", "Targets-Q"} <= expected)
        self.assertNotIn("8.3", expected)
        # The signed pairing uses the motions and subedges, independently
        # of the scalar Sobolev criterion and weak divergence.
        self.assertNotIn("20.10", expected)
        self.assertEqual(set(audit.unfinished()), expected)
        self.assertTrue(all(audit.state[k] == "stale" for k in expected))

    def test_signed_character_motions(self):
        for key, kind in (("20.6", "proof."), ("20.8", "proof."),
                          ("RelativeForms", "RelativeForms")):
            with self.subTest(key=key):
                a = self.edit_block(key, kind, lambda s: s + "\n% test")
                expected = walk(self.reverse, key)
                self.assertTrue({"20.10", "20.1", "23.1", "25.7"} <= expected)
                self.assertEqual(set(a.unfinished()), expected)
                self.assertEqual(a.state["20.9"], "passed")
                self.assertEqual(a.state["20.10"], "stale")

    def test_signed_periods_in_all_three_geometries(self):
        for key, direct in {
            "SignedCharacter": {"AngularIntegrals", "AngularLimit"},
            "20.1": {"SignedCharacter", "20.10", "AngularLimit", "AngularFrames"},
            "StripEdges": {"AngularIntegrals", "20.6", "20.7", "20.8"},
            "21.1": {"StripConclusion", "SignedCharacter", "20.10"},
            "FluxInputs": {"SignedCharacter", "20.10", "20.7"},
            "FluxField": {"AngularIntegrals", "20.7", "20.8"},
        }.items():
            self.assertTrue(direct <= self.graph[key].keys(), key)
        v = self.edit_block("AngularIntegrals", "AngularIntegrals", lambda s: s.replace(
            r"\eta_b(Y)=w_0", r"\eta_b(Y)=-w_0", 1))
        self.assertEqual(v.dirty, {"AngularIntegrals"})
        self.assertEqual(set(v.unfinished()), walk(self.reverse, "AngularIntegrals"))
        for key in ("SignedCharacter", "20.1", "StripEdges", "21.1", "FluxField", "23.1"):
            self.assertEqual(v.state[key], "stale")
        for key in ("20.4", "20.5", "20.9", "19.1"):
            self.assertEqual(v.state[key], "passed")

    def test_proof_only_and_unnumbered(self):
        for key, kind in (("1.4", "proof."), ("LogEnergy", "LogEnergy")):
            with self.subTest(key=key):
                a = self.edit_block(key, kind, lambda s: s + "\n% test")
                self.assertEqual(set(a.unfinished()), walk(self.reverse, key))

    def test_scope_changes_expire_the_passage_itself(self):
        # A later theorem can be reached independently. Check the first
        # unnumbered use as well as a theorem that relies on that use.
        cases = [
            ("GoodPoints", r"an \(L^2\) one-form", "a bounded one-form",
             "MovingCenters", "7.18", "Measurements"),
            ("SweepUnits", "compact $K$ in dimension four", "complete $K$ in dimension four",
             "SweepDensity", "17.2", "TensorLimit"),
            ("MapCones", r"\emph{closed} movable cone", "open movable cone",
             "MovingOpen", "S.7", "S.5"),
        ]
        for source, old, new, first, use, independent in cases:
            with self.subTest(source=source):
                self.assertIn(source, self.graph[first])
                changed = self.edit_block(source, source, lambda s: s.replace(old, new, 1))
                self.assertEqual(changed.graph, self.graph)
                self.assertEqual(changed.dirty, {source})
                self.assertEqual(set(changed.unfinished()), walk(self.reverse, source))
                self.assertEqual(changed.state[first], "stale")
                self.assertEqual(changed.state[use], "stale")
                self.assertEqual(changed.state[independent], "passed")

    def test_period_hypotheses_are_tracked_before_theorem_17_1(self):
        # Keep the graph fixed. Weakening either input removes the reason
        # an integral diagram must vanish on the approximating manifolds.
        for name in (r"\Lambda_{3,i}", r"\Lambda^0_{2,i}"):
            with self.subTest(minimum=name):
                v = self.edit_block("17.1", "theorem.", lambda s: s.replace(
                    name + r"\to\infty", name + r"\ge 1", 1))
                self.assertEqual(v.dirty, {"17.1", "Text-17.1"})
                self.assertEqual(v.graph, self.graph)
                self.assertEqual(set(v.unfinished()), walk(self.reverse, "Text-17.1"))
                for key in ("SweepObstruction", "17.2", "17.3", "17.1", "25.7",
                            "Pairs-R", "Pairs-S", "Targets-Q"):
                    self.assertEqual(v.state[key], "stale")
                self.assertEqual(v.state["TensorLimit"], "passed")
        w = self.edit_block("17.1", "proof.", lambda s: s + " % proof only")
        self.assertEqual(w.state["SweepObstruction"], "passed")
        self.assertEqual(w.state["17.2"], "passed")

    def test_vertical_bracket_convention_controls_the_local_signs(self):
        audit = self.edit_block("18.1", "theorem.", lambda s: s.replace(
            r"[v,w]=A(v\times w)", r"[v,w]=A(w\times v)", 1))
        self.assertEqual(audit.graph, self.graph)
        self.assertEqual(audit.dirty, {"18.1", "Text-18.1"})
        self.assertEqual(set(audit.unfinished()), walk(self.reverse, "Text-18.1"))
        for key in ("ThreePlane", "18.5", "18.6", "20.2", "23.1", "25.7", "Targets-Q"):
            self.assertEqual(audit.state[key], "stale")
        self.assertEqual(audit.state["18.4"], "passed")
        proof = self.edit_block("18.1", "proof.", lambda s: s + " % proof only")
        self.assertEqual(proof.state["18.6"], "stale")
        for key in ("ThreePlane", "18.5"):
            self.assertEqual(proof.state[key], "passed")

    def test_five_dimensional_exclusion_follows_the_period_bound(self):
        self.assertIn("15.1", self.graph["FiveExclusion"])
        self.assertIn("Text-15.1", self.graph["BlowupInput"])
        self.assertNotIn("FiveExclusion", self.data[3]["15.1"])
        proof = self.edit_block("15.1", "proof.", lambda s: s + " % period proof")
        self.assertEqual(set(proof.unfinished()), walk(self.reverse, "15.1"))
        self.assertEqual(proof.state["FiveExclusion"], "stale")
        for key in ("BlowupInput", "FirstHit", "15.2", "16.3"):
            self.assertEqual(proof.state[key], "passed")
        for old, new in (("essential dimension five", "essential dimension four"),
                         ("L_i^{-3}", "L_i^{0}")):
            with self.subTest(change=old):
                text = self.edit_block("15.1", "theorem.", lambda s: s.replace(old, new, 1))
                self.assertEqual(text.dirty, {"15.1", "Text-15.1"})
                self.assertEqual(set(text.unfinished()), walk(self.reverse, "Text-15.1"))
                for key in ("BlowupInput", "15.2", "15.1", "FiveExclusion", "24.2"):
                    self.assertEqual(text.state[key], "stale")

    def test_open_union_precedes_extension_of_the_parallel_field(self):
        self.assertEqual(set(self.graph["CoverRegular"]), {"15.3", "SignedCover"})
        self.assertIn("15.5", self.graph["CoverPrimitive"])
        self.assertIn("SignedCover", self.graph["16.1"])
        changed = self.edit_block("15.5", "theorem.", lambda s: s.replace(
            "a parallel unit field", "a smooth unit field", 1))
        self.assertEqual(changed.dirty, {"15.5"})
        self.assertEqual(set(changed.unfinished()), walk(self.reverse, "15.5"))
        for key in ("CoverPrimitive", "Orientation", "15.6", "15.7", "15.1", "16.1"):
            self.assertEqual(changed.state[key], "stale")
        for key in ("CoverRegular", "15.4", "15.8"):
            self.assertEqual(changed.state[key], "passed")
        blowup = self.edit_block("CoverBlowup", "CoverBlowup", lambda s: s + " % rescaling")
        self.assertEqual(blowup.state["CoverRegular"], "passed")
        self.assertEqual(blowup.state["15.5"], "stale")

    def test_assumptions_are_not_conclusions(self):
        v = self.edit_block("7.1", "theorem.", lambda s: s + " % stronger")
        self.assertIn("Text-7.1", v.dirty)
        self.assertEqual(v.state["7.4"], "stale")
        v = self.edit_block("7.1", "proof.", lambda s: s + " % proof only")
        self.assertEqual(v.state["7.4"], "passed")
        self.assertEqual(v.state["8.1"], "stale")

    def test_macro_and_reference_changes(self):
        files = self.files.copy()
        files["notation"] += "\n% test"
        self.assertEqual(self.mutate(files).unfinished(), self.data[2])
        files = self.files.copy()
        files["references"] = files["references"].replace(r"\bibitem{GT} ", r"\bibitem{GT} New ")
        audit = self.mutate(files)
        self.assertEqual(audit.dirty, review.passages.citing(self.cites, "GT"))
        self.assertTrue({"11.3", "20.9", "25.7"} <= set(audit.unfinished()))

    def test_bibliography_separators_have_no_consumers(self):
        files = self.files.copy()
        # Isolate the fingerprint step. The passage audit checks citation
        # coverage separately, including uncited or missing entries.
        key = r"\bibitem{GT} "
        self.assertIn(key, files["references"])
        files["references"] = files["references"].replace(
            key, "\\bibitem{Fixture} A test reference.\n\n" + key)
        self.assertFalse(self.mutate(files).unfinished())
        files["references"] = files["references"].replace(
            key, "\\small\n" + key)
        self.assertEqual(self.mutate(files).dirty, set(self.graph))

    def test_new_reference_reopens_all_users_and_dependents(self):
        files = self.files.copy()
        files["references"] = files["references"].replace(
            r"\bibitem{GT} ", "\\bibitem{Fixture} Test.\n\n" + r"\bibitem{GT} ")
        # Simulate citing the new item as well as the old one, with
        # unchanged statement and edges, to test ownership in isolation.
        new = [(*row[:4], "Fixture", *row[5:]) for row in self.cites if row[4] == "GT"]
        self.assertTrue(new)
        with patch.object(self, "cites", self.cites + new):
            audit = self.mutate(files)
        users = review.passages.citing(self.cites, "GT")
        self.assertEqual(audit.dirty, users)
        self.assertEqual(set(audit.unfinished()),
                         set().union(*(walk(self.reverse, k) for k in users)))

    def test_removed_input_breaks_former_users(self):
        graph = deepcopy(self.graph)
        del graph["20.9"]["11.3"]
        audit = self.mutate(self.files, graph=graph)
        self.assertEqual(set(audit.unfinished()), walk(self.reverse, "20.9"))
        self.assertEqual(audit.state["11.3"], "passed")

    def test_changed_hypothesis_note(self):
        links = deepcopy(self.links)
        next(row for row in links if row["role"] == "apply" and row["second"] == "R.1")["note"] += " test"
        audit = self.mutate(self.files, links=links)
        self.assertEqual(audit.dirty, {"Pairs-R"})
        self.assertEqual(set(audit.unfinished()), {"Pairs-R"})


if __name__ == "__main__":
    unittest.main()
