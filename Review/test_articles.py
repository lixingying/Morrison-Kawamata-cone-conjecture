"""Regressions on real article texts. All simulated verdicts stay in memory."""
from copy import deepcopy
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import articles
from Papers import snapshot
import recheck as review
from test_recheck import seed
from test_routes import walk


def marked(body):
    if "\n" in body:
        return body.replace("\n", "\n% test\n", 1)
    return body + " % test"


class Printings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files, cls.labels = articles.current()
        cls.data, cls.refs, cls.cites = articles.dependencies(cls.files, cls.labels)
        cls.nodes, cls.graph, _, _, _, cls.raw, cls.blocks = cls.data
        cls.events = seed(cls.data)
        cls.reverse = {k: set() for k in cls.graph}
        for k, inputs in cls.graph.items():
            for p in inputs:
                cls.reverse[p].add(k)

    def mutate(self, files, **options):
        data = articles.dependencies(files, self.labels, **options)[0]
        v = review.Review(data, self.events)
        self.assertTrue(v.dirty)
        self.assertEqual(set(v.unfinished()), set().union(*(walk(self.reverse,k) for k in v.dirty)))
        with self.assertRaisesRegex(ValueError,"Incomplete current"):
            v.final_check()
        return v

    def edit_block(self, key, kind, change):
        files = self.files.copy()
        for name, _, body, owners, role, _ in self.blocks:
            if key in owners and kind == role:
                revised = change(body)
                self.assertNotEqual(revised, body)
                self.assertEqual(files[name].count(body), 1)
                files[name] = files[name].replace(body, revised)
                return self.mutate(files)
        self.fail("No matching block for " + key)

    def test_stronger_hypothesis_same_graph(self):
        audit = self.edit_block("20.9", "statement", lambda s: s.replace(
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
        for key, kind in (("20.6", "proof"), ("20.8", "proof"),
                          ("RelativeForms", "passage")):
            with self.subTest(key=key):
                a = self.edit_block(key, kind, marked)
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
        v = self.edit_block("AngularIntegrals", "passage", lambda s: s.replace(
            r"\eta_b(Y)=w_0", r"\eta_b(Y)=-w_0", 1))
        self.assertEqual(v.dirty, {"AngularIntegrals"})
        self.assertEqual(set(v.unfinished()), walk(self.reverse, "AngularIntegrals"))
        for key in ("SignedCharacter", "20.1", "StripEdges", "21.1", "FluxField", "23.1"):
            self.assertEqual(v.state[key], "stale")
        for key in ("20.4", "20.5", "20.9", "19.1"):
            self.assertEqual(v.state[key], "passed")

    def test_proof_only_and_unnumbered(self):
        for key, kind in (("1.4", "proof"), ("LogEnergy", "passage")):
            with self.subTest(key=key):
                a = self.edit_block(key, kind, marked)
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
                changed = self.edit_block(source, "passage", lambda s: s.replace(old, new, 1))
                self.assertEqual(changed.graph, self.graph)
                self.assertEqual(changed.dirty, {source})
                self.assertEqual(set(changed.unfinished()), walk(self.reverse, source))
                self.assertEqual(changed.state[first], "stale")
                self.assertEqual(changed.state[use], "stale")
                self.assertEqual(changed.state[independent], "passed")

    def test_hypotheses_of_delayed_and_interrupted_proofs(self):
        for key, old, new, use in [
                ("2.6", "nef Cartier divisor", "nef real divisor", "NefSetup"),
                ("8.1", r"\vol_g(M)=1/6", r"\vol_g(M)\le1/6", "NerveScaling"),
                ("13.1", "rank at least $d-1$", "rank at least $d-2$", "LastEstimates"),
                ("24.2", "for every $s_i", "for some $s_i", "PlaneIndependence")]:
            with self.subTest(statement=key):
                altered = self.edit_block(key, "statement", lambda s: s.replace(old, new, 1))
                self.assertEqual(altered.graph, self.graph)
                self.assertIn("Text-"+key, altered.dirty)
                self.assertIn("Text-"+key, self.graph[use])
                self.assertNotIn(key, self.data[3][use])
                self.assertEqual(altered.state[use], "stale")
                self.assertEqual(altered.state["Pairs-R"], "stale")
                proof = self.edit_block(key, "proof", marked)
                self.assertEqual(proof.state[use], "passed")

    def test_period_hypotheses_are_tracked_before_theorem_17_1(self):
        # Keep the graph fixed. Weakening either input removes the reason
        # an integral diagram must vanish on the approximating manifolds.
        for name in (r"\Lambda_{3,i}", r"\Lambda^0_{2,i}"):
            with self.subTest(minimum=name):
                v = self.edit_block("17.1", "statement", lambda s: s.replace(
                    name + r"\to\infty", name + r"\ge 1", 1))
                self.assertEqual(v.dirty, {"17.1", "Text-17.1"})
                self.assertEqual(v.graph, self.graph)
                self.assertEqual(set(v.unfinished()), walk(self.reverse, "Text-17.1"))
                for key in ("SweepObstruction", "17.2", "17.3", "17.1", "25.7",
                            "Pairs-R", "Pairs-S", "Targets-Q"):
                    self.assertEqual(v.state[key], "stale")
                self.assertEqual(v.state["TensorLimit"], "passed")
        w = self.edit_block("17.1", "proof", marked)
        self.assertEqual(w.state["SweepObstruction"], "passed")
        self.assertEqual(w.state["17.2"], "passed")

    def test_vertical_bracket_convention_controls_the_local_signs(self):
        audit = self.edit_block("18.1", "statement", lambda s: s.replace(
            r"[v,w]=A(v\times w)", r"[v,w]=A(w\times v)", 1))
        self.assertEqual(audit.graph, self.graph)
        self.assertEqual(audit.dirty, {"18.1", "Text-18.1"})
        self.assertEqual(set(audit.unfinished()), walk(self.reverse, "Text-18.1"))
        for key in ("ThreePlane", "18.5", "18.6", "20.2", "23.1", "25.7", "Targets-Q"):
            self.assertEqual(audit.state[key], "stale")
        self.assertEqual(audit.state["18.4"], "passed")
        proof = self.edit_block("18.1", "proof", marked)
        self.assertEqual(proof.state["18.6"], "stale")
        for key in ("ThreePlane", "18.5"):
            self.assertEqual(proof.state[key], "passed")

    def test_five_dimensional_exclusion_follows_the_period_bound(self):
        self.assertIn("15.1", self.graph["FiveExclusion"])
        self.assertIn("Text-15.1", self.graph["BlowupInput"])
        self.assertNotIn("FiveExclusion", self.data[3]["15.1"])
        proof = self.edit_block("15.1", "proof", marked)
        self.assertEqual(set(proof.unfinished()), walk(self.reverse, "15.1"))
        self.assertEqual(proof.state["FiveExclusion"], "stale")
        for key in ("BlowupInput", "FirstHit", "15.2", "16.3"):
            self.assertEqual(proof.state[key], "passed")
        for old, new in (("essential dimension five", "essential dimension four"),
                         ("L_i^{-3}", "L_i^{0}")):
            with self.subTest(change=old):
                text = self.edit_block("15.1", "statement", lambda s: s.replace(old, new, 1))
                self.assertEqual(text.dirty, {"15.1", "Text-15.1"})
                self.assertEqual(set(text.unfinished()), walk(self.reverse, "Text-15.1"))
                for key in ("BlowupInput", "15.2", "15.1", "FiveExclusion", "24.2"):
                    self.assertEqual(text.state[key], "stale")

    def test_open_union_precedes_extension_of_the_parallel_field(self):
        self.assertEqual(set(self.graph["CoverRegular"]), {"15.3", "SignedCover"})
        self.assertIn("15.5", self.graph["CoverPrimitive"])
        self.assertIn("SignedCover", self.graph["16.1"])
        changed = self.edit_block("15.5", "statement", lambda s: s.replace(
            "a parallel unit field", "a smooth unit field", 1))
        self.assertEqual(changed.dirty, {"15.5"})
        self.assertEqual(set(changed.unfinished()), walk(self.reverse, "15.5"))
        for key in ("CoverPrimitive", "Orientation", "15.6", "15.7", "15.1", "16.1"):
            self.assertEqual(changed.state[key], "stale")
        for key in ("CoverRegular", "15.4", "15.8"):
            self.assertEqual(changed.state[key], "passed")
        blowup = self.edit_block("CoverBlowup", "passage", lambda s: s + " % rescaling")
        self.assertEqual(blowup.state["CoverRegular"], "passed")
        self.assertEqual(blowup.state["15.5"], "stale")

    def test_assumptions_are_not_conclusions(self):
        v = self.edit_block("7.1", "statement", marked)
        self.assertIn("Text-7.1", v.dirty)
        self.assertEqual(v.state["7.4"], "stale")
        v = self.edit_block("7.1", "proof", marked)
        self.assertEqual(v.state["7.4"], "passed")
        self.assertEqual(v.state["8.1"], "stale")

    def test_deleted_assumption_in_final_application(self):
        v = self.edit_block("Pairs-R", "proof", lambda s:s.replace("simply connected ",""))
        self.assertEqual(v.dirty, {"Pairs-R"})
        self.assertFalse(v.unfinished("25.7"))
        self.assertFalse(v.unfinished("S.3"))
        self.assertFalse(v.unfinished("Targets-Q"))

    def test_four_plane_normalization(self):
        v = self.edit_block("PlaneIndependence","passage", marked)
        self.assertEqual(v.dirty, {"PlaneIndependence"})
        self.assertEqual(len(v.unfinished()),13)
        self.assertTrue({"24.2", "New-ScaleSelection","25.7","Pairs-R","Pairs-S","Targets-Q"}
                        <= set(v.unfinished()))

    def test_gain_is_a_shared_hypothesis_of_both_period_arguments(self):
        v = self.edit_block("24.2", "proof", lambda s: s.replace(
            r"\sqrt{R/d}", r"\sqrt{d/R}", 1))
        self.assertEqual(v.graph, self.graph)
        self.assertEqual(v.dirty, {"24.2", "New-SecondCircle", "New-ScaleSelection"})
        self.assertEqual(v.state["PlaneIndependence"], "passed")
        for target in ("25.7", "Pairs-R", "Pairs-S", "Targets-Q"):
            self.assertEqual(v.state[target], "stale")

    def test_selection_prefix_does_not_enter_the_preceding_circle_argument(self):
        v = self.edit_block("24.2", "proof", lambda s: s.replace(
            r"L p_4^{5/2}", r"L p_4^{1/2}", 1))
        self.assertEqual(v.graph, self.graph)
        self.assertEqual(v.dirty, {"24.2", "New-ScaleSelection"})
        self.assertEqual(v.state["New-SecondCircle"], "passed")
        self.assertEqual(v.state["Targets-Q"], "stale")

    def test_q_conditional_clause_only(self):
        files = self.files.copy()
        files["Q"] = files["Q"].replace("Its universal cover is smooth", "Its universal cover is singular")
        v = self.mutate(files)
        self.assertEqual(v.dirty, {"Q.2"})
        self.assertFalse(v.unfinished("Q.1"))
        self.assertEqual(v.state["Targets-Q"], "stale")
        self.assertEqual(v.state["Pairs-R"], "passed")

    def test_cross_reference_and_bibliography(self):
        v = self.edit_block("R.6","proof",marked)
        self.assertTrue({"S.4","GenericAmple","S.1","Pairs-S"} <= set(v.unfinished()))
        self.assertFalse(v.unfinished("Q.1"))
        files = self.files.copy()
        files["main"] = files["main"].replace(r"\bibitem{GT} ", r"\bibitem{GT} New ")
        v = self.mutate(files)
        self.assertEqual(v.dirty, {k for f,_,who,name,_ in self.cites
                                   if f == "main" and name == "GT" for k in who.split()})
        self.assertTrue({"11.3","20.9","25.7"} <= set(v.unfinished()))
        files["main"] = files["main"].replace(r"\bibitem{GT} ", "\\bibitem{Fake} Test.\n\\bibitem{GT} ")
        with self.assertRaisesRegex(ValueError, "Unused or missing citation"):
            self.mutate(files)
        files["S"] = self.files["S"].replace(r"\cite[Lemma~26.6]{MK}",r"\cite[Lemma~26.7]{MK}")
        with self.assertRaisesRegex(ValueError, "Check cross-paper use"):
            self.mutate({**self.files,"S":files["S"]})

    def test_ambiguous_ownership_and_redirects(self):
        labels = deepcopy(self.labels)
        labels["main"]["dominant:th:threefold"] = ("26.1","theorem.26.1")
        with self.assertRaisesRegex(ValueError,"Ambiguous owner|Check printed number"):
            articles.dependencies(self.files,labels)
        text = self.files["main"].replace(r"\ref{R:smooth:main}. Applying",
                                         r"\ref{dominant:th:threefold}. Applying")
        with self.assertRaisesRegex(ValueError,"changed uses"):
            self.mutate({**self.files, "main":text})
        text = self.files["main"].replace(r"\begin{proof}", "Missing argument.\n\\begin{proof}",1)
        with self.assertRaisesRegex(ValueError,"Unassigned prose"):
            self.mutate({**self.files,"main":text})

    def test_open_and_closed_cones_in_different_scopes(self):
        for paper, macro, other in [
            ("main",r"\newcommand{\Mov}{\overline{\operatorname{Mov}}}", "S"),
            ("S",r"\newcommand{\Mov}{\operatorname{Mov}}","main")]:
            with self.subTest(change=paper):
                text = self.files[paper].replace(macro, r"\newcommand{\Mov}{X}")
                v = self.mutate({**self.files,paper:text})
                self.assertEqual(v.dirty, {k for k,n in self.nodes.items()
                                           if n["loc"].startswith(paper+":")})
                self.assertFalse(any(self.nodes[k]["loc"].startswith(other+":") for k in v.dirty))
                if paper=="main":
                    self.assertTrue({"Pairs-S","Q.2"} <= set(v.unfinished()))
                else:
                    self.assertFalse(v.unfinished("Pairs-R"))

    def test_printings_tied_to_current_tex_and_aux(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for filename in snapshot.manifest(snapshot.papers()):
                (folder / filename).parent.mkdir(exist_ok=True)
                shutil.copyfile(snapshot.BUILD / filename,folder / filename)
            with patch.object(snapshot, "BUILD",folder), patch.object(
                    snapshot,"STAMP",folder/"stamp.json"), patch("Papers.manuscripts.BUILD",folder):
                papers = snapshot.papers()
                with self.assertRaisesRegex(ValueError, "Missing or stale"):
                    snapshot.current()
                snapshot.save(papers)
                self.assertEqual(snapshot.current(),(self.files,self.labels))
                for path in [papers["S"].pdf, papers["Q"].pdf.with_suffix(".aux"),
                             papers["main"].out/"main.tex", papers["main"].pdf.with_suffix(".toc")]:
                    with self.subTest(file=path):
                        data = path.read_bytes()
                        path.write_bytes(data + b" ")
                        with self.assertRaisesRegex(ValueError,"stale|Stale"):
                            snapshot.current()
                        path.write_bytes(data)


if __name__ == "__main__":
    unittest.main()
