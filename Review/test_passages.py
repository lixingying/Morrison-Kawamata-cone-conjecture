"""Regression checks on the three-article passage map and citation assignments."""
import unittest
from collections import defaultdict

import articles
from test_routes import walk


class Passages(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.texts, labels = articles.current()
        cls.data, cls.refs, cls.cites = articles.dependencies(cls.texts, labels)
        cls.nodes, cls.graph, cls.order, cls.up = cls.data[:4]

    def test_two_directions(self):
        reverse = defaultdict(set)
        for k,deps in self.graph.items():
            for v in deps:
                reverse[v].add(k)
        rank = {k:i for i,k in enumerate(self.order)}
        for k in self.graph:
            self.assertTrue(all(rank[v] < rank[k] for v in self.graph[k]))
            self.assertEqual(walk(self.graph,k), self.up[k] | {k})
            self.assertEqual(walk(reverse,k), {x for x in self.graph if k in self.up[x]} | {k})

    def test_separations(self):
        for k, dependency in [("7.4", "7.1"), ("9.9", "9.2"), ("14.9", "14.1"),
                              ("14.4", "14.2"), ("16.2", "16.1"), ("R.11", "R.2")]:
            self.assertIn("Text-" + dependency, self.up[k])
            self.assertNotIn(dependency, self.up[k])
        self.assertIn("DensityTrace", self.up["11.2"])
        self.assertIn("EntropyConclusion", self.up["11.1"])
        self.assertNotIn("11.1", self.up["11.2"])
        self.assertNotIn("11.2", self.up["11.1"])
        self.assertNotIn("R.10", self.up["Q.1"])
        self.assertIn("R.10", self.up["Q.2"])
        self.assertIn("S.1", self.up["TranslateObservation"])
        self.assertNotIn("S.1", self.up["S.2"])
        self.assertTrue({"S.2", "25.7"} <= self.up["Pairs-S"])
        self.assertFalse({"R.9", "25.7"} & self.up["S.2"])
        self.assertIn("7.19", self.up["Pairs-R"])
        self.assertIn("7.19", self.up["25.6"])

    def test_finite_quotients_do_not_require_bounded_polarizations(self):
        for goal in ("R.10", "R.11", "S.3", "Pairs-S", "Q.2", "Targets-Q"):
            with self.subTest(goal=goal):
                self.assertFalse({"R.2", "R.7", "R.8", "R.9", "DegreeSetup"} & self.up[goal])
        self.assertTrue({"R.7", "R.8", "R.9", "DegreeSetup"} <= self.up["Pairs-R"])

    def test_specialization_inputs(self):
        self.assertIn("RelativePicard", self.graph["R.11"])
        self.assertTrue({"S.5", "S.6", "S.9"} <= self.graph["S.10"].keys())
        self.assertTrue({"S.4", "S.5"} <= self.graph["S.11"].keys())
        self.assertTrue({"S.4", "S.5", "Text-S.1"} <= self.graph["MovingOpen"].keys())
        self.assertIn("Text-S.1", self.up["S.2"])
        self.assertIn("GenericAmple", self.graph["S.1"])
        self.assertFalse({"GenericAmple", "S.1", "S.9", "S.10"} & self.up["S.2"])
        self.assertFalse({"R.5", "R.6"} & self.up["S.5"])
        self.assertFalse({"R.5", "S.5"} & self.up["S.4"])

    def test_fields_and_target_models(self):
        self.assertTrue({"RationalBoundary", "CanonicalBase", "SurfaceFields"} <= self.graph["Q.3"].keys())
        self.assertTrue({"Q.4", "Q.5", "NegativePart"} <= self.graph["CurveCount"].keys())
        self.assertIn("Q.3", self.graph["Torsor"])
        self.assertTrue({"Torsor", "Valuations", "Q.4"} <= self.graph["Q.6"].keys())
        self.assertTrue({"Q.3", "Q.4", "Q.5", "Q.6", "Q.7"} <= self.up["Q.1"])
        self.assertFalse({"25.7", "R.10", "S.2", "Q.2"} & self.up["Q.1"])

    def test_noncollapsed_proof_order(self):
        # The construction of the exact potential precedes the solve, then
        # the projection.  A compact-pair argument is independent of the
        # fibre estimates.  The uniform corollary uses the completed theorem.
        self.assertNotIn("5.7", self.up["Iteration"])
        self.assertNotIn("5.8", self.up["5.7"])
        self.assertNotIn("7.10", self.up["7.11"])
        self.assertNotIn("Link", self.up["7.12"])
        self.assertNotIn("MovingCenters", self.up["7.19"])
        self.assertNotIn("7.21", self.up["7.1"])
        for k, inputs in {
            "5.7": {"Iteration", "WeightedEdge"},
            "5.8": {"5.7", "LocalFunctions"},
            "7.10": {"Filling", "RegularFibres", "CollarCoordinates"},
            "7.11": {"7.2", "GoodPoints"},
            "7.19": {"Exceptional", "7.2", "7.3", "Measurements"},
            "7.21": {"7.1", "Text-7.1", "7.20"},
        }.items():
            with self.subTest(k=k):
                self.assertTrue(inputs <= self.graph[k].keys())

    def test_conditional_minimum_and_separate_nef_argument(self):
        for k, inputs in {
            "Domination": {"1.4", "PrimeClosure", "TauCompact"},
            "CompactRatio": {"DualMinimum", "Domination", "LevelHit", "TauCompact"},
            "2.6": {"2.7", "2.8", "Flag"},
            "3.2": {"WallFacts", "2.3", "1.4"},
        }.items():
            with self.subTest(k=k):
                self.assertTrue(inputs <= self.graph[k].keys())
        self.assertFalse({"2.3", "2.10", "3.2", "25.7"} & self.up["1.1"])
        self.assertFalse({"2.3", "3.2", "GenericPlane"} & self.up["2.6"])

    def test_direct_premises_of_prose(self):
        # Endpoint reachability alone cannot detect their removal.
        for k, inputs in {
            "EntropyConclusion": {"DensityTrace", "EntropyData", "HeatBounds"},
            "ImplicitScale": {"12.2"},
            "CapacityConclusion": {"LogEnergy"},
            "CylinderConclusion": {"19.4", "SurfaceInputs"},
            "ConeComparison": {"7.10", "7.11"},
            "FrameDivergence": {"20.9"},
        }.items():
            with self.subTest(k=k):
                self.assertTrue(inputs <= self.graph[k].keys())

    def test_formula_inputs_are_direct(self):
        for _,line,owners,command,label,number,role,targets in self.refs:
            if role in ("input","section","formulation"):
                for k in owners.split():
                    with self.subTest(owner=k, line=line, label=label):
                        self.assertTrue(set(targets.split()) <= self.graph[k].keys())
        self.assertIn("12.2", self.graph["CapacityConclusion"])
        self.assertIn("ImplicitScale", self.graph["CapacityConclusion"])
        self.assertIn("Text-7.1", self.graph["7.4"])

    def test_source_lines(self):
        lines={k:v.splitlines() for k,v in self.texts.items()}
        for paper,line,owners,command,label,*_ in self.refs:
            self.assertIn("{"+label+"}", lines[paper][line-1])
            self.assertTrue(set(owners.split()) <= self.graph.keys())
        for paper,line,owners,key,_ in self.cites:
            self.assertIn(key,lines[paper][line-1])
            self.assertTrue(set(owners.split()) <= self.graph.keys())
        seeds={k for _,_,owners,key,_ in self.cites if key=="arXiv-1412.0441" for k in owners.split()}
        self.assertTrue({"EntropyConclusion","CylinderConclusion"} <= seeds)

    def test_coverage(self):
        self.assertEqual((len(self.nodes),len(self.refs),len(self.cites)),(417,1148,323))
        self.assertEqual(len(self.up["Pairs-R"]),361)
        self.assertEqual(set(self.graph["Pairs-R"]),{"Claim","R.1","25.7"})
        self.assertIn("New-RealTarget",self.graph)
        self.assertNotIn("New-RealTarget",self.up["Q.2"])
        self.assertNotIn("S.2",self.up["SpecializationGuide"])
        self.assertIn("10.2",self.graph["18.4"])
