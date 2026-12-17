"""Test the live dependency tables, projections and exclusion of cycles."""
from collections import defaultdict
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

import articles as ar


def walk(graph, start):
    """Reachability independent of the topological sort in the exporter."""
    seen = {start}
    todo = [start]
    while todo:
        for other in graph[todo.pop()]:
            if other not in seen:
                seen.add(other)
                todo.append(other)
    return seen


class Routes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.nodes, cls.full, _, cls.up = ar.edition()[:4]
        cls.ids = {k:ar.number(k) for k, v in cls.nodes.items()
                   if v["kind"] == "statement" and v["loc"].startswith("main:")}
        cls.graph = ar.main_graph(cls.ids.values())

    def test_projection_preserves_all_numbered_routes(self):
        self.assertEqual(len(self.graph), 166)
        self.assertEqual(len(walk(self.graph, "A")), 164)
        reverse = defaultdict(set)
        for k, name in self.ids.items():
            seen, first, todo = set(), set(), list(self.full[k])
            while todo:
                p = todo.pop()
                if p in seen:
                    continue
                seen.add(p)
                if p in self.ids:
                    first.add(self.ids[p])
                else:
                    todo.extend(self.full[p])
            self.assertCountEqual(first, self.graph[name])
            expected = {self.ids[p] for p in walk(self.full, k) if p in self.ids}
            self.assertEqual(walk(self.graph, name), expected)
            for p in first:
                reverse[p].add(name)
        for k, name in self.ids.items():
            self.assertEqual(walk(reverse, name),
                             {s for p,s in self.ids.items() if p == k or k in self.up[p]})

    def test_every_direct_input(self):
        # Check exact equality to the reviewed history, including shortcuts.
        frozen = ar.proposal()
        self.assertEqual({k:list(s) for k,s in self.full.items()}, frozen)
        self.assertEqual(len(list(ar.table("Supplement"))), 31)
        earlier = set(ar.read_graph(ar.HERE / "Direct.tsv"))
        independent = {x for edge in ar.table("Supplement") for x in edge.values()} - earlier
        self.assertEqual(len(independent), 6)
        self.assertEqual(set(self.full) - earlier - independent, {
            "Text-2.6", "Text-8.1", "Text-13.1", "Text-24.2"})
        self.assertEqual(sum(map(len, frozen.values())), 1526)
        with TemporaryDirectory() as tmp:
            for f in ar.REGISTER.glob("*.tsv"):
                shutil.copyfile(f, Path(tmp)/f.name)
            g = ar.read_graph()
            g["18.4"].remove("10.2")
            self.assertIn("10.2", walk(g,"18.4"))
            (Path(tmp) / "Direct.tsv").write_text(
                "".join(k+"\t"+(" ".join(v) or "-")+"\n" for k,v in g.items()))
            with self.assertRaisesRegex(ValueError, "Review every changed direct edge"):
                ar.checked_graph(Path(tmp))

    def test_new_cycles(self):
        for k, p in [("7.4", "7.1"), ("9.9", "9.2"), ("14.9", "14.1"),
                     ("14.4", "14.2"), ("18.3", "20.2"), ("25.6", "25.7")]:
            with self.subTest(key=k, extra=p):
                graph = {**self.full, k: {**self.full[k], p: ()}}
                with self.assertRaisesRegex(ValueError, "cycle"):
                    ar.closure(graph)

    def test_main_cannot_import_companions(self):
        for k in ["S.2","Q.1"]:
            with self.subTest(source=k):
                bad = {**self.full, "Pairs-R":{**self.full["Pairs-R"], k:()}}
                with self.assertRaisesRegex(ValueError,"separated paper"):
                    ar.main_graph(self.ids.values(),bad)


if __name__ == "__main__":
    unittest.main()
