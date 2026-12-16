"""Regression checks for the current edition. Run after Complete/build.py.

Test malformed records in memory, leaving both manuscripts and tables untouched.
The test checks the recorded logic, not the mathematical arguments.
"""
from collections import defaultdict
import unittest

import check_routes as routes
import check_passages as passages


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
        cls.nodes, cls.links, cls.anchors = routes.edition_inputs()
        _, full, _, up, _, _, prior = passages.audit()
        cls.full = full
        cls.graph, cls.order, cls.upstream = routes.projection(full, prior.keys(), up)

    def table(self, **options):
        records = routes.report(self.nodes, self.graph, self.order, self.upstream, **options)
        next(records)
        return list(records)

    def test_export_and_all_queries(self):
        # Independent DFS to the first numbered node on each path.
        direct = {k: set() for k in self.graph}
        for k in direct:
            seen, todo = set(), list(self.full[k])
            while todo:
                p = todo.pop()
                if p in seen:
                    continue
                seen.add(p)
                if p in direct:
                    direct[k].add(p)
                else:
                    todo.extend(self.full[p])
        self.assertCountEqual(self.order, list(direct))
        positions = {k: i for i, k in enumerate(self.order)}
        reverse = defaultdict(set)
        edges = self.table(edges=True)
        self.assertCountEqual([(k, p) for k, p, *_ in edges],
                              [(k, p) for k in direct for p in direct[k]])
        for key, prem, role, src, dst in edges:
            reverse[prem].add(key)
            self.assertLess(positions[prem], positions[key])
            self.assertTrue(role and src and dst)
        rows = self.table()
        self.assertEqual([r[0] for r in rows], self.order)
        for key, _, inputs, _ in rows:
            self.assertCountEqual(inputs.split(), list(direct[key]))
            for option, graph in (("needs", direct), ("impact", reverse)):
                with self.subTest(key=key, query=option):
                    ids = [r[0] for r in self.table(**{option: key})]
                    self.assertEqual(ids, sorted(walk(graph, key), key=positions.get))

    def alter(self, key, **changes):
        return {**self.nodes, key: {**self.nodes[key], **changes}}

    def test_every_direct_input(self):
        # Removing even a transitive shortcut must break the frozen edge list.
        for k in self.full:
            for p in self.full[k]:
                with self.subTest(key=k, missing=p):
                    graph = {**self.full, k: {j: edge for j, edge in self.full[k].items() if j != p}}
                    with self.assertRaisesRegex(ValueError, "Unreviewed dependency"):
                        passages.check_pin(graph)

    def test_new_cycles(self):
        for k, p in [("7.4", "7.1"), ("9.9", "9.2"), ("14.2", "14.1"),
                     ("14.4", "14.2"), ("18.3", "20.2"), ("25.6", "25.7")]:
            with self.subTest(key=k, extra=p):
                graph = {**self.full, k: {**self.full[k], p: ()}}
                with self.assertRaisesRegex(ValueError, "Circular"):
                    routes.ordered(graph)

    def test_provenance(self):
        for key in self.nodes.keys() - routes.PROSE.keys():
            with self.subTest(result=key), self.assertRaisesRegex(ValueError, "no attributed proof"):
                routes.skeleton(self.alter(key, proofs=[]), self.links, self.anchors)
        for anchor in ("theorem.1.4", self.nodes["20.4"]["proofs"][0]):
            with self.assertRaisesRegex(ValueError, "missing statement or proof|misplaced citation"):
                routes.skeleton(self.nodes, self.links, self.anchors - {anchor})
        uses = {**self.nodes["1.4"]["uses"], "1.2": ("theorem.1.4", "theorem.1.3")}
        with self.assertRaisesRegex(ValueError, "wrong citation target"):
            routes.skeleton(self.alter("1.4", uses=uses), self.links, self.anchors)
        for entry in self.links:
            if entry["role"] == "apply":
                with self.assertRaisesRegex(ValueError, "Incomplete final applications"):
                    routes.skeleton(self.nodes, [r for r in self.links if r != entry], self.anchors)


if __name__ == "__main__":
    unittest.main()
