"""Check internal proof routes against the current typeset volume (Python 3.9+).

Run after Complete/build.py. Edges point from a claim to an input. The check
orders recorded uses and identifies results to revisit when an input changes.
It cannot decide whether a proof or a cited external theorem applies.
"""
import argparse
import csv
from graphlib import CycleError, TopologicalSorter
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Website"))
from edition import check, read_edition, rows


# A conditional reduction and the smooth theorem are joint premises of its
# application. Neither is a premise of the other.
APPLICATIONS = {
    ("25.7", "R.1"): "Pairs-R",
    ("25.7", "S.3"): "Pairs-S",
    ("25.7", "Q.2"): "Targets-Q",
}


def ordered(graph):
    """Resolve ties in manuscript order, also on Python versions before 3.14."""
    sorter = TopologicalSorter()
    for key, needs in graph.items():
        check(needs.keys() <= graph.keys(), (key, "unknown input", needs.keys() - graph.keys()))
        sorter.add(key, *needs)
    try:
        sorter.prepare()
    except CycleError as err:
        raise ValueError("Circular references: " + " -> ".join(err.args[1])) from err
    index = {k: i for i, k in enumerate(graph)}
    order = []
    while sorter.is_active():
        ready = sorted(sorter.get_ready(), key=index.get)
        order.extend(ready)
        sorter.done(*ready)
    return order


# The original edition also has proofs spread over sections without a proof
# environment. Require a named final argument for each such result.
PROSE = {
    "1.1": "CoreConclusion", "5.1": "AnalyticConclusion", "11.1": "DensityConclusion",
    "11.2": "EntropyConclusion", "12.3": "CapacityConclusion", "19.1": "CylinderConclusion",
    "23.1": "FluxConclusion",
}


def skeleton(nodes, links, anchors):
    graph = {key: {} for key in nodes}
    for key, node in nodes.items():
        check(bool(node["proofs"]) or key in PROSE, (key, "no attributed proof"))
        locs = {"theorem." + key, *node["proofs"]}
        if key in PROSE:
            locs.add(node["start"])
        check(locs <= anchors, (key, "missing statement or proof", sorted(locs - anchors)))
        for other, (source, dest) in node["uses"].items():
            check(source in locs and dest in anchors, (key, other, "misplaced citation", source, dest))
            check(dest == "theorem." + other or dest.startswith("equation."),
                  (key, other, "wrong citation target", dest))
    seen = set()
    for item in links:
        a, b, loc, role = (item[k] for k in ("first", "second", "anchor", "role"))
        pair = frozenset((a, b))
        check(len(pair) == 2 and pair <= nodes.keys() and pair not in seen, item)
        check(loc in anchors and item["note"].strip(), item)
        check(b not in nodes[a]["uses"] and a not in nodes[b]["uses"], ("Already cited", item))
        seen.add(pair)
        if role == "uses":
            graph[a][b] = (role, loc, "theorem." + b)
        elif role == "apply":
            name = APPLICATIONS.get((a, b))
            check(name and name not in graph and loc == "route", item)
            graph[name] = {k: (role, loc, "theorem." + k) for k in (a, b)}
        else:
            check(role in ("via", "guide"), ("Unknown reading link", item))
    check(set(graph) - nodes.keys() == set(APPLICATIONS.values()), "Incomplete final applications")
    return graph


def projection(graph, keys, upstream):
    # Contract only the interior, unnumbered vertices on each path.
    result = {}
    for k in graph:
        if k not in keys:
            continue
        result[k] = {p: edge for p, edge in graph[k].items() if p in keys}
        todo = [p for p in graph[k] if p not in keys]
        seen = set()
        while todo:
            p = todo.pop()
            if p in seen:
                continue
            seen.add(p)
            for q in graph[p]:
                if q in keys:
                    result[k].setdefault(q, ("via", p, "theorem." + q))
                else:
                    todo.append(q)
    order = ordered(result)
    prior = closure(result, order)
    for k in keys:
        check(prior[k] == (upstream[k] & keys), ("Projection mismatch", k))
    return result, order, prior


def closure(graph, order):
    upstream = {}
    for key in order:
        upstream[key] = set(graph[key])
        for premise in graph[key]:
            upstream[key].update(upstream[premise])
        check(key not in upstream[key], ("Self-dependence", key))
    return upstream


def boundaries(upstream):
    # Changes to either side merit review, even when the new graph is acyclic.
    def expect(key, needed, excluded):
        must, avoid = set(needed.split()), set(excluded.split())
        check((must | avoid) <= upstream.keys(), ("Unknown result in route test", key))
        check(must <= upstream[key], (key, "missing", sorted(must - upstream[key])))
        check(not avoid & upstream[key], (key, "unexpected", sorted(avoid & upstream[key])))

    expect("1.1", "1.2 1.3 1.4", "2.10 3.2 8.3 25.6 25.7")
    expect("5.1", "5.5 5.6 5.7 5.8 5.9", "7.1")
    expect("7.1", "5.1 6.3 7.4 7.10 7.19 7.20", "8.1")
    expect("9.9", "9.7 9.8", "9.1 9.2")
    expect("11.1", "9.3 11.3 11.4", "11.2 13.5 14.1")
    expect("11.2", "9.3 11.3 11.4", "11.1 13.5 14.1")
    expect("14.1", "11.2 13.5 14.2", "16.1")
    expect("14.2", "14.4 14.9", "14.1")
    expect("16.2", "10.2", "16.1")
    expect("18.4", "18.2 18.3", "18.1")
    expect("24.2", "21.1 23.1", "25.7")
    expect("25.7", "1.1 2.10 3.2 7.19 8.3 20.6 24.2 25.6", "R.1 S.3 Q.2")
    expect("R.11", "R.10", "25.7 R.2 R.9 S.2")
    expect("Pairs-R", "25.7 R.1 R.2 R.5 R.6 R.7 R.8 R.9 R.10", "S.2")
    expect("S.10", "S.5 S.6 S.7 S.9", "S.1 S.2")
    expect("S.2", "S.4 S.5 S.6 S.7 S.11", "S.1 S.9 S.10 R.7 R.8 R.9")
    expect("Pairs-S", "25.7 S.3 R.5 R.6 R.10", "R.2 R.7 R.8 R.9")
    expect("Q.1", "Q.5 Q.7", "25.7 R.10")
    expect("Q.2", "Q.1 R.10", "25.7 R.9")
    expect("Targets-Q", "25.7 Q.2", "R.1 S.3")


def edition_inputs():
    chapters, nodes = read_edition()
    anchors = {ch["dest"] for ch in chapters.values()}
    for chapter in chapters.values():
        anchors.update(re.findall(r' id="([^"]+)"', chapter["html"]))
    return nodes, rows("reading.tsv"), anchors


def report(nodes, graph, order, upstream, *, edges=False, impact=None, needs=None):
    """Yield a TSV table with the requested result included in both query directions."""
    if edges:
        yield "result", "input", "role", "source_anchor", "target_anchor"
        for result in order:
            for other, link in graph[result].items():
                yield result, other, *link
        return
    yield "result", "page", "direct_inputs", "title"
    for result in order:
        if impact is not None and impact != result and impact not in upstream[result]:
            continue
        if needs is not None and needs != result and result not in upstream[needs]:
            continue
        node = nodes.get(result, {})
        yield (result, node.get("page", ""), " ".join(graph[result]),
               node.get("title", "Application in the opening route"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--order", action="store_true", help="prerequisites first, as TSV")
    output.add_argument("--edges", action="store_true", help="links and their locations, as TSV")
    output.add_argument("--impact", metavar="KEY", help="revisit KEY and its dependents, as TSV")
    output.add_argument("--needs", metavar="KEY", help="inputs to KEY, then KEY, as TSV")
    args = parser.parse_args()
    from check_passages import audit
    nodes, full, _, expanded, _, _, upstream = audit()
    graph, order, _ = projection(full, upstream.keys(), expanded)
    key = args.impact if args.impact is not None else args.needs
    if key is not None and key not in graph:
        parser.error("Unknown result or application: " + key)
    if args.edges or key is not None or args.order:
        writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
        writer.writerows(report(nodes, graph, order, upstream, edges=args.edges,
                                impact=args.impact, needs=args.needs))
    else:
        print(f"{len(graph) - len(APPLICATIONS)} numbered results and {len(APPLICATIONS)} applications, "
              f"{sum(map(len, graph.values()))} edges after projecting the full DAG.")
        for k in ("25.7", *APPLICATIONS.values()):
            print(f"{k}: {len(upstream[k])} recorded prerequisites")
        print("Structural checks only. Hypotheses and proof validity require mathematical review.")


if __name__ == "__main__":
    main()
