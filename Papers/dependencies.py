"""Map the recorded argument to the main article, with closure checked both ways."""
from graphlib import TopologicalSorter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


REGISTER = ROOT / "Review/Articles"


def read_graph(path=REGISTER / "Direct.tsv"):
    graph = {}
    for line in path.read_text().splitlines():
        node, direct = line.split("\t")
        if node in graph:
            raise ValueError("Duplicate audit entry " + node)
        graph[node] = [] if direct == "-" else direct.split()
        if not node or not direct or len(set(graph[node])) != len(graph[node]):
            raise ValueError("Invalid or repeated inputs for " + node)
    unknown = {k for needs in graph.values() for k in needs} - graph.keys()
    if unknown:
        raise ValueError(f"Missing premises: {unknown}")
    return graph


def closure(graph):
    result = {}
    for key in TopologicalSorter(graph).static_order():
        result[key] = set(graph[key])
        for child in graph[key]:
            result[key].update(result[child])
    return result


def number(key):
    if key == "Pairs-R":
        return "A"
    if key.startswith("R."):
        return "26." + key[2:]
    return key


def main_graph(results, graph=None):
    if graph is None:
        graph = read_graph()
    full = closure(graph)
    numbered = {key for key in graph if re.fullmatch(r"(?:\d+|[RSQ])\.\d+", key)}
    keys = {k for k in numbered if k[0] not in "SQ"} | {"Pairs-R"}
    mapping = {k:number(k) for k in keys}
    if len(mapping) != len(results) or set(mapping.values()) != set(results):
        raise ValueError("Mismatch between printed article and recorded statements")
    excluded = (numbered - keys) | {"Pairs-S", "Targets-Q", "TargetApplication", "SpecializationGuide"}
    if any(full[k] & excluded for k in keys):
        raise ValueError("A result in the main proof depends on a separated paper")
    rank = {n:i for i,n in enumerate(results)}
    reduced = {}
    for k,name in mapping.items():
        todo = list(graph[k])
        inputs, seen = set(), set()
        while todo:
            v = todo.pop()
            if v in seen:
                continue
            seen.add(v)
            if v in keys:
                inputs.add(mapping[v])
            else:
                todo.extend(graph[v])
        reduced[name] = sorted(inputs,key=rank.get)
    reduced = {n:reduced[n] for n in results}
    upstream = closure(reduced)
    for key,name in mapping.items():
        if upstream[name] != {mapping[x] for x in full[key] & keys}:
            raise ValueError("Changed dependency closure for " + name)
    if set(reduced["A"]) != {"25.7","26.1"}:
        raise ValueError("Check Theorem A against its two explicit inputs")
    return reduced


if __name__ == "__main__":
    from check import Printing
    from manuscripts import papers
    main = Printing(papers()["main"])
    graph = main_graph(main.claims())
    full = closure(read_graph())
    anc = closure(graph)
    print(f"Main article: {len(graph)} results, {sum(map(len,graph.values()))} projected edges")
    print(f"A uses {len(anc['A'])} numbered prerequisites, {len(full['Pairs-R'])} premises including passages.")
    print("Outside A:", sorted(set(graph)-anc["A"]-{"A"}))
