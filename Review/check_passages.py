"""Audit unnumbered arguments and list every explicit citation in the draft.

The input is the same generated TeX as the edition reader.  Passages.tsv
records a mathematical reading, including which mentions are directions to
the reader.  No parsing of prose can verify that reading.
"""
import argparse
import csv
from pathlib import Path
import re
import sys
from collections import Counter, defaultdict
from itertools import chain

import check_routes as routes
import edition as ed


BOOK = Path(__file__).with_name("Passages.tsv")
# Only headings and layout, never math or prose. A heading with an explicit
# reference is retained. Ignore leading declarations from each chapter.
LAYOUT = re.compile(
    r"^\s*\\(?:newcommand|renewcommand|providecommand|label|Needspace|"
    r"section|subsection|chapter)\b(?![^\n]*\\(?:cite|(?:eq)?ref)\{)[^\n]*$", re.M)


def table(path=BOOK):
    with path.open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    positions = defaultdict(list)
    seen = set()
    for row in rows:
        ed.check(None not in row and None not in row.values(), ("Ragged row", row))
        name = row["name"]
        ed.check(re.fullmatch("[A-Z][a-zA-Z]+", name) and name not in seen, row)
        ed.check(row["kind"] in ("argument", "guide", "observation"), row)
        ed.check(bool(row["description"].strip()), row)
        seen.add(name)
        positions[row["before"]].append(row)
    return positions


def divide(text, records):
    """Subdivide only at reviewed literal markers within a single gap."""
    ed.check(records and not records[0]["start"], ("First passage needs no marker", records))
    cuts = [0]
    for row in records[1:]:
        loc = row["start"]
        ed.check(loc and text.count(loc) == 1, ("Missing or ambiguous marker", row))
        cuts.append(text.index(loc))
    for row, lo, hi in zip(records, cuts, cuts[1:] + [len(text)]):
        ed.check(hi > lo and LAYOUT.sub("", text[lo:hi]).strip(), ("Empty passage", row))
        yield row, lo, hi


def sections(sources, spans, catalog):
    """Yield every passage, statement and proof with its location and owners."""
    used = set()
    for ch, stem, tex in sources:
        end = 0
        file = "chapters/" + stem if ch.isdigit() and ch != "0" else stem
        # source_chapters removes the heading and label of the opening route.
        full = ed.tex(file)
        ed.check(full.endswith(tex), ("Unrecognized preprocessing", file))
        offset = full.count("\n") - tex.count("\n")
        for i, m in enumerate(chain(ed.ENV.finditer(tex), (None,)), 1):
            stop = m.start() if m else len(tex)
            if m:
                block, owners = spans[ch, i]
            if LAYOUT.sub("", tex[end:stop]).strip():
                if not m:
                    key = ch + ".end"
                elif ch == "0":
                    key = "0.start"
                else:
                    key = ("p" if m[1] == "proof" else "") + "+".join(owners)
                ed.check(key in catalog and key not in used, ("Unregistered passage", key))
                used.add(key)
                for row, lo, hi in divide(tex[end:stop], catalog[key]):
                    a = end + lo
                    body = tex[a:end + hi]
                    line = offset + 1 + tex.count("\n", 0, a)
                    yield file, line, body, [row["name"]], row["name"], row
            if m:
                line = offset + 1 + tex.count("\n", 0, m.start())
                if not owners:
                    ed.check(ch == "0" and m[1] == "proof", ("Missing owner", file, line))
                    owners = ["Pairs-R"]
                if owners == ["Q.1", "Q.2"]:
                    # In their common proof only the finite-fundamental-group case
                    # assumes the smooth conjecture. The two flanking passages are shared.
                    cut = m[0].index(r"Otherwise $\pi_1(X)$")
                    resume = m[0].index(r"By \cite[Theorem~1.4]", cut)
                    for a, z, keys in [(0, cut, owners), (cut, resume, ["Q.2"]),
                                       (resume, len(m[0]), owners)]:
                        yield file, line + m[0].count("\n", 0, a), m[0][a:z], keys, block, None
                else:
                    yield file, line, m[0], owners, block, None
                end = m.end()
    ed.check(set(catalog) == used, ("Stale positions", sorted(set(catalog) - used)))


def tokens(row, key):
    result = row[key].split()
    ed.check(len(result) == len(set(result)), ("Duplicate", key, row))
    return result


def annotations():
    result = {}
    with BOOK.with_name("ReferenceRoles.tsv").open(encoding="utf-8") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            key = row["owner"], row["label"]
            ed.check(key not in result and None not in row and all(row.values()), row)
            ed.check(int(row["count"]) > 0, row)
            result[key] = row
    return result


def implicit():
    with BOOK.with_name("Uses.tsv").open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    keys = {(row["owner"], row["input"]) for row in rows}
    ed.check(len(keys) == len(rows) and all(all(r.values()) and None not in r for r in rows),
             "Duplicate or incomplete implicit uses")
    return rows


def check_locations(sources, headings, blocks, uses):
    """Match implicit uses to printed sections, including delayed proofs."""
    by_line, places = {}, defaultdict(set)
    for ch, stem, _ in sources:
        name = "chapters/" + stem if ch.isdigit() and ch != "0" else stem
        lines = ed.tex(name).splitlines()
        numbers = [num for kind, num, *_ in headings[ch] if kind == "section" and num]
        starts = [i for i, line in enumerate(lines, 1) if re.match(r"^\s*\\section\{", line)]
        ed.check(len(starts) == len(numbers), ("Section count differs from contents", name))
        changes = dict(zip(starts, numbers))
        section = ""
        for i in range(1, len(lines) + 1):
            section = changes.get(i, section)
            by_line[name, i] = section, ch

    for name, line, text, owners, loc, _ in blocks:
        for i, part in enumerate(text.splitlines(), line):
            if not LAYOUT.sub("", part).strip():
                continue
            section, ch = by_line[name, i]
            for key in owners:
                at = {"Chapter " + ch}
                if section:
                    at.add("§" + section)
                places[key].update(at)
                if loc == "theorem." + key:
                    places["Text-" + key].update(at)

    for row in uses:
        key, premise, where = row["owner"], row["input"], row["where"]
        allowed = places[key].copy()
        # For a proof spread over prose the use can occur in the direct
        # premise supplying that part of the conclusion, e.g. 5.7 for 5.1.
        if key in routes.PROSE:
            chapter = "§" + key.split(".")[0] + "."
            allowed.update(x for x in places[premise] if x.startswith(chapter))
        span = re.fullmatch(r"(§\w+\.)(\d+)–(\d+)", where)
        if span:
            first, last = int(span[2]), int(span[3])
            ed.check(0 < first < last and last - first + 1 <= len(allowed), ("Invalid section range", row))
            requested = {span[1] + str(i) for i in range(first, last + 1)}
        else:
            requested = {where}
        ed.check(requested <= allowed, ("Misplaced implicit use", row, sorted(allowed)))


def inventory(blocks, labels, bib, nodes, graph, uses):
    refs, cites = [], []
    named = set(graph)
    roles, hits = annotations(), Counter()
    owners_of = {lab: owners for _, _, body, owners, _, _ in blocks
                 for lab in ed.LABEL.findall(body)}
    statements = {loc[8:]: (file, line, body) for file, line, body, _, loc, _ in blocks
                  if loc.startswith("theorem.")}
    for row in roles.values():
        for key in row["targets"].split():
            if not key.startswith("Text-") or key in graph:
                continue
            number = key[5:]
            file, line, _ = statements[number]
            nodes[key] = dict(title="Formulation only of " + number, kind="formulation",
                              loc=f"{file}.tex:{line}", page=nodes[number]["page"])
            graph[key] = {}
            graph[number][key] = ("formulation", "theorem." + number, key)

    for file, line, body, owners, loc, row in blocks:
        visible = len(body) - len(body.lstrip())
        address = f"{file}.tex:{line + body.count(chr(10), 0, visible)}"
        if row:
            ed.check(loc not in graph and set(tokens(row, "used_by")) <= named, row)
            nodes[loc] = dict(title=row["description"], kind=row["kind"], loc=address)
            graph[loc] = {k: ("passage", loc, k) for k in tokens(row, "inputs")}
            for k in tokens(row, "used_by"):
                graph[k][loc] = ("passage", k, loc)
        elif loc.startswith("theorem."):
            for owner in owners:
                nodes[owner].update(kind="numbered", loc=address)
        guides = set(tokens(row, "mentions")) if row else set()
        seen = set()
        heading = re.match(r"\\begin\{proof\}\[[^\]]*\]", body)
        for m in ed.REF.finditer(body):
            lab = m[2]
            num, page, anchor = labels[lab]
            cat = anchor.split(".")[0]
            targets = []
            tag = num if cat == "theorem" else "@" + lab
            custom = {(o, lab) for o in owners if (o, lab) in roles}
            if heading and m.start() < heading.end():
                ed.check(cat == "theorem" and num in owners, ("Incorrect proof heading", loc, lab))
                cat = "heading"
            elif tag in guides:
                ed.check(not custom, (loc, "Conflicting classification", lab))
                cat = "mention"
                seen.add(tag)
            elif custom:
                ed.check(len(custom) == len(owners), ("Shared use needs all owners", loc, lab))
                hits.update(custom)
                value, = {roles[x]["targets"] for x in custom}
                if value in ("local", "mention"):
                    cat = value
                else:
                    targets = value.split()
                    if cat in ("theorem", "equation"):
                        ed.check(len(targets) == 1 and targets[0].startswith("Text-")
                                 and targets[0][5:] in owners_of[lab], ("Not the statement", loc, lab))
                        ed.check(lab in ed.LABEL.findall(statements[targets[0][5:]][2]),
                                 ("Not a statement label", lab))
                        cat = "formulation"
                    else:
                        cat = "section-use"
            elif cat == "theorem":
                ed.check(num not in owners, ("Self-reference outside proof heading", file, line, lab))
                targets = [num]
                cat = "input"
            elif cat == "equation":
                targets = [k for k in owners_of[lab] if k not in owners]
                if not targets:
                    cat = "local"
            else:
                raise ValueError((loc, owners, "Classify section reference", lab))
            for key in owners:
                for target in targets:
                    graph[key].setdefault(target, (cat, loc, lab))
            refs.append((file + ".tex", line + body.count("\n", 0, m.start()),
                         loc, " ".join(owners), cat, lab, num, page, anchor, " ".join(targets)))
        ed.check(seen == guides, ("Unmatched mention", loc, sorted(guides - seen)))
        for m in ed.CITE.finditer(body):
            for key in m[2].split(","):
                key = key.strip()
                cites.append((file + ".tex", line + body.count("\n", 0, m.start()),
                              loc, " ".join(owners), key, bib[key], m[1] or ""))
    expected = Counter({key: int(row["count"]) for key, row in roles.items()})
    ed.check(hits == expected, ("Stale reference roles", hits - expected, expected - hits))
    for row in uses:
        key, premise = row["owner"], row["input"]
        ed.check(key in graph and premise in graph and premise not in graph[key], ("Check implicit use", row))
        graph[key][premise] = ("implicit", row["where"], premise)
    return refs, cites


def pinned(graph):
    return "".join(k + "\t" + (" ".join(sorted(graph[k])) or "-") + "\n" for k in sorted(graph))


def check_pin(graph):
    pin = BOOK.with_name("Direct.tsv")
    ed.check(pin.exists() and pin.read_text() == pinned(graph),
             "Unreviewed dependency change. Inspect check_passages.py --propose against Review/Direct.tsv")


def cross_check(graph, nodes, prior, links):
    consumed = {x for deps in graph.values() for x in deps}
    for key in graph.keys() - prior.keys():
        ed.check((key in consumed) == (nodes[key]["kind"] in ("argument", "formulation")),
                 (key, "Check passage role and consumers"))
    for key, text in routes.PROSE.items():
        ed.check(text in graph[key], (key, "Missing conclusion in prose"))
    for item in links:
        if item["role"] == "via":
            ed.check(item["second"] in prior[item["first"]], ("Missing editorial route", item))
    routes.boundaries(prior)


def audit(catalog=None, *, propose=False):
    nodes, links, anchors = routes.edition_inputs()
    graph = routes.skeleton(nodes, links, anchors)
    named = set(graph)
    labels, bib, headings = ed.anchors()
    sources = list(ed.source_chapters())
    _, spans = ed.ordered_results(sources, labels)
    blocks = list(sections(sources, spans, table() if catalog is None else catalog))
    uses = implicit()
    check_locations(sources, headings, blocks, uses)
    refs, cites = inventory(blocks, labels, bib, nodes, graph, uses)
    # Count independently of the passage boundaries and the edition reader's patterns.
    commands = Counter(cmd for _, _, t in sources
                       for cmd in re.findall(r"\\[a-zA-Z]*(?:ref|cite)[a-zA-Z]*\b", t))
    found = Counter({r"\cite": sum(len(ed.CITE.findall(t)) for _, _, t in sources)})
    found.update(r"\eqref" if eq else r"\ref" for _, _, t in sources for eq, _ in ed.REF.findall(t))
    ed.check(found == commands, ("Unknown or unparsed command", commands - found))
    ed.check(len(refs) == found[r"\ref"] + found[r"\eqref"], "Reference loss")
    expected = Counter(k.strip() for _, _, t in sources for _, ids in ed.CITE.findall(t)
                       for k in ids.split(","))
    ed.check(Counter(x[4] for x in cites) == expected, "Citation loss")
    ed.check(expected.keys() == bib.keys(), ("Unused references", sorted(bib.keys() - expected.keys())))
    order = routes.ordered(graph)
    upstream = routes.closure(graph, order)
    _, _, prior = routes.projection(graph, named, upstream)
    cross_check(graph, nodes, prior, links)
    if not propose:
        check_pin(graph)
    return nodes, graph, order, upstream, refs, cites, prior


def report(nodes, graph, order, upstream, *, needs=None, seeds=None):
    """Select an input closure, or the union of downstream closures, including the seeds."""
    yield "key", "kind", "source", "page", "direct_inputs", "description"
    for key in order:
        if needs is not None and key != needs and key not in upstream[needs]:
            continue
        if seeds is not None and key not in seeds and not seeds.intersection(upstream[key]):
            continue
        node = nodes.get(key, {})
        yield (key, node.get("kind", "application"), node.get("loc", "route.tex"),
               node.get("page", ""), " ".join(graph[key]),
               node.get("title", "Application in the opening route"))


def citing(cites, source):
    return {owner for r in cites if r[4] == source for owner in r[3].split()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--order", action="store_true", help="inputs first")
    output.add_argument("--needs", metavar="KEY", help="prerequisites of KEY, then KEY")
    output.add_argument("--impact", metavar="KEY", help="KEY and every recorded dependent")
    output.add_argument("--references", action="store_true", help="all internal reference sites")
    output.add_argument("--citations", action="store_true", help="one row per cited key per site")
    output.add_argument("--source", metavar="BIBKEY", help="citing passages and their dependents")
    output.add_argument("--propose", action="store_true", help="propose a direct adjacency list for review")
    args = parser.parse_args()
    nodes, graph, order, upstream, refs, cites, prior = audit(propose=args.propose)
    if args.propose:
        sys.stdout.write(pinned(graph))
        return
    key = args.impact if args.impact is not None else args.needs
    if key is not None and key not in graph:
        parser.error("Unknown key: " + key)
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    if args.references:
        writer.writerow(("file", "line", "block", "owners", "role", "label", "number",
                         "page", "anchor", "target_owners"))
        writer.writerows(refs)
    elif args.citations:
        writer.writerow(("file", "line", "block", "owners", "bibkey", "number", "locator"))
        writer.writerows(cites)
    elif args.order or key is not None or args.source is not None:
        seeds = {args.impact} if args.impact is not None else None
        if args.source is not None:
            seeds = citing(cites, args.source)
            if not seeds:
                parser.error("Uncited key: " + args.source)
        writer.writerows(report(nodes, graph, order, upstream, needs=args.needs, seeds=seeds))
    else:
        counts = Counter(node["kind"] for node in nodes.values())
        print(f"{counts['formulation']} formulations, {len(graph) - len(prior) - counts['formulation']} passages ({counts['argument']} used, "
              f"{counts['guide']} guides, {counts['observation']} separate observations), "
              f"{counts['numbered']} numbered results and {len(graph) - len(nodes)} applications.")
        print(f"{len(order)} nodes and {sum(map(len, graph.values()))} edges. No recorded cycle. "
              "The numbered dependencies agree in both maps.")
        print(f"{len(refs)} internal references, {len(cites)} citations to "
              f"{len(set(r[4] for r in cites))} bibliography entries.")
        print("This checks attribution and reachability. It cannot verify the arguments or external results.")


if __name__ == "__main__":
    main()
