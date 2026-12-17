"""Check the split against the recorded mathematical text, including delayed proofs."""
import re

if __package__:
    from .editing import INTERNAL, spell
    from .manuscripts import ENV, NAMES, ROOT, TEX_HEADER, main_inputs, papers, require
    from .dependencies import closure, main_graph, read_graph
else:
    from editing import INTERNAL, spell
    from manuscripts import ENV, NAMES, ROOT, TEX_HEADER, main_inputs, papers, require
    from dependencies import closure, main_graph, read_graph


def blocks(text):
    return [(item[1], item[2].strip()) for item in ENV.finditer(text)]


DISPLAY = re.compile(r"\\\[.*?\\\]|\\begin\{((?:equation|align)\*?)\}.*?\\end\{\1\}", re.S)


def displays(text):
    return [m[0] for m in DISPLAY.finditer(text)]


def companion_reference(key):
    text = (ROOT / "Review" / (NAMES[key]+".tex")).read_text()
    if key == "S":
        # The old S explicitly defined bare Mov as the closed cone. The
        # only change inside formulae of its proofs is the bar under int.
        require(r"$\Mov$ for the \emph{closed} movable cone" in text
                and r"\Mov^e=\Mov\cap\Eff" in text, "Check the original convention in S")
        text, count = re.subn(r"\\operatorname\{int\}\\Mov(?=\([XY]\))",
                              r"\\operatorname{int}\\overline{\\Mov}", text)
        require(count == 5, "Check the five interiors in the specialization article")
    return text


def check_displays(edition, printed, old, real):
    """Include displays outside statements and proofs. Account for each relocation."""
    main = printed["main"].paper.body
    intro, sections = main.split(r"\tableofcontents")
    actions = displays(edition["R"])[0]
    require(r"$\Mov(X)$ the closed movable cone" in edition["R"], "Check the original convention in R")
    repeated = re.sub(r"\\(Aut|PsAut|Eff)\b",r"\\operatorname{\1}",actions)
    repeated = repeated.replace(r"\Mov", r"\overline{\operatorname{Mov}}")
    front = displays(blocks(intro)[0][1])[0]
    require("".join(repeated.split()) == "".join(front.split()),
            "The three actions must agree with the introduction and the reduction")
    require(old.count(actions) == old.count(real) == 1, "Check the two transferred passages")
    original = displays(old.replace(actions, "").replace(real, ""))
    require(original == displays(sections), "A display in Sections 1–26 changed")
    for key in ("S", "Q"):
        raw = companion_reference(key)
        require(displays(raw + (real if key=="Q" else "")) == displays(printed[key].paper.body),
                (key, "Unexpected change in a displayed formula"))
    print(f"Matched {len(original)} displays in Sections 1–26, the actions in A and the displays in S and Q.")


def check_jet_citation(prior):
    # Only the citation changes, in the proof immediately following Lemma 2.4.
    pos = next(i for i,(_,text) in enumerate(prior) if r"\label{flat:lem:jets}" in text)
    kind, proof = prior[pos+1]
    old = r"Following \cite[\S4]{OAI} and \cite[p.~37]{ConeResearch},"
    new = r"Following \cite[\S4, Lemmas~4.4--4.6]{OAI},"
    require(prior[pos][0] == "lemma" and kind == "proof" and proof.count(old)==1,
            "Unexpected source for the moving-kernel argument")
    prior[pos+1] = (kind, proof.replace(old, new))


def check_sources(complete):
    """Keep the source register and the recorded downstream uses in sync."""
    register = (ROOT / "Papers" / "Sources.md").read_text(encoding="utf-8")
    for key in INTERNAL:
        require(register.count("`"+key+"`")==1, ("Missing or duplicate source attribution",key))
    uses = {k for k,inputs in complete.items() if "2.4" in inputs}
    report = (ROOT / "Papers" / "README.md").read_text(encoding="utf-8")
    table = report.partition("| Passage or result | Use checked against the revised text |")[2]
    recorded = set(re.findall(r"^\| `?([A-Za-z0-9][A-Za-z0-9.-]*)`? \| ",table.split("\n\n")[0],re.M))
    require(uses == recorded, ("Revisit the uses of Lemma 2.4 in Papers/README.md",uses ^ recorded))


def restore_locators(text):
    """Use the old note's locators for a literal comparison with its proof blocks."""
    originals = {
        "Lemma~26.5": "Lemma~5", "Lemma~26.6": "Lemma~6",
        r"\S26.2": r"\S2", "Proposition~26.10": "Proposition~10",
        "Proposition~26.11": "Proposition~11",
    }
    for new, old in originals.items():
        text = text.replace(r"\cite[" + new + "]{MK}", r"\cite[" + old + "]{Red}")
    return text


def compare_blocks(key, old, new):
    require(len(old) == len(new), (key, "changed block count", len(old), len(new)))
    for i, (before, after) in enumerate(zip(old, new), 1):
        require(before == after, (key, "unexpected change in block", i, before[1][:55]))
    statements = sum(kind != "proof" for kind, _ in old)
    print(f"{key} · matched {statements} statements and {len(old)-statements} proof blocks.")


def compare(printed):
    """Account explicitly for the narrower 25.7 and 25.8 and the new final theorem."""
    edition = main_inputs()
    old = "\n".join([edition["chapters/"+stem] for _,_,stem in TEX_HEADER.findall(edition["order"])]
                    + [edition["R"]])
    old = re.sub(r"Chapter(s?)(?=~\\ref\{ch:)", r"Section\1", old)
    old = re.sub(r"\bchapter\b", "section", old)
    prior = [(kind,spell(text)) for kind,text in blocks(old)]
    check_jet_citation(prior)
    new = blocks(printed["main"].paper.body)
    first, last = new[0], new[-1]
    require(first[0] == "theorem" and first[1].startswith(r"\label{main:theorem}"), "New theorem misplaced")
    require(last[0] == "proof" and last[1].startswith(r"[Proof of Theorem~\ref{main:theorem}]"), "Last proof")
    labels = printed["main"].labels
    refs = {labels[k][0] for k in re.findall(r"\\ref\{([^}]+)\}", last[1])}
    require(refs == {"A", "25.7", "26.1"}, ("Unexpected final application", refs))
    pos = next(i for i,entry in enumerate(prior) if r"\label{dominant:th:threefold}" in entry[1])
    require([a for a,b in prior[pos:pos+4]] == ["theorem","proof","corollary","proof"], "End of section 25")
    full, marker, tail = prior[pos][1].partition(" The log canonical models of klt pairs")
    require(marker and r"\cite[Question~1.5]{arXiv-2609.03305}" in tail, "Missing target assertion")
    prior[pos] = ("theorem", full)
    smooth, marker, real = prior[pos+1][1].partition(r"\paragraph{Real boundaries.}")
    require(marker and real.strip(), "Missing argument for real boundaries")
    raw_real = blocks(old)[pos+1][1].partition(r"\paragraph{Real boundaries.}")[2]
    check_displays(edition, printed, old, raw_real)
    prior[pos+1] = ("proof", smooth.strip())
    before = "and the preceding argument for targets finish the proof."
    after = "now gives the cone assertions."
    require(prior[pos+3][1].endswith(before), "Unrecognized ending of 25.8")
    prior[pos+3] = ("proof", prior[pos+3][1].removesuffix(before) + after)
    compare_blocks("main", prior, new[1:-1])

    for key in ("S", "Q"):
        raw = companion_reference(key)
        prior = [(kind,spell(text)) for kind,text in blocks(raw)]
        compare_blocks(key, prior, blocks(restore_locators(printed[key].paper.body)))
    moved = real.strip().replace(r"Section~\ref{core:sec:hull}", r"\cite[Section~1.6]{MK}")
    require(printed["Q"].paper.body.endswith(moved) and printed["Q"].paper.body.count(moved)==1,
            "The argument from 25.7 must occur exactly once at the end of Q")

    graph = main_graph(printed["main"].claims())
    upstream = closure(graph)
    complete = closure(read_graph())
    check_sources(complete)
    require(not ({"25.7","R.1","R.2","Pairs-R"} & complete["S.2"]), "Check independence of specialization")
    require(not ({"25.7","R.1","Pairs-R"} & complete["Q.1"]), "Check unconditional part of Q")
    require("R.10" in complete["Q.2"] and "25.7" not in complete["Q.2"], "Check conditional Q")
    print(f"Main graph · {len(graph)} results, {sum(map(len, graph.values()))} links. "
          f"Theorem A uses {len(upstream['A'])} numbered prerequisites, "
          f"{len(complete['Pairs-R'])} including passages.")
    print("Theorem A uses 25.7 and 26.1. The argument for real boundaries is in Q only.")


if __name__ == "__main__":
    from check import Printing
    compare({k:Printing(p) for k,p in papers().items()})
