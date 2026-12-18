"""Read exactly the main article compiled by Papers/build.py, including its proof anchors."""
import re
import sys
from collections import defaultdict

from edition import ROOT, Chapter, check, ordered_results, rows
sys.path.insert(0, str(ROOT))
from Papers.check import Printing
from Papers.manuscripts import (BUILD, NAMES, PART, REPOSITORY, REVIEW_TITLE, ROMAN,
                                TITLES, papers, review_text)
from Papers.dependencies import main_graph, number

PDF = BUILD / "main" / (NAMES["main"] + ".pdf")
HTML = PDF.with_name("Proof.html")
START = re.compile(r"^\\section\{(.+)\}\\label\{ch:([^}]+)\}$",re.M)


def parts(article):
    intro, rest = article.body.split(r"\tableofcontents")
    text = intro.split(r"\section*{Introduction}\label{ch:route}",1)[1].split(r"\endgroup",1)[0]
    intro = (r"\textbf{Abstract.} " + article.abstract + "\n\n"
             + r"\section*{Introduction}" + "\n" + text.strip())
    check(tuple(n for _,n in PART.findall(rest)) == ROMAN, "Unexpected parts")
    rest = PART.sub("",rest)
    starts = list(START.finditer(rest))
    check(len(starts)==26, "Expected 26 sections")
    notation = rest[:starts[0].start()].split(r"\begingroup",1)[1]
    sources = [("0","intro",intro)]
    for i,m in enumerate(starts):
        end = starts[i+1].start() if i+1<len(starts) else len(rest)
        body = rest[m.end():end].strip()
        if i == 24:
            check(body.endswith(r"\endgroup"), "Unclosed notation group")
            body = body.removesuffix(r"\endgroup").strip()
        check(body.startswith(r"\begingroup") and body.endswith(r"\par\endgroup"), m[1])
        body = body.removeprefix(r"\begingroup").removesuffix(r"\par\endgroup").strip()
        # The shared HTML renderer calls these heading depths section and subsection.
        body = re.sub(r"\\sub((?:sub)?section)(?=\*?\{)", r"\\\1", body)
        sources.append((str(i+1),m[2],body))
    return sources, notation


def content_headings(printing):
    heads = defaultdict(list)
    for kind,num,title,page,dest in printing.heads:
        if kind == "section":
            ch = num or {"Introduction": "0", REVIEW_TITLE: "review", "References": "bib"}[title]
            if ch=="0":
                title, dest = TITLES["main"][0], "route"
            heads[ch].append(("chapter",ch,title,page,dest))
        elif kind in ("subsection","subsubsection") and num:
            check(num.split(".")[0]==ch, ("Heading outside section",num))
            heads[ch].append((kind[3:],num,title,page,dest))
        elif kind == "paragraph":
            heads[ch].append((kind,num,title,page,dest))
    check(list(heads)==[str(i) for i in range(27)]+["review","bib"], "Unexpected article order")
    return heads


def guide_links(nodes):
    for item in rows("reading.tsv"):
        pair = [number(item[key]) for key in ("first","second")]
        if any(n[0] in "SQ" for n in pair) or item["role"]=="apply":
            continue
        check(set(pair) <= nodes.keys(),item)
        item["first"],item["second"] = pair
        check(item["anchor"].startswith(("section.","subsection.")), item)
        item["anchor"] = "sub" + item["anchor"]
        item["note"] = item["note"].replace("The chapter", "The section")
        if pair == ["19.1","19.4"]:
            item["note"] = ("Coordinates on the open interval precede Lemma 19.3. "
                            "Proposition 19.4 then rules out a fixed orbit.")
        yield item


def read_paper():
    edition = Printing(papers()["main"])
    edition.check()
    labels = dict(edition.labels)
    labels["ch:route"] = ("",1,"route")
    headings = content_headings(edition)
    sources, notation = parts(edition.paper)
    nodes, blocks = ordered_results(sources, labels)
    titles = {number(r["number"]):(r["label"],r["title"]) for r in rows("results.tsv")
              if r["number"][0] not in "SQ"}
    titles["A"] = ("main:theorem", "The cone conjecture for threefold pairs")
    check(titles.keys() == nodes.keys(), ("Result list differs",titles.keys() ^ nodes.keys()))
    # The printed serials count proofs only. Use these exact destinations throughout the reader.
    serials = {d:"proof."+str(i) for i,d in enumerate(
        (d for d,_ in blocks.values() if d.startswith("proof.")),1)}
    check(set(serials.values()) == {k for k in edition.dest if k.startswith("proof.")}, "Proof anchor count")
    for key,(block,owners) in list(blocks.items()):
        blocks[key] = (serials.get(block,block),owners)
    graph = main_graph(nodes)
    for n,node in nodes.items():
        key,title = titles[n]
        check(node["key"] == key, ("Title belongs to another result", n, key))
        node["title"] = title
        node["inputs"] = graph[n]
        if "start" in node:
            node["start"] = "sub"+node["start"]
        node["proofs"] = [serials[dest] for dest in node["proofs"]]
        for pair in node["uses"].values():
            pair[0] = serials.get(pair[0],pair[0])
    check(set(nodes["A"]["uses"]) == set(graph["A"]), "Check the proof of Theorem A")
    link = r"\href{" + REPOSITORY + "}{GitHub repository}"
    map_link = r"\href{\#map/A}{interactive map}"
    sources.append(("review", "disclosure",
                    review_text("main", link, map_link) + "\n\n" + edition.paper.author_note))
    sources.append(("bib","references",edition.paper.bib))
    chapters = {ch:Chapter(ch,text,labels,edition.bib,headings[ch],nodes,blocks,
                           notation=notation if ch!="26" else "").data() for ch,_,text in sources}
    starts = {p["first"]:p for p in edition.parts}
    current = None
    for ch,chapter in chapters.items():
        current = starts.get(ch,current)
        if current and ch.isdecimal():
            chapter["part"] = current
    return edition,chapters,nodes,list(guide_links(nodes))
