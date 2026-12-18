"""Ownership, dependencies and proof obligations of the three printed articles.

The registrations of the former volume are retained as historical input to
the edge comparison only. No compiled file or mathematical verdict from it
is needed. All intervals are rediscovered in current article TeX.
"""
import csv
import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from Papers.dependencies import REGISTER, closure, main_graph, number, read_graph
from Papers.manuscripts import BIB, CITE, ENV, require
from Papers.snapshot import current
import frontmatter

CITATION = re.compile(r"\\cite(?:\[([^\]]*)\])?\{([^{}]+)\}")
REFERENCE = re.compile(r"\\(eqref|ref)\{([^{}]+)\}")
LABEL = re.compile(r"\\label\{([^{}]+)\}")
MACRO = re.compile(r"^\s*\\(?:newcommand|renewcommand|providecommand|def|let|DeclareMathOperator|NewCommandCopy)\b")
LAYOUT = re.compile(r"^\\(?:(?:sub)*section|part|par\\endgroup|endgroup|begingroup|Needspace|"
                    r"newcommand|renewcommand|bookmarksetup|markboth|clearpage|tableofcontents|pdfbookmark)\b")
DISTRIBUTED = {"1.1":"CoreConclusion", "5.1":"AnalyticConclusion", "11.1":"DensityConclusion",
               "11.2":"EntropyConclusion", "12.3":"CapacityConclusion", "19.1":"CylinderConclusion",
               "23.1":"FluxConclusion"}
# The final local consequence in 10.3 uses the group action just proved.
# It is an input to later sections, not a premise of the action itself.
EMBEDDED = {
    "New-Hodge3": ("ThirdLattice", r"\paragraph{The third Hodge lattice.}", None),
    "New-ComponentLimit": ("10.3", "We record a local convergence consequence", r"\end{proof}"),
    "New-SecondCircle": ("24.2", "For $j=3$ we give a direct use", r"\smallskip\noindent"),
    "New-ScaleSelection": ("24.2", r"\paragraph{Retaining a prescribed set.}", r"\end{proof}"),
}


def digest(*items):
    raw = json.dumps(items, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(raw.encode()).hexdigest()


def table(name, root=REGISTER):
    with (root / (name + ".tsv")).open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            require(None not in row and None not in row.values(), ("Ragged row", name, row))
            yield row


def proposal(root=REGISTER):
    """Reconcile all direct edges, including transitive shortcuts and retirements."""
    prior = read_graph(HERE / "Direct.tsv")
    retired = {}
    for row in table("Retired", root):
        k = row["key"]
        require(k in prior and k not in retired and set(prior[k]) == set(row["former_inputs"].split())
                and row["reason"].strip(), ("Check retirement", k))
        retired[k] = row
    graph = {k:set(inputs) for k, inputs in prior.items() if k not in retired}
    for row in table("Supplement", root):
        a, b = row["input"], row["consumer"]
        require(a not in graph.setdefault(b, set()) and not {a,b} & retired.keys(), row)
        graph.setdefault(a,set())
        graph[b].add(a)
    for row in table("Changes", root):
        a,b = row["input"], row["consumer"]
        require(row["why"].strip(), ("Explain graph edit", row))
        if row["action"] == "add":
            require(a not in graph.setdefault(b, set()), row)
            graph.setdefault(a,set())
            graph[b].add(a)
        elif row["action"] == "drop":
            require(a in graph[b], row)
            graph[b].remove(a)
        elif row["action"] == "retire":
            require(a == "-" and b in graph and not any(b in deps for deps in graph.values()), row)
            del graph[b]
        elif row["action"] == "introduce":
            require(a == "-" and b not in graph, row)
            graph[b] = set()
        else:
            raise ValueError(("Unknown edge edit", row))
    require(all(s <= graph.keys() for s in graph.values()), "Unknown or retired premise")
    closure(graph)
    return {k:sorted(graph[k]) for k in sorted(graph)}


def checked_graph(root=REGISTER):
    graph = read_graph(root / 'Direct.tsv')
    want = proposal(root)
    require(graph == want, ("Review every changed direct edge against --propose",
                            [k for k in want.keys() | graph.keys() if want.get(k) != graph.get(k)]))
    return graph


def shown(paper, key):
    if paper == "main":
        return number(key)
    require(key.startswith(paper+"."), (paper,key))
    return key.split(".", 1)[1]


def partition(paper, text, labels, rows, *, legacy=False):
    """Require one ordered map, including delayed proofs and prose outside them."""
    lines = text.splitlines()
    first = lines.index(r"\begin{document}") + 1
    last, = [i for i,line in enumerate(lines) if line.startswith(r"\begin{thebibliography}")]
    require(lines.count(r"\begin{document}")==1, "Document boundary")
    # The old projection is used only to reproduce the frozen migration.
    # Never change the line numbers of the TeX used by the reference index.
    if legacy:
        context = lines[:first]
        bibliography = dict(BIB.findall(text))
        credits = 0
    else:
        front = frontmatter.split(text)
        first = front.body_start
        context = front.context.splitlines()
        bibliography = front.bibliography
        credits = front.credits
        require(not credits or paper == "main", ("Unexpected citation in author note", paper))
    require(len(bibliography) == text.count(r"\bibitem{") and
            all(BIB.fullmatch(line) for line in lines[last+1:lines.index(r"\end{thebibliography}")] if line.strip()),
            ("Unparsed bibliography", paper))
    context += [line for line in lines[first:last] if MACRO.match(line)]
    context += [s for s in lines[last:] if s.strip() and not BIB.fullmatch(s)]
    blocks = []
    covered = set()

    def assign(row, start, end):
        while start < end and not lines[start].strip():
            start += 1
        while start < end and not lines[end-1].strip():
            end -= 1
        require(start < end and not covered.intersection(range(start, end)),
                ("Overlapping or empty passage",row))
        vals = lines[start:end]
        if row["role"] == "passage":
            require(any(line.strip() and not LAYOUT.match(line) for line in vals), ("Empty argument",row))
        covered.update(range(start,end))
        blocks.append((paper, start+1, "\n".join(vals), row["owners"].split(), row["role"],row))

    def gap(left, right, passages):
        if not passages:
            for i in range(left,right):
                s=lines[i].strip()
                require(not s or (LAYOUT.match(s) and not REFERENCE.search(s) and not CITE.search(s)),
                        ("Unassigned prose",paper,i+1,s[:80]))
                if s:
                    context.append((len(blocks),s))
            return
        require(not passages[0]["start"], ("First passage marker", passages[0]))
        marks = [left]
        for row in passages[1:]:
            starts = [i for i in range(left,right) if lines[i].startswith(row["start"])]
            require(row["start"] and len(starts)==1 and starts[0]>marks[-1], ("Move or split passage",row))
            marks.extend(starts)
        for row,a,b in zip(passages,marks,marks[1:]+[right]):
            assign(row,a,b)

    pos = first
    stream = iter(rows)
    passages = []
    statements, proofs = {}, Counter()
    total = 0
    for match in ENV.finditer(text):
        total += 1
        begin = text.count("\n",0,match.start())
        end = text.count("\n",0,match.end())+1
        require(pos <= begin < end <= last and match[0] == "\n".join(lines[begin:end]),
                ("Move a statement or proof onto its own lines",paper,begin+1))
        row = next(stream,None)
        while row and row["role"] == "passage":
            passages.append(row)
            row = next(stream,None)
        gap(pos,begin,passages)
        passages = []
        require(row and row["owners"].strip(), ("Unregistered block",paper,begin+1))
        keys = row["owners"].split()
        if match[1] == "proof":
            require(row["role"] == "proof" and lines[begin] == row["start"]
                    and set(keys) <= statements.keys(), ("Check proof allocation",row))
            refs = REFERENCE.findall(lines[begin])
            if refs:
                require([labels[lab][0] for _,lab in refs]==[shown(paper,k) for k in keys],
                        ("Delayed proof",row))
            elif lines[begin] == r"\begin{proof}":
                require(keys == [next(reversed(statements))], ("Unlabelled proof",row))
            else:
                require(keys == ["Q.1"] and "positive Kodaira" in lines[begin], row)
            proofs.update(keys)
        else:
            lab = LABEL.search(match[2])
            require(row["role"] == "statement" and lab and lab[1]==row["start"]
                    and len(keys)==1 and keys[0] not in statements, ("Statement labels",row))
            num=shown(paper,keys[0])
            require(labels[lab[1]] == (num,"theorem."+num), ("Check printed number",row))
            statements[keys[0]] = (match[1],lab[1])
        assign(row,begin,end)
        pos = end

    tail = passages+list(stream)
    require(all(r["role"]=="passage" for r in tail), ("Missing statements or proofs",paper))
    gap(pos,last,tail)
    for side in ["begin","end"]:
        require(len(re.findall(r"\\"+side+r"\{(?:lemma|corollary|theorem|proposition|proof|remark|definition)\}",text)) == total,
                ("Unparsed environment",paper))
    require(set(statements)-proofs.keys() == (DISTRIBUTED.keys() if paper=="main" else set()),
            ("Check distributed proofs",paper))
    require({k:v for k,v in proofs.items() if v>1} ==
            {"main":{"10.1":2,"17.1":2},"Q":{"Q.1":2},"S":{}}[paper],("Check multiple proofs",paper))
    return blocks,statements,bibliography,digest(context),credits


def split_q(paper, text, keys):
    # Only the finite-fundamental-group clause assumes the smooth hypothesis.
    # At the next paragraph both arguments require the same construction.
    if keys != ["Q.1","Q.2"]:
        return [(0,len(text),keys)]
    mark=r"Otherwise $\pi_1(X)$"
    require(paper=="Q" and text.count(mark)==1, "Check conditional Q paragraph")
    a=text.index(mark)
    b=text.index("\n",a)
    require(r"\ref{q:conditional}" in text[a:b] and r"\cite[Proposition~26.10]{MK}" in text[a:b],
            "Reassign the smooth-cover application")
    return [(0,a,keys),(a,b,["Q.2"]),(b,len(text),keys)]


def extra_blocks(blocks, graph):
    for paper,start,body,keys,role,row in blocks:
        if len(keys)!=1:
            continue
        k=keys[0]
        if role=="statement":
            if "Text-"+k in graph:
                yield paper,start,body,["Text-"+k],"formulation",row
            if k=="S.3":
                yield paper,start,body,["Pairs-S"],"application",row
            if k=="Q.2":
                yield paper,start,body,["Targets-Q"],"application",row
        if k=="TargetOverview":
            line = body.split("\n\n",1)[0]
            require(r"\cite[Theorem~25.7]{MK}" in line, "Locate the application in Q")
            yield paper,start,line,["TargetApplication","Targets-Q"],"application",row
        for new,(parent,left,right) in EMBEDDED.items():
            if k != parent or role not in ("passage","proof"):
                continue
            require(body.count(left)==1, ("Embedded argument",new))
            pos=body.index(left)
            stop=body.index(right,pos) if right else len(body)
            yield paper,start+body[:pos].count("\n"),body[pos:stop].rstrip(),[new],"embedded",row


def roles(root, name, columns):
    result={}
    for row in table(name,root):
        key=tuple(row[col] for col in columns.split())
        require(key not in result,("Repeated attribution",name,key))
        result[key]=row
    return result


def dependencies(texts, labels, root=REGISTER, *, legacy=False):
    graph=checked_graph(root)
    up=closure(graph)
    order=list(up)
    for key,required in DISTRIBUTED.items():
        require(required in graph[key], ("Missing conclusion of distributed proof",key))
    for key in ("R.1","R.2","R.11","S.1","S.2","S.3","Q.1","Q.2"):
        require(not up[key] & {"25.7","Pairs-R"}, ("Unconditional use of smooth case",key))
    require(not up["Q.1"] & {"R.10","Q.2","New-RealTarget"} and
            not up["S.2"] & {"S.1","R.9","R.2"}, "Check conditional branches")
    for k,u in (("7.4","7.1"),("9.9","9.2"),("14.9","14.1"),("14.4","14.2"),
                ("16.2","16.1"),("R.11","R.2"),("S.2","S.1"),
                ("NefSetup","2.6"),("NerveScaling","8.1"),
                ("LastEstimates","13.1"),("PlaneIndependence","24.2")):
        require("Text-"+u in up[k] and u not in up[k], ("Hypotheses only", k, u))

    layout = list(table("Blocks",root))
    require(set(texts)==set(labels)=={r["paper"] for r in layout}=={"main","S","Q"},
            "Wrong set of articles")
    blocks, statements, bibliography, contexts, credits = [], {}, {}, {}, {}
    for paper,text in texts.items():
        parts, nums, bibliography[paper], contexts[paper], credits[paper] = partition(
            paper, text, labels[paper], [r for r in layout if r["paper"]==paper], legacy=legacy)
        require(not statements.keys() & nums.keys(), "Duplicate name")
        blocks.extend(parts)
        statements.update(nums)
    main_graph({number(k):v for k,v in statements.items() if not k.startswith(("Q.","S."))},graph)
    supplements=list(extra_blocks(blocks,graph))
    nodes, parts, locations = {}, defaultdict(list), defaultdict(list)
    owner_paper={}
    for paper,i,text,keys,role,row in blocks+supplements:
        for k in keys:
            require(k in graph and owner_paper.setdefault(k,paper)==paper, ("Unknown or conflicting owner",k))
            if role != "proof":
                nodes[k]={"kind":role}
            pieces=[text[a:b] for a,b,owners in split_q(paper,text,keys) if k in owners]
            parts[k].append((paper,role,keys,row,pieces))
            locations[k].append(f"{paper}:{i}-{i+text.count(chr(10))}")
    require(set(nodes)==set(parts)==graph.keys(),("Unmapped argument",set(nodes)^graph.keys()))
    for k in graph:
        nodes[k]["loc"]=" ".join(locations[k])
        if owner_paper[k]=="main":
            require(all(owner_paper[v]=="main" for v in graph[k]), ("Main uses companion",k))
        else:
            require(all(owner_paper[v] in ("main",owner_paper[k]) for v in graph[k]),("Mixed companions",k))

    # Index the actual destination of every label on a theorem or display.
    by_dest={}
    for paper,_,text,keys,role,_ in blocks:
        for key in LABEL.findall(text):
            _,dest=labels[paper][key]
            if (dest.startswith("theorem.") and role=="statement") or dest.startswith("equation."):
                require(by_dest.setdefault((paper,dest),keys)==keys,("Ambiguous owner",key))

    refmap=roles(root,"References","paper owners context command label")
    cross=roles(root,"Cross","paper owner locator")
    counted, external = Counter(), defaultdict(list)
    matched=defaultdict(list)
    refs,cites=[],[]
    for paper,i,text,keys,role,_ in blocks:
        def owners(m):
            return next(group for a,b,group in split_q(paper,text,keys) if a<=m.start()<b)
        for m in REFERENCE.finditer(text):
            who=owners(m)
            command,lab=m.groups()
            line=i+text[:m.start()].count("\n")
            ctx="proof-title" if role=="proof" and line==i else role
            index=(paper," ".join(who),ctx,command,lab)
            require(index in refmap, ("Review unclassified reference",index,line))
            record=refmap[index]
            counted[index]+=1
            num,dest=labels[paper][lab]
            proof_step=by_dest.get((paper,dest),[])
            tag=record["function"]
            inputs=record["targets"].split()
            if tag in ("input","indirect"):
                require(inputs and inputs==proof_step, ("Reference changed target",index,proof_step))
            elif tag=="formulation":
                require(inputs and inputs==["Text-"+u for u in proof_step], ("Check hypothesis use",index))
            elif tag=="section":
                require(inputs and not proof_step, ("Check section reference",index))
            else:
                require(tag in ("heading","guide","hypothesis","local") and not inputs
                        and record["reason"].strip(), ("Explain non-use",index))
            for k in who:
                for u in inputs:
                    require(u in (up[k] if tag=="indirect" else graph[k]), ("Missing edge",index,u))
                    matched[k,u].append(f"{paper}:{line} {lab}")
                parts[k].append(("internal",record,num,proof_step))
            refs.append((paper,line," ".join(who),command,lab,num,tag," ".join(inputs)))
        for m in CITATION.finditer(text):
            who=owners(m)
            line=i+text[:m.start()].count("\n")
            locator=m[1] or ""
            for name in (s.strip() for s in m[2].split(",")):
                item=bibliography[paper][name]
                if name=="MK":
                    index=(paper," ".join(who),locator)
                    require(index in cross,("Check cross-paper use",index))
                    record=cross[index]
                    counted[index]+=1
                    tag=record["function"]
                    targets=record["targets"].split()
                    require(tag in ("guide","input","exclusion") and targets and record["note"].strip()
                            and all(owner_paper[x]=="main" for x in targets),record)
                    for k in who:
                        if tag=="input":
                            for u in targets:
                                require(u in graph[k],("Unrecorded cross-paper use",k,u))
                                matched[k,u].append(f"{paper}:{line} {locator}")
                        parts[k].append(("main article",record,item))
                    refs.append((paper,line," ".join(who),"cite",name,locator,tag," ".join(targets)))
                else:
                    for k in who:
                        parts[k].append(("external",name,locator,item))
                        external[k].append((name,locator))
                    cites.append((paper,line," ".join(who),name,locator))
    for paper,text in texts.items():
        require(sum(r[0]==paper and r[3]!="cite" for r in refs)==
                len(re.findall(r"\\(?:eqref|ref)\b",text)), ("Unmapped reference",paper))
        require(sum(r[0]==paper and r[3]=="cite" for r in refs)+sum(r[0]==paper for r in cites)+credits[paper]==
                sum(len(group.split(",")) for group in CITE.findall(text)), ("Unmapped citation",paper))
        require(len(CITE.findall(text))==text.count(r"\cite") and
                {n.strip() for group in CITE.findall(text) for n in group.split(",")}==bibliography[paper].keys(),
                ("Unused or missing citation",paper))
    expected_counts = {**{k:int(v["count"]) for k,v in refmap.items()},**dict.fromkeys(cross,1)}
    require(dict(counted)==expected_counts, ("Review changed uses", [k for k,v in expected_counts.items()
                                                                 if counted[k]!=v][:10]))

    # Embedded subarguments also own the material they actually use. No
    # mathematical pass for a parent result is transferred to its child.
    theorem_text={ks[0]:body for _,_,body,ks,role,_ in blocks if role=="statement"}
    for paper,i,body,keys,role,_ in supplements:
        for k in keys:
            for lab in (m[2] for m in REFERENCE.finditer(body)):
                num,dest=labels[paper][lab]
                owners=by_dest.get((paper,dest),[])
                parts[k].append(("supplementary reference",lab,num,owners))
                if role=="formulation" and dest.startswith("theorem."):
                    # E.g. the hypotheses of 9.2 refer to the lengths in 9.1.
                    # Taking the proof of 9.1 here instead would create a cycle.
                    parts[k].append(("statement context",theorem_text[owners[0]]))
            for m in CITATION.finditer(body):
                for name in (s.strip() for s in m[2].split(",")):
                    parts[k].append(("supplementary source",name,m[1],bibliography[paper][name]))
                    if name!="MK":
                        external[k].append((name,m[1] or ""))
            if k in ("New-SecondCircle","New-ScaleSelection"):
                # These two passages use the setup at the beginning of the
                # enclosing proof. Bind the text, never the subsequent result.
                prefix,=[s.split(EMBEDDED[k][1])[0] for _,_,s,owners,t,_ in blocks
                         if owners==["24.2"] and t=="proof"]
                parts[k].append(("block hypotheses",theorem_text["24.2"],prefix))

    for row in table("Changes",root):
        if row["consumer"] in graph:
            parts[row["consumer"]].append(("reviewed change",row))
    names = {k:{p:tuple(matched[k,p]) for p in inputs} for k,inputs in graph.items()}
    expect={k:{"inputs":dict.fromkeys(deps,""), "sources":{
        f"{j} {name} {loc}".rstrip():"" for j,(name,loc) in enumerate(external[k],1)}}
            for k,deps in graph.items()}
    scheme = "three-articles-v1" if legacy else "three-articles-v2"
    raw={k:digest(scheme,k,contexts[owner_paper[k]],parts[k],expect[k]) for k in graph}
    return (nodes,names,order,up,expect,raw,blocks+supplements),refs,cites


def edition():
    return dependencies(*current())[0]


def main():
    """Read-only controls used both by the CLI and by build tests."""
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--propose",action="store_true")
    modes.add_argument("--order",action="store_true")
    modes.add_argument("--edges",action="store_true")
    modes.add_argument("--impact",nargs="+")
    modes.add_argument("--needs")
    modes.add_argument("--references",action="store_true")
    modes.add_argument("--citations",action="store_true")
    modes.add_argument("--source")
    args=parser.parse_args()
    out=csv.writer(sys.stdout, delimiter="\t",lineterminator="\n")
    if args.propose:
        for k,v in proposal().items():
            out.writerow([k," ".join(v) or "-"])
        return
    data,refs,cites=dependencies(*current())
    nodes,graph,order,up,_,_,_=data
    if args.references:
        out.writerow("paper line owners command target number role inputs".split())
        out.writerows(refs)
    elif args.citations or args.source:
        out.writerow("paper line owners name locator".split())
        out.writerows(r for r in cites if not args.source or r[3]==args.source)
    elif args.edges:
        out.writerow(("premise","consumer","explicit_uses"))
        out.writerows((v,k," | ".join(uses)) for k in order for v,uses in graph[k].items())
    elif args.order or args.impact or args.needs:
        wanted=set(order)
        if args.needs:
            wanted=up[args.needs] | {args.needs}
        if args.impact:
            seeds=set(args.impact)
            require(seeds <= wanted,("Missing nodes",seeds - wanted))
            wanted={k for k in order if k in seeds or not up[k].isdisjoint(seeds)}
        out.writerow("rank key kind spans direct_inputs".split())
        out.writerows((j,k,nodes[k]["kind"],nodes[k]["loc"]," ".join(graph[k]))
                      for j,k in enumerate(order,1) if k in wanted)
    else:
        print(f"{len(graph)} active article nodes. {sum(map(len,graph.values()))} direct dependencies.")
        print(f"{len(refs)} reference uses including cross-paper calls. {len(cites)} external citations.")
        print("Structural checks only. Run Review/recheck.py --check-final for the mathematical register.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError) as error:
        sys.exit(f"Article graph unavailable: {error}")
