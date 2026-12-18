"""Check the three printings against the TeX, PDF destinations and one another."""
import re
from collections import Counter
from functools import cached_property
from pypdf import PdfReader
import pypdfium2 as pdfium
if __package__:
    from .manuscripts import (AFFILIATION, AUTHOR, BIB, CITE, EMAILS, ENV, LINKS, REPOSITORY,
                              REVIEW_TITLE, divisions, main_inputs, papers, require, review_text)
    from .editing import INTERNAL
else:
    from manuscripts import (AFFILIATION, AUTHOR, BIB, CITE, EMAILS, ENV, LINKS, REPOSITORY,
                              REVIEW_TITLE, divisions, main_inputs, papers, require, review_text)
    from editing import INTERNAL

if __package__:
    from .snapshot import LABEL
else:
    from snapshot import LABEL
HEAD = re.compile(r"\\contentsline \{(\w+)\}\{\\toc\1 \{[^}]*\}\{([^}]*)\}\{(.*)\}\}\{(\d+)\}\{([^{}]+)\}")
PROOF = re.compile(r"^(?:Proof\.(?=\s|$)|Proof of |Proof from |Conclusion of |Conclusion for |Completion of )")
PROHIBITED = re.compile(r"Scope of (?:this edition|the conclusion)|Formal verification|\.lean\b|"
                        r"\bLean\b|Status and scope|independent verification|the companion manuscript|"
                        r"\breviewer\b|review log|working papers|unpublished (?:note|manuscript)s?\b|"
                        r"\b(?:DAG|TODO|FIXME|Claims\.tsv)\b|for review\b|formalization of|"
                        r"Chapter(?:s)?~\\ref|(?:project|supplied) (?:file|drafts|working)|"
                        r"\\(?:notetitle|readingnote)|\\texttt\{[^}]*\.pdf\}", re.I)


def check_movable_notation(paper):
    """Check the local definitions as well as the literal formulae using them."""
    if paper.key == "main":
        opening, rest = paper.body.split(r"\tableofcontents")
        closed = r"\overline{\operatorname{Mov}}"
        require(opening.count(closed+"(X)") == 2 and
                r"\operatorname{Mov}" not in opening.replace(closed, ""),
                "The introduction and Theorem A must use the closed movable cone")
        smooth, pairs = rest.split(r"\label{ch:R}")
        for part, name in ((smooth, "1"), (pairs, "26")):
            definition = r"\newcommand{\Mov}{" + closed + "}"
            require(part.count(definition) == 1 and part.index(definition) < part.find(r"\Mov(X)")
                    and r"\overline{\Mov}" not in part and r"\operatorname{Mov}" not in part.replace(definition, ""),
                    "Check the closed movable cone in Section " + name)
        require(r"\Mov(Y)\cap\Eff(Y)" in pairs, "Effective intersection missing in Section 26")
    elif paper.key == "S":
        body = paper.body
        require(r"\newcommand{\Mov}{\operatorname{Mov}}" in paper.definitions
                and r"\Mov^e=\overline{\Mov}\cap\Eff" in body
                and r"$\overline{\Mov}$ for the \emph{closed} movable cone" in body,
                "Check the closed and effective movable cones in S")
        remainder = body.replace(r"\overline{\Mov}", "").replace(r"\Mov^e", "")
        require(r"\Mov" not in remainder and r"\operatorname{Mov}" not in body,
                "Unclassified movable cone in S")


class Printing:
    def __init__(self, paper):
        self.paper = paper
        self.key = paper.key
        self.pdf = paper.pdf
        require((paper.out / "main.tex").read_text() == paper.source, ("Stale typescript", paper.key))
        require(self.pdf.is_file(), "Run python3 Papers/build.py")
        aux = self.pdf.with_suffix(".aux").read_text()
        self.labels = {a:(b,int(c),d) for a,b,c,d in LABEL.findall(aux)}
        require(len(self.labels) == len(re.findall(r"^\\newlabel\{(?!tocindent)", aux,re.M)), "Unparsed labels")
        self.heads = [(a,b,c,int(d),e) for a,b,c,d,e in HEAD.findall(aux)]
        require(len(self.heads) == aux.count(r"\contentsline "), ("Unparsed contents", paper.key))
        self.bib = dict(re.findall(r"^\\bibcite\{([^}]+)\}\{([^}]+)\}",aux,re.M))
        require(len(self.bib) == aux.count(r"\bibcite{"), "Duplicate or unparsed citations")
        self.reader = PdfReader(self.pdf)
        self.pages = len(self.reader.pages)
        self.dest = {k: self.reader.get_destination_page_number(v) + 1
                     for k,v in self.reader.named_destinations.items()}

    def claims(self):
        out = {}
        for m in ENV.finditer(self.paper.body):
            kind, statement = m.groups()
            if kind == "proof":
                continue
            name = re.search(r"\\label\{([^}]+)\}", statement)[1]
            number, _, dest = self.labels[name]
            require(dest == "theorem." + number and number not in out, (kind, name, number, dest))
            out[number] = (kind, name)
        return out

    @cached_property
    def parts(self):
        """Recover the parts from the printing and check their children in the PDF outline."""
        expected = divisions(main_inputs()["order"]) if self.key == "main" else {}
        parts = []
        for i,(kind,roman,title,page,dest) in enumerate(self.heads):
            if kind != "part":
                continue
            typ,first,_,start,_ = self.heads[i+1]
            require(typ == "section" and start == page, ("Detached part heading",roman))
            require(self.labels["part:"+roman] == (roman,page,dest), ("Part label",roman))
            parts.append(dict(number=roman,title=title,first=first,page=page,dest=dest))
        require([(int(p["first"]),p["number"],p["title"]) for p in parts]
                == [(n,*pair) for n,pair in expected.items()], "Unexpected division of the article")
        if not parts:
            return parts
        outline = self.reader.outline
        roots = [x.title for x in outline if not isinstance(x,list)]
        titles = ["Part "+p["number"]+". "+p["title"] for p in parts]
        require(roots[:2] == ["Introduction","Contents"] and roots[2].startswith("1. ")
                and roots[3:] == titles + [REVIEW_TITLE,"References"], "PDF outline order")
        contents = " ".join(self.text[self.dest["contents.0"]].split())
        limits = list(expected)[1:] + [27]
        for p,title,limit in zip(parts,titles,limits):
            index = next(i for i,x in enumerate(outline) if not isinstance(x,list) and x.title == title)
            children = outline[index+1]
            require(isinstance(children,list) and
                    [x.title.split(".")[0] for x in children if not isinstance(x,list)]
                    == list(map(str,range(int(p["first"]),limit))), ("Sections in outline",title))
            require(self.reader.get_destination_page_number(outline[index])+1 == p["page"]
                    and title+" "+str(p["page"]) in contents
                    and title in " ".join(self.text[p["page"]].split()), ("Part missing from PDF",title))
        return parts

    @cached_property
    def text(self):
        text = {}
        with pdfium.PdfDocument(str(self.pdf)) as d:
            for i, page in enumerate(d, 1):
                text[i] = page.get_textpage().get_text_bounded()
                for obj in page.get_objects(filter=[pdfium.raw.FPDF_PAGEOBJ_TEXT]):
                    left, bottom, right, top = obj.get_bounds()
                    if right-left > .3:
                        require(left >= 75 and bottom >= 45 and right <= 537 and top <= 745,
                                (self.key, i, "Text outside margins", obj.get_bounds()))
        return text

    def check(self):
        check_movable_notation(self.paper)
        source = self.paper.source
        problems = []
        def test(ok, *notes):
            if not ok:
                problems.append(notes)

        # Only the disclosure may name the dependency DAG.
        flagged = PROHIBITED.findall(source)
        test(flagged == re.findall(r"\bDAG\b", review_text(self.key)), "Editorial text", flagged)
        test(not set(self.bib).intersection(INTERNAL), "Internal source in bibliography")
        test(len(self.parts) == (8 if self.key=="main" else 0), "Number of parts")
        test(not re.search(r"\\(?:input|include)\{", source), "External TeX dependency")
        test(self.reader.metadata.author == AUTHOR and AUTHOR in self.text[1].splitlines(),
             "Check the byline and PDF author")
        test([h[2] for h in self.heads[-2:]] == [self.paper.review_title, "References"],
             "The review note must precede the bibliography")
        note_page = self.heads[-2][3]
        # PDFium encodes a visible line-ending hyphen as U+0002.
        note = " ".join(self.text[note_page].replace("\x02", "-").split())
        test(self.paper.review_title in note and review_text(self.key) in note and "GitHub repository" in note,
             "Incomplete review note", note_page)
        if self.key == "main":
            credit = self.paper.author_note.replace(r"\cite[Theorem~1.3]{Liu26}",
                                                    f"[{self.bib['Liu26']}, Theorem 1.3]")
            credit = re.sub(r"\\href\{[^{}]+\}\{([^{}]+)\}", r"\1", credit)
            test(" ".join(credit.split()) in note.replace("’", "'"), "Incomplete author note", note_page)
        contact = " ".join(self.text[self.pages].split())
        test(AFFILIATION in contact and ", ".join(EMAILS) in contact,
             "Check the address and emails after the bibliography")
        if self.key != "main":
            test(r"\bibitem{MK} X. Li, \href{" + REPOSITORY + "}" in self.paper.bib,
                 "The citation to the main article must credit its author")
        test(all(1 <= n <= self.pages for n in self.dest.values()), "Page out of range")
        test(len(self.labels) == source.count(r"\label{"), "Missing source label", len(self.labels), source.count(r"\label{"))
        for key, (number,page,anchor) in self.labels.items():
            test(self.dest.get(anchor) == page, "Label moved", key, page, anchor, self.dest.get(anchor))
        for kind, _, title, page, anchor in self.heads:
            test(self.dest.get(anchor) == page, "Heading moved", title, page, anchor, self.dest.get(anchor))
        headings = [num for typ,num,*_ in self.heads if typ=="section" and num]
        test(headings == [str(i) for i in range(1,1+{"main":26, "S":5, "Q":9}[self.key])], "Section order", headings)
        refs = {key.strip() for g in CITE.findall(source) for key in g.split(",")}
        test(refs == set(self.bib) == {k for k,_ in BIB.findall(self.paper.bib)}
             == {k[5:] for k in self.dest if k.startswith("cite.")}, "References", set(self.bib)^refs)
        for key,entry in BIB.findall(self.paper.bib):
            visible = re.sub(r"\\href\{[^}]+\}","",entry)
            if "arxiv.org/" in entry and not re.search(r"\((?:19|20)\d\d\)",visible):
                test("arXiv:" in visible, "Preprint identifier hidden in link",key)
        links, emails, projects = Counter(), Counter(), Counter()
        headings = []
        for i, page in enumerate(self.reader.pages, 1):
            raw = self.text[i]
            test(len(raw.strip()) > 410, "Short page", i, len(raw))
            test("??" not in raw, "Unresolved reference", i)
            test(self.dest.get(f"page.{i}") == i, "Page label", i)
            test(abs(float(page.mediabox.width)-612)<.1 and abs(float(page.mediabox.height)-792)<.1, "Page size", i)
            for data in page["/Resources"]["/Font"].get_object().values():
                font = data.get_object()
                descriptor = font.get("/FontDescriptor")
                test(descriptor and any(k.startswith("/FontFile") for k in descriptor.get_object()),
                     "Unembedded font", i, font.get("/BaseFont"))
            headings += [(i, " ".join(line.split())) for line in raw.splitlines() if PROOF.match(line.strip())]
            for ref in page.get("/Annots", []):
                item = ref.get_object()
                if item["/Subtype"] != "/Link":
                    continue
                a = item["/A"]
                links[a["/S"]] += 1
                if a["/S"] == "/GoTo":
                    test(a["/D"] in self.dest, "Broken internal link", i,a["/D"])
                else:
                    url = a.get("/URI", "")
                    if url.startswith("mailto:"):
                        emails[i, url[7:]] += 1
                    if url == REPOSITORY:
                        projects[i] += 1
                    test(a["/S"] == "/URI" and url.startswith(("https://", "mailto:")),
                         "Bad URL", i, url)
        test(emails == Counter((self.pages, address) for address in EMAILS),
             "Unexpected or missing email links", emails)
        expected = Counter([note_page])
        if self.key != "main":
            expected[self.dest["cite.MK"]] += 1
        test(projects == expected, "Unexpected or missing repository links", projects, expected)
        claims = self.claims()
        test(len(claims) == {"main":166, "S":11, "Q":7}[self.key], "Count",len(claims))
        test(set("theorem."+x for x in claims) == {d for d in self.dest if d.startswith("theorem.")}, "Untracked results")
        if self.key == "main":
            test(self.dest["theorem.A"] == 1, "Main theorem not on first page")
            test(not re.search(r"Question~1\.5|arXiv-2609\.03305|\\(?:eq)?ref\{[QS]:",source), "Companion material")
            test(len({page for _,n,_,page,_ in self.heads if n and "." not in n}) >= 10, "Section pages missing")
        for n,(kind,key) in claims.items():
            page = self.dest["theorem."+n]
            test(re.search(kind.title()+r"\s+"+re.escape(n)+r"\b",self.text[page]), "Misplaced statement", n, page)
        num = source.count(r"\begin{proof}")
        test(len(headings) == num == len([k for k in self.dest if k.startswith("proof.")]), "Proof count",len(headings),num)
        for i,(pg,line) in enumerate(headings,1):
            test(self.dest.get(f"proof.{i}")==pg, "Proof moved", i,pg,line[:46])
        print(f"{self.key} · {self.pages} pages, {len(claims)} statements, {num} proofs, "
              f"{len(self.labels)} labels, {len(self.heads)} headings, {len(self.bib)} references, "
              f"{links['/GoTo']} internal links, {links['/URI']-sum(emails.values())} HTTPS links, "
              f"{sum(emails.values())} email links", flush=True)
        if problems:
            raise ValueError("\n".join(map(str,problems[:30])))


def cross_references(editions):
    """Every reference from a companion must resolve to the intended result or section."""
    main = editions["main"]
    expected = {
        "S": {r"\S26.1", r"\S26.2", "Lemmas~26.5--26.6", "Lemma~26.5", "Lemma~26.6",
              "Section~26.4", "Proposition~26.11"},
        "Q": {"Theorem~25.7", "Corollary~25.8", "Theorem~25.7 and Corollary~25.8",
              "Proposition~26.10", "Section~1.6"},
    }
    links = {loc: [key] for loc,key in LINKS.values()}
    links.update({"Section~26.4": ["R:smooth:sec:degree"], "Lemmas~26.5--26.6":["R:liftall","R:opens"],
                  "Theorem~25.7":["dominant:th:threefold"], "Corollary~25.8":["dominant:fpi"],
                  "Theorem~25.7 and Corollary~25.8":["dominant:th:threefold","dominant:fpi"],
                  "Section~1.6":["core:sec:hull"]})
    for key in ("S","Q"):
        text = editions[key].paper.body
        refs = re.findall(r"\\cite\[([^]]+)\]\{MK\}",text)
        require(len(refs)==text.count("{MK}") and set(refs) == expected[key], ("Missing locator",key,refs))
        for loc in refs:
            numbers = re.findall(r"\d+\.\d+",loc)
            require([main.labels[name][0] for name in links[loc]] == numbers, (key,loc))
            for name in links[loc]:
                n, _, anchor = main.labels[name]
                if anchor.startswith("theorem."):
                    require(main.claims()[n][0].title() in loc, ("Wrong environment",loc))
                else:
                    require(anchor.startswith("subsection."),("Section missing",loc))
        print(f"{len(refs)} citations from {key} resolved to the main article.")


def check_all(articles=None):
    editions = {key:Printing(a) for key,a in (articles or papers()).items()}
    errors = []
    for e in editions.values():
        try:
            e.check()
        except ValueError as err:
            errors.append(f"{e.key} · {err}")
    cross_references(editions)
    require(not errors, "\n".join(errors))
    return editions


if __name__ == "__main__":
    check_all()
