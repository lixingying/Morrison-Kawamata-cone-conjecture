"""Read the mathematical sources directly for the three independent AMS articles."""
from dataclasses import dataclass
from pathlib import Path
import re
import unicodedata
if __package__:
    from .editing import main_text, spell
else:
    from editing import main_text, spell

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BUILD = HERE / "build"
SMOOTH = ROOT / "Smooth-Case"

AUTHOR = "Xingying Li"
AFFILIATION = "Department of Artificial Intelligence, Westlake University, Hangzhou 310030, China"
EMAILS = ("xingyinglimath@gmail.com", "lixingying@westlake.edu.cn")
REPOSITORY = "https://github.com/lixingying/Morrison-Kawamata-cone-conjecture"
REVIEW_TITLE = "AI disclosure and author note"
COMPANION_REVIEW_TITLE = "AI assistance and review"
CODEX = "Codex (GPT-6.3 Astra)"
REVIEWERS = "Independent AI reviewers (GPT-6.3 Astra and Claude Opus 5.5)"


def review_text(key, link="GitHub repository", map_link="interactive map"):
    note = f"The author used OpenAI {CODEX} to develop the proofs and write the paper. "
    if key == "main":
        note += (f"{REVIEWERS} examined the proofs in several rounds, checking the "
                 "hypotheses of cited results and seeking counterexamples to intermediate claims. ")
    else:
        note += f"{REVIEWERS} checked hypotheses and sought counterexamples in several rounds. "
    note += (f"In three separate rounds, {CODEX} used a directed acyclic graph (DAG) "
             "to trace dependencies and recheck arguments affected by revisions. ")
    if key == "main":
        return (note + f"The {link} contains the source files, the full DAG, the review records "
                f"and an {map_link} (Proof.html) of the dependencies among the numbered results.")
    details = {
        "S": ("The review examined whether descent requires the finiteness of "
              "polarized models used in the lifting theorem."),
        "Q": "The review examined where the hypothesis of Corollary 2 enters the proof.",
    }
    return note + f"{details[key]} The {link} contains the sources, the full DAG and the review records."


NAMES = {"main": "Morrison-Kawamata-Threefolds",
         "S": "Specialization-of-Movable-Cones",
         "Q": "Smooth-Log-Canonical-Targets-in-Dimension-Three"}
TITLES = {
    "main": ("The Morrison--Kawamata cone conjecture in dimension three",
             "The Morrison--Kawamata cone conjecture in dimension three",
             "Fundamental domains for projective Q-factorial klt Calabi--Yau threefold pairs",
             "cone conjecture, birational geometry, Ricci-flat metrics, degeneration"),
    "S": ("Specialization of movable cones of Calabi--Yau threefolds",
          "Specialization of movable cones", "Pseudo-automorphisms in a smoothing",
          "movable cones, specialization, pseudo-automorphisms, threefolds"),
    "Q": ("Smooth log canonical targets of minimal threefolds",
          "Smooth log canonical targets of minimal threefolds",
          "Finiteness of smooth ample models in dimension three",
          "log canonical models, minimal threefolds, Kodaira dimension, surface fibrations"),
}
BIB = re.compile(r"^\\bibitem\{([^{}]+)\} (.+)$", re.M)
CITE = re.compile(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}")
ENV = re.compile(r"\\begin\{(lemma|corollary|theorem|proposition|proof)\}(.*?)\\end\{\1\}", re.S)
TEX_HEADER = re.compile(r"\\chapter\{(.+)\}\\label\{(ch:[^}]+)\}\n\\begingroup\n\\input\{chapters/([^}]+)\.tex\}")
PART = re.compile(r"^\\part\{(.+)\}\\label\{part:([IVX]+)\}\n",re.M)
ROMAN = ("I","II","III","IV","V","VI","VII","VIII")
URLS = re.compile(r"\\href\{([^}]+)\}")
ARXIV_TITLE = re.compile(r"\\href\{(https://arxiv\.org/(?:abs|pdf|html)/(\d{4}\.\d{4,5}(?:v\d+)?))\}"
                         r"\{(\\emph\{[^{}]+\})\}")


def divisions(order):
    """Preserve the boundaries of the seven smooth parts. Section 1 precedes Part I."""
    groups = [(order.count(r"\chapter{", 0, m.start()) + 1, m[1])
              for m in re.finditer(r"^\\beginpart\{(.+)\}$", order, re.M)]
    groups.append((26, "Reduction to threefold pairs"))
    require([n for n,_ in groups] == [2,4,9,14,18,20,25,26], "Unexpected part boundaries")
    return {n:(roman, title) for (n,title),roman in zip(groups, ROMAN)}


def read(name):
    return (HERE / (name + ".tex")).read_text(encoding="utf-8").strip()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def replace(text, old, new, count=1):
    require(text.count(old) == count, ("Check editorial substitution", old, text.count(old)))
    return text.replace(old, new)


def remove_between(text, start, end, replacement=""):
    require(text.count(start) == 1, ("Expected a single boundary", start))
    left, tail = text.split(start)
    removed, right = tail.split(end, 1)
    return left + replacement + end + right, start + removed


def references(body, base, note=""):
    """Alphabetize the sources of the argument. Append works cited only in the author note."""
    items = dict(BIB.findall(base))
    for key, entry in BIB.findall(read("references")):
        old = set(URLS.findall(items.get(key,"")))
        require(old <= set(URLS.findall(entry)), ("Original source link lost",key))
        items[key] = entry
    keys = {key.strip() for g in CITE.findall(body) for key in g.split(",")}
    credit = {key.strip() for g in CITE.findall(note) for key in g.split(",")} - keys
    require(keys | credit <= items.keys(), ("Missing bibliography item", (keys | credit) - items.keys()))

    def order(key):
        entry = items[key]
        words = re.sub(r"\\[a-zA-Z]+\{|\}", "", entry)
        words = re.sub(r"""\\['"^~\x60]""", "", words).replace("~", " ")
        words = unicodedata.normalize("NFKD", words).encode("ascii", "ignore").decode()
        surname = re.sub(r"^(?:[A-Z]\.(?:-|\s+))+", "", words)
        return (entry.startswith(("\\emph", "\\href")), surname.lower(), key)

    rows = []
    for key in sorted(keys, key=order) + sorted(credit, key=order):
        entry = items[key]
        # The identifier and version must be readable on paper, too.
        if not re.search(r"arXiv:|\((?:19|20)\d\d\)",entry):
            entry = ARXIV_TITLE.sub(r"\3, \\href{\1}{arXiv:\2}",entry)
        rows.append(r"\bibitem{" + key + "} " + entry)
    return (r"\begin{thebibliography}{" + "9" * len(str(len(rows))) + "}\n"
            + "\n\n".join(rows) + "\n" + r"\end{thebibliography}")


@dataclass
class Paper:
    key: str
    abstract: str
    definitions: str
    body: str
    bib: str
    author_note: str = ""

    @property
    def review_title(self):
        return REVIEW_TITLE if self.key == "main" else COMPANION_REVIEW_TITLE

    @property
    def out(self):
        return BUILD / self.key

    @property
    def pdf(self):
        return self.out / (NAMES[self.key] + ".pdf")

    @property
    def source(self):
        title, short, subject, keywords = TITLES[self.key]
        disclosure = review_text(self.key, r"\href{\repositoryurl}{\textcolor{projectblue}{GitHub~repository}}")
        if self.author_note:
            note = re.sub(r"(\\href\{[^{}]+\})\{([^{}]+)\}",
                          r"\1{\\textcolor{projectblue}{\2}}", self.author_note)
            disclosure += "\\par\\smallskip\n  " + " ".join(note.splitlines())
        params = dict(TITLE=title, SHORT=short, SUBJECT=subject, KEYWORDS=keywords,
                      AUTHOR=AUTHOR, AFFILIATION=AFFILIATION, REPOSITORY=REPOSITORY,
                      EMAILS=", ".join(r"\href{mailto:%s}{%s}" % (x, x) for x in EMAILS),
                      TITLEFONT=r"\Large" if self.key == "main" else r"\large",
                      HEADINGS=read("main-headings") if self.key == "main" else "",
                      REVIEWTITLE=self.review_title, REVIEWTEXT=disclosure,
                      # Keep the two lines of contact information with the references.
                      LASTLINE=r"\enlargethispage{1.25\baselineskip}" if self.key == "Q" else "",
                      LINES="6" if self.key == "main" else "4",
                      HEIGHT="9.02" if self.key == "main" else "9.075",
                      COUNTER="[section]" if self.key == "main" else "",
                      DEFINITIONS=self.definitions, ABSTRACT=self.abstract,
                      BODY=self.body, REFERENCES=self.bib)
        text = read("article")
        for name, value in params.items():
            text = replace(text, "@@" + name + "@@", value.strip(), 2 if name in {"AUTHOR", "TITLE", "TITLEFONT"} else 1)
        require("@@" not in text, "Unexpanded article field")
        return text + "\n"


def section_text(text):
    """Internal chapter and subsection names change together. External locators stay put."""
    text = re.sub(r"Chapter(s?)(?=~\\ref\{ch:)", r"Section\1", text)
    text = re.sub(r"\bchapter\b", "section", text)
    return re.sub(r"\\(sub)?section(?=\*?\{)", lambda m: r"\sub" + m[0][1:], text)


def smooth(stem, text):
    moved = None
    if stem == "intro":
        text = replace(text, r"\textsf{\textbf{\color{sea}#1}}", r"\textbf{#1}")
        text = replace(text, r"We apply the argument of the companion note \emph{A dual ray criterion for bounded lattice minima}, giving the details here. ", "")
    if stem == "dominant":
        text, _ = remove_between(text, r" The log canonical models of klt pairs", "\n" + r"\end{theorem}")
        text, moved = remove_between(text, r"\paragraph{Real boundaries.}", r"\end{proof}")
        text = replace(text, r"Section~\ref{core:sec:hull} and the preceding argument for targets finish the proof.",
                       r"Section~\ref{core:sec:hull} now gives the cone assertions.")
        text, scope = text.split(r"\paragraph{Scope of the conclusion.}")
        require(not ENV.search(scope), "Statement in trailing scope paragraph")
    return section_text(text.strip()), moved


def reduction(text):
    # R used an unbarred abbreviation for the closed cone. Match the opening
    # theorem and Section 1 throughout Section 26, including the final proof.
    text = replace(text, r"\newcommand{\Mov}{\operatorname{Mov}}",
                   r"\newcommand{\Mov}{\overline{\operatorname{Mov}}}")
    text, _ = remove_between(text, r"\noindent\textbf{Abstract.}", r"\section{Two statements with different quantifiers}")
    text = replace(text, r"\section{Two statements with different quantifiers}",
                   r"\section{The cone assertions and specialization of prime degrees}\label{R:setup}")
    text = replace(text, r"\paragraph{Relation to the working papers.}", r"\paragraph{Polarized finiteness.}")
    text, tail = text.split(r"\paragraph{Scope.}")
    require(not ENV.search(tail), "Statement in closing note")
    return section_text(text.strip()) + "\n\n" + read("conclusion")


def main_body(edition):
    body = [r"""\begingroup
\renewcommand{\thetheorem}{A}
\renewcommand{\theHtheorem}{A}
""" + read("intro") + r"""
\endgroup

\clearpage
\pdfbookmark[0]{Contents}{contents}
\tableofcontents
\clearpage
\bookmarksetup{startatroot}

\begingroup"""]
    entries = TEX_HEADER.findall(edition["order"])
    require(len(entries) == 25, "Check smooth section order")
    moved = None
    groups = divisions(edition["order"])
    def begin_part(n):
        roman, title = groups[n]
        body.append(r"\part{" + title + r"}\label{part:" + roman + "}")

    for n,(title, label, stem) in enumerate(entries,1):
        if n in groups:
            begin_part(n)
        text, transfer = smooth(stem, edition["chapters/" + stem])
        if transfer:
            moved = transfer
        body.extend([r"\section{" + title + r"}\label{" + label + "}",
                     "\\begingroup\n" + text + "\n\\par\\endgroup"])
    body.append(r"\endgroup")
    begin_part(26)
    body += [r"\section{From smooth threefolds to klt pairs}\label{ch:R}",
             "\\begingroup\n" + reduction(edition["R"]) + "\n\\par\\endgroup"]
    require(moved, "Missing argument for real boundaries")
    return "\n\n".join(body), moved


# These locators are checked against main.aux, including the bibliographic
# numbers of the two printed conditional applications.
LINKS = {
    r"\S1": (r"\S26.1", "R:setup"),
    r"\S2": (r"\S26.2", "R:smooth:S3"),
    "Lemma~5": ("Lemma~26.5", "R:liftall"),
    "Lemma~6": ("Lemma~26.6", "R:opens"),
    "Proposition~11": ("Proposition~26.11", "R:smooth:transfer"),
    "Proposition~10": ("Proposition~26.10", "R:smooth:finite"),
}


def companion(key, moved):
    raw = (ROOT / "Review" / (NAMES[key] + ".tex")).read_text()
    front, content = raw.split(r"\begin{document}")
    defs = front.split(r"\hypersetup{pdftitle=", 1)[1].split("\n", 1)[1].strip()
    content, refs = content.split(r"\begin{thebibliography}")
    _, content = content.strip().split("\n", 1)
    if key == "S":
        abstract = read("specialization-abstract")
        content = content[content.index(r"\section{Statements and conventions}"):]
        # Keep Mov^e as the name of the effective part. Only the closed
        # cone in its definition and in the interior operators takes a bar.
        content = replace(content, r"$\Mov$ for the \emph{closed} movable cone",
                          r"$\overline{\Mov}$ for the \emph{closed} movable cone")
        content = replace(content, r"\Mov^e=\Mov\cap\Eff", r"\Mov^e=\overline{\Mov}\cap\Eff")
        content = replace(content, r"\operatorname{int}\Mov(", r"\operatorname{int}\overline{\Mov}(", 5)
        content = replace(content, r"\section{Statements and conventions}", r"""\section{Introduction}
A flop of a special fiber may become trivial on the generic fiber. This raises two questions for a fixed smoothing. Which pseudo-automorphisms of the special fiber lift to the family? Under what conditions does a fundamental domain for the geometric generic fiber descend to the special fiber?""")
        content = replace(content, r"\cite[Lemmas~5--6]{Red}", r"\cite[Lemmas~26.5--26.6]{MK}")
        content = replace(content, r"the degree criterion of that note. Proposition~11 there",
                          r"the degree criterion of \cite[Section~26.4]{MK}. The reduction in \cite[Proposition~26.11]{MK}")
        content, _ = remove_between(content, r"\paragraph{Formal verification.}", r"\begin{proof}[Proof of Theorem~\ref{smooth:main}]")
    else:
        abstract = read("targets-abstract")
        content = r"\section{Introduction}" + "\n" + content.strip().removeprefix(r"\noindent").strip()
        content, _ = remove_between(content, r"\paragraph{Status and scope.}", r"\paragraph{The difficulty.}",
            r"""For $\kappa(X)>0$ we use finiteness of minimal models and the cone conjecture for surfaces over a field of characteristic zero. The hypothesis in Corollary~\ref{q:conditional} enters only for $\kappa(X)=0$ and finite fundamental group. In this case the required hypothesis on the universal cover is the movable assertion in \cite[Theorem~25.7]{MK}.

""")
        content = replace(content, r"\paragraph{The difficulty.}", r"\paragraph{Surface targets.}")
        content = replace(content, "In this last case alone the argument also gives finiteness for singular targets.",
                          r"For $\kappa(X)=0$ the preceding argument also allows normal targets under the respective hypotheses of Theorem~\ref{q:main} and Corollary~\ref{q:conditional}.")
        content = replace(content, r"\Needspace{10\baselineskip}", "")
        direct = moved.split("\n", 1)[1].strip()
        direct = replace(direct, r"By Section~\ref{core:sec:hull}", r"By \cite[Section~1.6]{MK}")
        content += r"""
\paragraph{A direct argument for real boundaries.}
Suppose $X$ has finite fundamental group and $K_X\equiv 0$. Then $K_X\sim0$ by the argument of \cite[Corollary~25.8]{MK}. Assuming the cone assertions of \cite[Theorem~25.7 and Corollary~25.8]{MK}, we can treat normal targets directly for every real $\Delta\ge0$ with $(X,\Delta)$ klt.

""" + direct + "\n"
    for old, (new, _) in LINKS.items():
        content = content.replace(r"\cite[" + old + "]{Red}", r"\cite[" + new + "]{MK}")
    require("{Red}" not in content, "Outdated locator in " + key)
    return Paper(key, spell(abstract), defs, spell(content.strip()), references(content, refs))


def main_inputs():
    """The §26 labels have a local prefix because the reduction was once standalone."""
    files = {key: (SMOOTH / (key + ".tex")).read_text() for key in ("order", "notation")}
    for _, _, stem in TEX_HEADER.findall(files["order"]):
        key = "chapters/" + stem
        files[key] = (SMOOTH / (key + ".tex")).read_text()
    red = (ROOT / "Review/Reduction-to-the-Smooth-Case.tex").read_text()
    head, tex = red.split(r"\begin{document}")
    definitions = head.split(r"\hypersetup{pdftitle=", 1)[1].split("\n", 1)[1]
    body, refs = tex.split(r"\begin{thebibliography}")
    title, body = body.strip().split("\n", 1)
    require(title.startswith(r"\notetitle{"), "Check the beginning of the reduction")
    files["R"] = re.sub(r"\\(?:label|ref|eqref|pageref)\{", lambda m:m[0] + "R:",
                        definitions + "\n" + body.strip() + "\n")
    smooth_refs = (SMOOTH / "refs.tex").read_text()
    entries = {}
    for key, text in BIB.findall(smooth_refs + "\n" + refs):
        require(entries.setdefault(key, text) == text, "Conflicting reference " + key)
    files["references"] = "\n".join(r"\bibitem{" + key + "} " + value for key,value in entries.items())
    return files


def papers():
    edition = main_inputs()
    body, moved = main_body(edition)
    notation = edition["notation"].split(r"\newcommand{\Ang}", 1)[1]
    # Common notation is local to Sections 1--25 and the references.
    macros = r"\newcommand{\Ang}" + notation.rstrip()
    body = main_text(body)
    body = replace(body, "\\bookmarksetup{startatroot}\n\n\\begingroup", "\\bookmarksetup{startatroot}\n\n\\begingroup\n" + macros)
    note = read("author-note")
    main_refs = references(body, edition["references"], note)
    main = Paper("main", read("main-abstract"), r"\renewcommand{\bibliofont}{\small}", body,
                 "\\bookmarksetup{startatroot}\n\\markboth{\\shorttitle}{References}\n\\begingroup\n" + macros + "\n" + main_refs + "\n\\endgroup",
                 author_note=note)
    return {"main": main, "S": companion("S", moved), "Q": companion("Q", moved)}
