"""Shared reader for the audited volume and the new AMS article.

This small reader intentionally accepts only the conventions of these four
documents. Fail on unfamiliar markup or missing anchors rather than silently
dropping text. No network services or browser are needed for the build.
"""
from collections import defaultdict
from html import escape
from pathlib import Path
import csv
import re
import unicodedata

HOME = Path(__file__).resolve().parent
ROOT = HOME.parent
TEX = ROOT / "Complete/build"
PDF = TEX / "Morrison-Kawamata-Threefolds.pdf"
HTML = TEX / "Proof.html"
RESULT = r"lemma|theorem|corollary|proposition"
LABEL = re.compile(r"\\label\{([^}]+)\}")
REF = re.compile(r"\\(eq)?ref\{([^}]+)\}")
ENV = re.compile(r"\\begin\{(" + RESULT + r"|proof)\}(\[[^\]]*\])?(.*?)\\end\{\1\}", re.S)
COMMAND = re.compile(r"^\\newcommand\{(\\\w+)\}(?:\[\d+\])?\{(.*)\}\s*$", re.M)
FORMULA = re.compile(
    r"\\\[(.*?)\\\]|\$(.*?)\$|\\\((.*?)\\\)|"
    r"\\begin\{(align\*?|equation\*?)\}(.*?)\\end\{\4\}", re.S)
TAG = re.compile(r"\\(section|subsection|paragraph)(\*?)\{(.*)\}$", re.M)
BIBITEM = re.compile(r"^\\bibitem\{([^}]+)\} (.+)", re.M)
CITE = re.compile(r"\\cite(?:\[([^\]]+)\])?\{([^}]+)\}")
READING = {
    "1.1": "section.1.2",
    "5.1": "section.5.2",
    "7.10": "subsection.7.7.1",
    "11.1": "section.11.2",
    "11.2": "section.11.4",
    "12.3": "section.12.3",
    "19.1": "section.19.2",
    "23.1": "section.23.2",
    "Q.1": "section.Q.1",
}


def check(ok, diagnostic):
    if not ok:
        raise ValueError(diagnostic)


def tex(name):
    return (TEX / (name + ".tex")).read_text()


def rows(name):
    with (HOME / name).open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def source_chapters():
    yield "0", "route", tex("route").split(r"\label{ch:route}", 1)[1]
    for i, stem in enumerate(re.findall(r"\\input\{chapters/([^}]+)\.tex\}", tex("order")), 1):
        yield str(i), stem, tex("chapters/" + stem)
    for letter in "RSQ":
        yield letter, letter, tex(letter)


def anchors():
    aux = (TEX / (PDF.stem + ".aux")).read_text()
    toc = (TEX / (PDF.stem + ".toc")).read_text()
    labels = {key: (num, int(page), dest) for key, num, page, dest in re.findall(
        r"^\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}.*\}\{([^{}]+)\}\{.*\}\}$", aux, re.M)}
    check(len(labels) == aux.count(r"\newlabel{"), "Missing or duplicate label")
    bib = dict(re.findall(r"^\\bibcite\{([^}]+)\}\{([^}]+)\}", aux, re.M))
    heads = defaultdict(list)
    ch = "0"
    for kind, number, title, page, dest in re.findall(
            r"^\\contentsline \{(\w+)\}\{(?:\\numberline \{([^{}]*)\})?(.*)\}\{(\d+)\}\{([^}]+)\}",
            toc, re.M):
        if kind == "part":
            continue
        if kind == "chapter":
            ch = number or "bib"
        heads[ch].append((kind, number, title, int(page), dest))
    heads["0"].insert(0, ("chapter", "0", "Statement and proof route", 2, "route"))
    check(len(heads) == 30, f"Unexpected chapters: {list(heads)}")
    return labels, bib, heads


def ordered_results(sources, labels):
    """Associate explicit proof blocks with results, including delayed proofs."""
    results = {}
    blocks = {}
    equations = {}
    equation_refs = []
    for ch, _, s in sources:
        previous = None
        for i, m in enumerate(ENV.finditer(s), 1):
            kind, heading, content = m.groups()
            if kind == "proof":
                if ch == "0":
                    owners = []
                elif heading:
                    owners = [labels[k][0] for _, k in REF.findall(heading)]
                    if heading == "[Conclusion for positive Kodaira dimension]":
                        owners = ["Q.1"]
                    check(owners, heading)
                else:
                    check(previous, ("proof without a statement", ch, m.start()))
                    between = s[previous.end():m.start()].strip()
                    num = labels[LABEL.search(previous[3])[1]][0]
                    check(not between or num == "24.2", (num, between[:90]))
                    owners = [num]
                block = f"proof.{ch}.{i}"
                for owner in owners:
                    results[owner]["proofs"].append(block)
                previous = None
            else:
                previous = m
                key = LABEL.search(content)[1]
                num, page, block = labels[key]
                check(block == "theorem." + num and num not in results, (num, key))
                check(num.split(".")[0] == ch or (num == "A" and ch == "0"), (num, ch))
                owners = [num]
                results[num] = dict(id=num, key=key, ch=ch, kind=kind.title(), page=page,
                                    proofs=[], uses={}, statements="", heading=heading or "")
            blocks[ch, i] = (block, owners)
            if len(owners) == 1:
                for key in LABEL.findall(content):
                    if labels[key][2].startswith("equation."):
                        equations[key] = owners[0]
            # Only references in the statement or in its attributed proof blocks.
            # Headers such as "Proof of Theorem..." are deliberately excluded.
            for owner in owners:
                for _, key in REF.findall(content):
                    num, _, dest = labels[key]
                    if dest.startswith("theorem.") and num != owner and num not in owners:
                        results[owner]["uses"].setdefault(num, [block, dest])
                    if dest.startswith("equation."):
                        equation_refs.append((owner, key, block, dest))
    # Resolve indirect references to equations inside identifiable blocks.
    # Equation labels that occur only in shared prose have no unique owner.
    for owner, key, block, dest in equation_refs:
        other = equations.get(key)
        if other is not None and other != owner:
            results[owner]["uses"].setdefault(other, [block, dest])
    for num, node in results.items():
        if num in READING:
            node["start"] = READING[num]
        for target in node["uses"]:
            check(target in results, (num, target))
    numbered = {num for num, _, dest in labels.values() if dest.startswith("theorem.")}
    check(set(results) == numbered, ("Result mismatch with PDF", numbered ^ set(results)))
    return results, blocks


# Preserve TeX emphasis, links and exact numbers while leaving mathematics to KaTeX.
ACCENTS = {"'": "\u0301", '"': "\u0308", "v": "\u030c", "H": "\u030b", chr(96): "\u0300"}


def prose(text):
    def accent(m):
        return unicodedata.normalize("NFC", (m[2] or m[3]) + ACCENTS[m[1]])
    text = re.sub(r"""\\(['"vH\x60]) *(?:\{([a-zA-Z])\}|([a-zA-Z]))""", accent, text)
    text = text.replace(r"\S", "§").replace(r"\quad", " ").replace("\\ ", " ")
    text = text.replace("~", "\u00a0").replace("---", "—").replace("--", "–")
    return text.replace(chr(96)*2, "“").replace("''", "”").replace("'", "’")


def group(text, pos):
    check(text[pos] == "{", text[pos:pos + 60])
    depth = 1
    for i in range(pos + 1, len(text)):
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if not depth:
                return text[pos + 1:i], i + 1
    raise ValueError("Unclosed group " + text[pos:pos + 40])


INLINE = re.compile(r"\\(?:eqref|ref|cite|emph|texttt|textbf|inp|href|qed)\b|\ue000(\d+)\ue001")
FLOW = re.compile(r"(\ue002\d+\ue003|\\(?:begin|end)\{(?:enumerate|itemize)\}|"
                  r"\\item\b|\\(?:section|subsection|paragraph)\*?\{.*\}$|\n[ \t]*\n+)", re.M)


class Chapter:
    def __init__(self, ch, source, labels, bib, headings, results, blocks, *, notation=None):
        self.ch, self.labels, self.bib = ch, labels, bib
        self.math, self.groups, self.sections = [], [], []
        self.heads = iter(headings)
        self.results, self.blocks = results, blocks
        _, _, title, self.page, self.dest = next(self.heads)
        self.title = prose(title)
        self.macros = {}
        if ch.isdecimal() or ch == "bib":
            self.macros = dict(COMMAND.findall(tex("notation") if notation is None else notation))
            self.macros[r"\fint"] = r"\mathop{\mathrlap{\mkern2mu-}\int}\nolimits"
        self.macros.update(COMMAND.findall(source))
        self.macros.pop(r"\inp", None)
        self.macros[r"\qedhere"] = ""
        source = COMMAND.sub("", source)
        source = re.sub(r"\\Needspace\{[^}]+\}|\\(?:noindent|medskip|smallskip)\b", "", source)
        if ch == "0" and notation is None:
            source, rest = source.split(r"\readingnote{Scope of this edition}{%")
            source += "\n\n" + r"\textbf{Scope of this edition.} " + rest.strip().removesuffix("}")
        if ch == "bib":
            self.html = self.references(source)
        else:
            self.html = self.article(source)
        check(next(self.heads, None) is None, f"Unused headings in chapter {ch}")
        check(r"\begin" not in self.html, "Unexpected environment")
        check("\ue000" not in self.html and "\ue002" not in self.html, "Unrendered math")
        self.members = [k for k, v in results.items() if v["ch"] == ch]

    def data(self):
        return {k: getattr(self, k) for k in ("ch", "page", "title", "dest", "macros", "math",
                                               "sections", "members", "html")}

    def formula(self, match):
        env = match[4] or ""
        source = next(arg for arg in (match[1], match[2], match[3], match[5]) if arg is not None)
        display = bool(env) or match[1] is not None
        entries = [self.labels[key] for key in LABEL.findall(source)]
        source = source.replace(r"\lhook\joinrel\longrightarrow", r"\hookrightarrow")
        if env.startswith("align"):
            # Only explicitly tagged rows are numbered inside align*.
            source = source.replace(r"\nonumber", "")
            check(all(k.startswith("equation.") for _, _, k in entries), source[:80])
            source = LABEL.sub(lambda m: r"\tag{" + self.labels[m[1]][0] + "}", source)
            source = r"\begin{align*}" + source + r"\end{align*}"
        else:
            if env == "equation":
                check(len(entries) == 1, source[:100])
            source = LABEL.sub("", source)
        if env == "equation" and entries:
            source += r"\tag{" + entries[0][0] + "}"
        i = len(self.math)
        self.math.append([source.strip(), display])
        self.groups.append("".join(f'<span class="anchor" id="{d}"></span>' for _, _, d in entries))
        return f"\ue002{i}\ue003" if display else f"\ue000{i}\ue001"

    def inline(self, text):
        output = []
        pos = 0
        while True:
            m = INLINE.search(text, pos)
            end = m.start() if m else len(text)
            raw = prose(text[pos:end])
            check("\\" not in raw and "{" not in raw and "}" not in raw, ("markup", raw[:160], text[:80]))
            output.append(escape(raw, quote=False))
            if not m:
                return "".join(output)
            command = m[0][1:]
            pos = m.end()
            if m[1] is not None:
                output.append(f'<span data-m="{m[1]}"></span>')
            elif command == "qed":
                output.append('<span class="qed">□</span>')
            elif command == "cite":
                cite = CITE.match(text, m.start())
                check(cite, text[pos-10:pos+30])
                pos = cite.end()
                links = [f'<a href="#read/cite.{k.strip()}">{self.bib[k.strip()]}</a>'
                         for k in cite[2].split(",")]
                note = ", " + self.inline(cite[1]) if cite[1] else ""
                output.append('<span class="citation">[' + ", ".join(links) + note + "]</span>")
            else:
                arg, pos = group(text, pos)
                if command in ("ref", "eqref"):
                    number, _, dest = self.labels[arg]
                    if command == "eqref":
                        number = "(" + number + ")"
                    output.append(f'<a class="xref" href="#read/{dest}">{number}</a>')
                elif command == "href":
                    title, pos = group(text, pos)
                    url = arg.replace(r"\#", "#")
                    if url.startswith("#map/"):
                        check(url[5:] in self.results, url)
                        attrs = "data-dependency-map"
                    else:
                        check(url.startswith("https://"), url)
                        attrs = 'target="_blank" rel="noreferrer"'
                    output.append(f'<a href="{escape(url)}" {attrs}>' + self.inline(title) + "</a>")
                else:
                    tag = {"textbf": "strong", "texttt": "code", "emph": "em", "inp": "b"}[command]
                    output.append(f"<{tag}>" + self.inline(arg) + f"</{tag}>")

    def flow(self, source):
        cleaned = LABEL.sub("", FORMULA.sub(self.formula, source))
        parts = []
        lists = []
        for token in FLOW.split(cleaned):
            t = token.strip()
            if not t:
                continue
            if t.startswith("\ue002"):
                i = int(t[1:-1])
                parts.append(f'<div class="display">{self.groups[i]}<span data-m="{i}"></span></div>')
            elif t.startswith(r"\begin{"):
                name = "ol" if "enumerate" in t else "ul"
                lists.append([name, 0])
                parts.append(f"<{name}>")
            elif t == r"\item":
                if lists[-1][1]:
                    parts.append("</li>")
                lists[-1][1] += 1
                parts.append("<li>")
            elif t.startswith(r"\end{"):
                tag, n = lists.pop()
                check(n, "Empty list")
                parts.append(f"</li></{tag}>")
            elif TAG.fullmatch(t):
                match = TAG.fullmatch(t)
                kind, star, value = match.groups()
                element = {"section": "h2", "subsection": "h3", "paragraph": "h4"}[kind]
                title = self.inline(value)
                if star:
                    parts.append(f"<{element}>{title}</{element}>")
                    continue
                actual, number, _, page, dest = next(self.heads)
                check(actual == kind, (actual, kind, title))
                marker = f'<span class="secnum">{number}</span>' if number else ""
                parts.append(f'<{element} id="{dest}">{marker}{title}</{element}>')
                if kind == "section":
                    self.sections.append(dict(dest=dest, number=number, page=page, title=title))
            else:
                parts.append("<p>" + self.inline(" ".join(t.split())) + "</p>")
        check(not lists, "Unclosed list")
        return "".join(parts)

    def article(self, source):
        out = []
        pos = 0
        for i, match in enumerate(ENV.finditer(source), 1):
            out.append(self.flow(source[pos:match.start()]))
            kind, heading, body = match.groups()
            pos = match.end()
            block, owners = self.blocks[self.ch, i]
            head = self.inline(FORMULA.sub(self.formula, heading[1:-1])) if heading else ""
            content = self.flow(body)
            if kind == "proof":
                head = head or "Proof"
                out.append(f'<section class="proof" id="{block}"><div class="proof-title">{head}</div>'
                           f'{content}<div aria-label="End of proof" class="qed">□</div></section>')
            else:
                node = self.results[owners[0]]
                node["statements"] = content
                node["heading"] = head
                spec = f' <span class="result-heading">({head})</span>' if head else ""
                out.append(f'<section class="result" id="{block}"><div class="result-head">'
                           f'<h3>{kind.title()} {node["id"]}{spec}</h3>'
                           f'<a class="to-map" href="#map/{node["id"]}">Map</a></div>{content}</section>')
        out.append(self.flow(source[pos:]))
        return "".join(out)

    def references(self, source):
        elements = []
        for key, text in BIBITEM.findall(source):
            num = self.bib[key]
            content = self.inline(FORMULA.sub(self.formula, text))
            elements.append(f'<li id="cite.{key}"><span>[{num}]</span><div>{content}</div></li>')
        check(len(elements) == len(self.bib), "Bibliography mismatch")
        return '<ol class="references">' + "".join(elements) + "</ol>"


def read_edition():
    labels, bib, heads = anchors()
    sources = list(source_chapters())
    results, blocks = ordered_results(sources, labels)
    titles = rows("results.tsv")
    check(len(titles) == len(results) and {r["number"] for r in titles} == set(results),
          "Update result titles")
    for row in titles:
        node = results[row["number"]]
        check(node["key"] == row["label"], row)
        node["title"] = row["title"]
    sources.append(("bib", "references", tex("references")))
    chapters = {ch: Chapter(ch, source, labels, bib, heads[ch], results, blocks).data()
                for ch, _, source in sources}
    return chapters, results
