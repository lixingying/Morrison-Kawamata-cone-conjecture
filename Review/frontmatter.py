"""Separate the printed front matter from the mathematical source.

Only recognize closed forms used by the article template. An unfamiliar
preamble command stays in the mathematical context. An abstract may contain
ordinary math but may not define anything or hide references from the graph.
"""
from dataclasses import dataclass
import re

from Papers.manuscripts import BIB, require

# Match whole lines and fixed wrappers. Exclude TeX syntax from text slots.
PLAIN = r"[^\\{}%#$^~&_|\r\n]*"
DATE = r"(?:" + PLAIN + r"|\\today)"
MAIL = r"\\href\{mailto:[\w.+@-]+\}\{[\w.+@-]+\}"
PROJECT = r"\href{\repositoryurl}{\textcolor{projectblue}{GitHub~repository}}"
BYLINE = r"\href{\repositoryurl}{\texttt{\repositoryurl}}"
DISPLAY = re.compile(
    r"^(?:" + "|".join((
        r"\\documentclass\[(?:10|11|12)pt\]\{amsart\}",
        r"\\usepackage\[letterpaper,textwidth=[0-9.]+in,textheight=[0-9.]+in,centering,headsep=\d+pt\]\{geometry\}",
        r"\\usepackage\{bookmark(?:,xcolor)?\}",
        r"\\definecolor\{projectblue\}\{HTML\}\{[a-fA-F0-9]{6}\}",
        r"\\newcommand\{\\repositoryurl\}\{https://[A-Za-z0-9./_-]+\}",
        r"\\newcommand\{\\paperdate\}\{" + DATE + r"\}",
        r"\\hypersetup\{pdftitle=\{" + PLAIN + r"\},pdfauthor=\{(?:" + PLAIN + r"|\\repositoryurl)\},pdflang=en,\n"
        r"  pdfsubject=\{" + PLAIN + r"\},pdfkeywords=\{" + PLAIN + r"\}\}",
        r"\\title\[" + PLAIN + r"\]\{\\large " + PLAIN + r"\}",
        r"\\author\{" + re.escape(BYLINE) + r"\}",
        r"\\(?:author|address)\{" + PLAIN + r"\}",
        r"\\date\{" + DATE + r"\}",
        r"\\email\{(?:" + MAIL + r"(?:, " + MAIL + r")*|[\w.+@, -]+)\}",
        r"\\renewcommand\{\\emailaddrname\}\{\\textit\{Email addresses\}\}",
        r"\\setlength\{\\emergencystretch\}\{[0-9.]+em\}",
        r"\\renewcommand\{\\arraystretch\}\{[0-9.]+\}",
        r"\\allowdisplaybreaks\[[0-4]\]",
        r"\\(?:raggedbottom|flushbottom)",
        r"\\(?:widow|club)penalty=\d+",
        r"\\renewcommand\{\\@settitle\}\{\\global\\topskip[0-9.]+pt\\relax\\amssettitle\}",
        r"\\g@addto@macro\\@maketitle\{\\vskip-?[0-9.]+pt\}",
        r"\\newcommand\{\\roomforstatement\}\{\\if@nobreak\\else\\Needspace\{\d+\\baselineskip\}\\fi\}",
        r"\\renewcommand\{\\@setauthors\}\{\\begin\{center\}\n"
        r"  \\normalfont\\(?:small|normalsize)\\authors\\par\n"
        r"(?:  \\vskip \d+pt\\(?:small|normalsize)\\paperdate\n)?"
        r"\\end\{center\}\}",
        r"% The unnumbered disclosure follows the last proof in each article\.\n"
        r"\\AddToHook\{env/thebibliography/before\}\{%\n"
        r"  \\bookmarksetup\{startatroot\}%\n"
        r"  (?:\\enlargethispage\{[0-9.]*\\baselineskip\})?%\n"
        r"  \\section\*\{" + PLAIN + r"\}\n"
        r"  \\begingroup(?:\\small|\\bibliofont\\hyphenpenalty=\d+\\relax)\n"
        r"  " + PLAIN + re.escape(PROJECT) + PLAIN + r"\\par\\endgroup\}",
    )) + r")[ \t]*\n", re.M)

# The two short papers cite the main article by locator in the same build.
# Only its byline and calendar date varied across the reviewed printings.
# Keep the exact title, URL, version and locator. Never normalize external works.
MAIN_CITATION = re.compile(
    r"(?:X\. Li, )?(\\href\{https://github\.com/lixingying/Morrison-Kawamata-cone-conjecture\}"
    r"\{\\emph\{The Morrison--Kawamata cone conjecture in dimension three\}\}, preprint)"
    r"(?:, (?:January|February|March|April|May|June|July|August|September|October|November|December)"
    r" \d{1,2}, \d{4})?\.")

ABSTRACT_COMMANDS = frozenset(("mathbb mathcal mathrm operatorname Delta kappa pi sim equiv "
                               "ge geq le leq in to overline bar times frac sqrt").split()) | {"'", '"'}
CONTROL = re.compile(r"\\([a-zA-Z@]+|.)")
EDITORIAL_MACROS = re.compile(r"\\(?:paperdate|repositoryurl|authors?|emailaddrname|@author|@date)\b")


@dataclass(frozen=True)
class Front:
    context: str
    display: tuple
    abstract: str
    body_start: int
    bibliography: dict


def split(text):
    """Return the projection and the original line index of the first body line."""
    preamble, marker, rest = text.partition("\\begin{document}\n")
    start = "\\begin{abstract}\n"
    end = "\n\\end{abstract}\n"
    require(marker and rest.startswith(start) and text.count(start.strip()) == 1
            and text.count(end.strip()) == 1 and end in rest, "Unrecognized abstract boundaries")
    abstract, body = rest[len(start):].split(end, 1)
    require(abstract.strip() and not re.search(r"[%#&]|\^\^|\\(?:\n|$)", abstract)
            and set(CONTROL.findall(abstract)) <= ABSTRACT_COMMANDS,
            "Unreviewed TeX in abstract. Keep definitions and references in the article body.")
    depth = 0
    for char in abstract:
        depth += (char == "{") - (char == "}")
        require(depth >= 0, "Unbalanced abstract")
    require(depth == 0 and abstract.count("$") % 2 == 0, "Unbalanced abstract")
    display = []

    def capture(m):
        display.append(m[0])
        return ""

    context = DISPLAY.sub(capture, preamble)
    # If any retained definition uses an editorial value, preserve the entire
    # preamble in the mathematical digest, including the value it reads.
    if EDITORIAL_MACROS.search(context):
        context = preamble
    require(not EDITORIAL_MACROS.search(body), "An editorial macro is used outside the front matter")
    bibliography = dict(BIB.findall(text))
    if "MK" in bibliography and MAIN_CITATION.fullmatch(bibliography["MK"]):
        display.append(bibliography["MK"])
        bibliography["MK"] = MAIN_CITATION.sub(r"\1.", bibliography["MK"])
    return Front(context + marker.rstrip("\n"), tuple(display), abstract,
                 text.count("\n") - body.count("\n"), bibliography)
