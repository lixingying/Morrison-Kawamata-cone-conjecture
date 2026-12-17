"""Narrow editorial changes for the article. Leave the four-text review inputs intact."""
from pathlib import Path
import re

# Spelling changes in the text and headings only, never in math, labels or bibliography.
SPELLINGS = {
    "centre":"center", "centres":"centers", "centred":"centered",
    "neighbouring":"neighboring", "neighbourhood":"neighborhood",
    "fibre":"fiber", "fibres":"fibers", "selfmap":"self-map", "selfmaps":"self-maps",
    "parameterize":"parametrize",
}
WORDS = re.compile(r"(?<![\\\w])(?:"+"|".join(SPELLINGS)+r")\b")
FIXED = re.compile(
    r"\\(?:label|ref|eqref|cite)(?:\[[^]]*\])?\{[^}]*\}|"
    r"\\\[.*?\\\]|\\\(.*?\\\)|\$[^$]*\$|"
    r"\\begin\{(?:equation|align)\*?\}.*?\\end\{(?:equation|align)\*?\}",re.S)
INTERNAL = ("DualRay", "ThreefoldTests", "RankTwoFlow", "DegreeCones", "ConeFurther",
            "EulerCones", "ConeConjecture", "FlopChains", "ConeResearch", "DegreeSupplements")


def spell(text):
    result = WORDS.sub(lambda m: SPELLINGS[m[0]], text)
    if text != result and FIXED.findall(text) != FIXED.findall(result):
        raise ValueError("Spelling edit touches a formula, label or reference")
    return result


# A replacement may change a whole introductory paragraph, never a proof block.
# The second member is the first line after the removed passage, when multiline.
OPENINGS = {
    "smooth": ("\\noindent\nWe propose a proof", r"\subsection{Three inputs on a fixed threefold}"),
    "compactness": ("We use the degree argument of", None),
    "primes": ("Let $X$ be a smooth simply connected complex projective threefold with $K_X\\sim0$. This section", None),
    "nef": ("To identify the rational hull of the closed cone", None),
    "decomposition": (r"Let $\rho$ be the Picard number. Use the marked models", None),
    "cubic": ("Keep the markings and notation of Section", None),
    "potentials": ("The local question in", None),
    "slices": ("The choice of volume normalization is immaterial.", None),
    "five": ("Our purpose is to analyze a possible type of diameter-scale degeneration", None),
    "radial": ("Here $g$ is the metric tensor of the tangent module", None),
    "order": ("The order of the proof is important.", None),
    "coordinates": ("We prove the two local facts about coordinates and orientation", None),
    "pairs": (r"Work over $\C$. For a projective $\Q$-factorial klt pair", "Here are two details about this convention."),
    "smoothing": ("For a smooth threefold one can use the constant family.", None),
    "lifting": ("The degree criterion in Section", None),
    "quotients": (r"We include the part of \cite[Lemma~1 and \S2]{ConeConjecture}", None),
}

# Use the existing stable labels. In particular no section or equation moves
# from one numbered section to another when a heading changes.
HEADINGS = {
    "core:sec:inputs": "The normalized minimum and the three hypotheses",
    "core:sec:drgroup": "Compactness and variation of a supporting functional",
    "intro:review": "Geometric estimates for the three hypotheses",
    "pri:S1": "An interior estimate for one-forms",
    "kah:S1": "Local exactness of the Kähler form",
    "short2:S1": "The local exactness theorem",
    "reallat:S1": "Rational approximation with bounded denominator",
    "reallat:S3": "Volume growth at large diameter",
    "reallat:S4": "Integral classes on marked flop models",
    "lengths:S1": "Common length scales at typical centers",
    "lengths:S5": "Recovery of the lengths from volume growth",
    "density:S1": "The trace identity and corrected heat entropy",
    "lastdir:sec:statement": "The rank of the gradient matrix",
    "five:S1": "Rigidity and the radial equation",
    "fivep:S1": "The third Hodge minimum",
    "sweep:S6": "The period bounds in dimensions three and four",
    "nil:S1": "Frames and the vertical bracket",
    "nil:sec:cycles": "Recovery of the translation subgroup",
    "cyl3:S1": "Splitting over a compact surface",
    "ang:S1": "The angular space in a three-dimensional limit",
    "flux3:S1": "The dimension of the first torus",
    "flux3:S3": "A Poisson equation with gradient in the distinguished line",
    "dominant:S5": "The cone conjecture in the smooth simply connected case",
    "R:setup": "The reduction and the specialization inequality",
}


def once(text, old, new):
    if not old or text.count(old) != 1:
        raise ValueError(("Check source for editorial change", old[:80], text.count(old)))
    return text.replace(old, new)


def main_text(text):
    file = Path(__file__).with_name("transitions.tex").read_text(encoding="utf-8")
    fields = re.split(r"(?m)^% @(\w+)\n", file)[1:]
    if fields[::2] != list(OPENINGS):
        raise ValueError("Missing or reordered paragraph in transitions.tex")
    for name, paragraph in zip(fields[::2],fields[1::2]):
        prefix, end = OPENINGS[name]
        if text.count(prefix) != 1:
            raise ValueError(("Opening must be unique",name))
        start = text.index(prefix)
        stop = text.index("\n"+(end or ""),start)
        old = text[start:stop].rstrip()
        if re.search(r"\\(?:label|begin\{(?:theorem|lemma|proposition|corollary|proof|equation))", old+paragraph):
            raise ValueError(("Unexpected formal block",name))
        text = once(text, old, paragraph.strip())
    for label,title in HEADINGS.items():
        pattern = r"\\subsection\{[^\n]+?\}(?=\\label\{"+re.escape(label)+r"\})"
        text, n = re.subn(pattern, lambda m:r"\subsection{"+title+"}", text)
        if n != 1:
            raise ValueError(("Heading missing",label))
    # The proof of the Hodge assertion follows in the same paragraph. The
    # construction with a moving mark keeps its public source and locator.
    text = once(text, r"modulo torsion \cite{DegreeSupplements}. Indeed,",
                      r"modulo torsion. Indeed,")
    text = once(text, r"Following \cite[\S4]{OAI} and \cite[p.~37]{ConeResearch},",
                      r"Following \cite[\S4, Lemmas~4.4--4.6]{OAI},")
    text = once(text, "Here are two details about this convention. In dimension", "In dimension")
    for key in INTERNAL:
        if re.search(r"\\cite(?:\[[^]]*\])?\{[^}]*\b"+key+r"\b",text):
            raise ValueError("Unresolved source note "+key)
    return spell(text)
