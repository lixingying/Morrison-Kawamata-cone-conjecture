"""Check pagination, internal links and coverage of the assembled PDF.

Run after build.py with pypdf and pypdfium2 installed. This checks the edition,
not the validity of the mathematical arguments.
"""
import re
from collections import Counter
from pathlib import Path
from pypdf import PdfReader
import pypdfium2 as pdfium
from build import BUILD, PDF, NAME, NOTES, ROOT, SMOOTH


def require(ok, message):
    if not ok:
        raise ValueError(message)


def source_counts():
    order = (SMOOTH / "order.tex").read_text()
    files = [SMOOTH / name for name in re.findall(r"\\input\{([^}]+)\}", order)]
    files += [ROOT / "Review" / (name + ".tex") for name in NOTES.values()]
    counts = Counter()
    for file in files:
        text = file.read_text()
        counts.update(re.findall(r"\\begin\{([^}]+)\}", text))
    return counts


def main():
    require(PDF.read_bytes() == (BUILD / PDF.name).read_bytes(), "Different release and build PDFs")
    doc = PdfReader(PDF)
    pdf = pdfium.PdfDocument(str(PDF))
    pages = len(doc.pages)
    destinations = {k: doc.get_destination_page_number(v) + 1
                    for k, v in doc.named_destinations.items()}
    require(all(1 <= v <= pages for v in destinations.values()), "Invalid destination")
    bodies = {}
    links = Counter()
    for number, pg in enumerate(doc.pages, 1):
        require(destinations[f"page.{number}"] == number, f"Page number mismatch on {number}")
        text = pdf[number-1].get_textpage().get_text_bounded()
        require(len(text.strip()) > 100, f"Nearly empty page {number}")
        bodies[number] = re.sub(r"\s+", " ", text)
        for annotation in pg.get("/Annots", []):
            item = annotation.get_object()
            if item["/Subtype"] != "/Link":
                continue
            action = item["/A"]
            links[action["/S"]] += 1
            if action["/S"] == "/GoTo":
                require(action["/D"] in destinations, (number, action))
            else:
                require(action["/S"] == "/URI" and action["/URI"].startswith("https://"),
                        (number, action))
    aux = (BUILD / (NAME + ".aux")).read_text()
    toc = (BUILD / (NAME + ".toc")).read_text()
    refs = re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}.*\}\{([^{}]+)\}\{.*\}\}$", aux, re.M)
    require(len(refs) == aux.count(r"\newlabel{"), "Unparsed label")
    for key, num, page, dest in refs:
        require(destinations[dest] == int(page), (key, num, page, dest, destinations[dest]))
    contents = re.findall(r"^\\contentsline \{(\w+)\}.*\}\{(\d+)\}\{([^}]+)\}", toc, re.M)
    require(len(contents) == toc.count(r"\contentsline "), "Unparsed contents entry")
    for level, page, dest in contents:
        require(destinations[dest] == int(page), (level, page, dest))
    kinds = ("Theorem", "Corollary", "Proposition", "Lemma")
    counts = source_counts()
    results = {d for d in destinations if d.startswith("theorem.")}
    require(len(results) == sum(counts[k.lower()] for k in kinds), "Result count mismatch")
    require(results == {d for *_, d in refs if d.startswith("theorem.")}, "Unlabelled result")
    for key in sorted(results):
        number = key.split(".", 1)[1]
        page = destinations[key]
        require(any(f"{kind} {number}" in bodies[page] for kind in kinds), (key, page))
    require(sum(k.startswith("chapter.") for k in destinations) == 28, "Chapter count")
    require(sum(k.startswith("cite.") for k in destinations) == aux.count(r"\bibcite{"), "Bibliography")
    print(f"{pages} pages, {len(results)} numbered statements, {len(refs)} labels, "
          f"{len(contents)} contents entries, {len(destinations)} destinations")
    print(f"{links['/GoTo']} working internal links, {links['/URI']} HTTPS links (syntax only)")


if __name__ == "__main__":
    main()
