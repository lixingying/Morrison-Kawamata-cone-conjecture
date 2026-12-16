"""Build the standalone HTML reading edition next to its companion PDF."""
import argparse
import base64
import hashlib
import json
import re
import subprocess
import zipfile
from html import unescape
from pypdf import PdfReader
import pypdfium2 as pdfium
from edition import HOME, ROOT, TEX, PDF, HTML, check, read_edition, rows, tex, anchors

MODULES = HOME / "node_modules"
KATEX = MODULES / "katex"
FONTS = MODULES / "@fontsource-variable"


def encoded(path):
    return base64.b64encode(path.read_bytes()).decode("ascii")


def styles():
    def embed(m):
        data = encoded(KATEX / "dist" / m[1])
        return 'src:url(data:font/woff2;base64,' + data + ') format("woff2")'

    css = (KATEX / "dist/katex.min.css").read_text()
    css, count = re.subn(r"src:url\((fonts/[^)]+\.woff2)\)[^}]*", embed, css)
    check(count == 20 and "url(fonts/" not in css, "Missing KaTeX fonts")
    for package, family, style in [("source-serif-4", "Source", "normal"),
                                   ("source-serif-4", "Source", "italic"),
                                   ("inter", "Inter", "normal")]:
        data = encoded(FONTS / package / "files" / f"{package}-latin-wght-{style}.woff2")
        css += ('@font-face{font-family:' + family + ';font-style:' + style +
                ';font-weight:100 900;font-display:swap;src:url(data:font/woff2;base64,' +
                data + ') format("woff2")}\n')
    return css + "\n" + (HOME / "style.css").read_text()


def page_numbers(chapters, locations):
    """Match exact destinations and proof openings to physical PDF pages.

    A delayed proof can start many pages after its statement. The LaTeX
    proof environment has no bookmark, so match its typeset heading in
    reading order and stop if even one title differs.
    """
    reader = PdfReader(PDF)
    destinations = reader.named_destinations
    pages = {dest: reader.get_destination_page_number(destinations[dest]) + 1
             for dest in locations if dest in destinations}
    pages["route"] = reader.get_destination_page_number(destinations["chapter*.1"]) + 1
    headings = []
    for chapter in chapters.values():
        headings.extend(re.findall(r'<section class="proof" id="([^"]+)"><div class="proof-title">(.*?)</div>',
                                   chapter["html"]))
    physical = []
    with pdfium.PdfDocument(str(PDF)) as pdf:
        for i, page in enumerate(pdf, 1):
            lines = page.get_textpage().get_text_bounded().splitlines()
            for line in lines:
                if line.startswith(("Proof.", "Proof of ", "Proof from ", "Conclusion of ",
                                    "Conclusion for ", "Completion of ")):
                    physical.append((i, " ".join(line.split())))
    check(len(headings) == len(physical), ("Proof heading count", len(headings), len(physical)))
    for (key, html), (number, line) in zip(headings, physical):
        title = " ".join(unescape(re.sub(r"<[^>]*>", "", html)).split()) + "."
        check(line.startswith(title), ("Proof heading", number, key, title, line[:70]))
        pages[key] = number
    check(set(pages) == set(locations), ("PDF targets missing", set(locations) - set(pages)))
    check(all(1 <= p <= len(reader.pages) for p in pages.values()), "Out of range page number")
    print(f"Matched {len(pages)} anchors to PDF pages, including {len(headings)} proof openings.")
    return pages


def verify(data):
    chapters = data["chapters"]
    results = data["nodes"]
    locations = {}
    links = []
    excerpts = {}
    for chapter in chapters.values():
        for match in re.finditer(r'<section class="(?:proof|result)" id="([^"]+)">(.*?)</section>',
                                 chapter["html"], re.S):
            excerpts[match[1]] = set(re.findall(r'href="#read/([^"]+)"', match[2]))
    for key, chapter in chapters.items():
        content = chapter["html"]
        for dest in [chapter["dest"], *re.findall(r' id="([^"]+)"', content)]:
            check(dest not in locations, ("Duplicate anchor", dest))
            locations[dest] = key
        links.extend(re.findall(r'href="#read/([^"]+)"', content))
        numbers = sorted(int(i) for i in re.findall(r'data-m="(\d+)"', content))
        check(numbers == list(range(len(chapter["math"]))), ("Math missing", key))
        check(not re.search(r"\\[A-Za-z]|(?:\ue000|\ue002)", content), ("Markup leak", key))
    for target in links:
        check(target in locations, ("Missing anchor", target))
    labels, bib, _ = anchors()
    check(all(d in locations or d == "chapter*.1" for _, _, d in labels.values()), "Unmapped label")
    check(all(("cite." + k) in locations for k in bib), "Unmapped reference")
    for k, result in results.items():
        check(locations["theorem." + k] == result["ch"], ("Misplaced result", k))
        check(result["proofs"] or result.get("start"), ("Missing proof route", k))
        for dest in result["proofs"] + ([result["start"]] if "start" in result else []):
            check(locations[dest] == result["ch"], (k, dest))
        for other, (source, target) in result["uses"].items():
            check(locations[source] == result["ch"] and locations[target] == results[other]["ch"],
                  ("Citation location", k, other))
            check(target in excerpts[source], ("No link at evidence location", source, target))
    pairs = set()
    for item in data["reading"]:
        a, b = item["first"], item["second"]
        check(a in results and b in results and item["anchor"] in locations, item)
        edge = tuple(sorted([a, b]))
        check(a != b and edge not in pairs, item)
        check(a not in results[b]["uses"] and b not in results[a]["uses"], item)
        pairs.add(edge)
    touched = {item for pair in pairs for item in pair}
    for key, result in results.items():
        if result["uses"]:
            touched.update([key, *result["uses"]])
    check(touched == set(results), ("Unconnected results", set(results) - touched))
    for module in data["lean"]:
        check(module["result"] in results and module["source"].strip(), module["module"])
    data["locations"] = locations
    data["pagesAt"] = page_numbers(chapters, locations)
    for node in results.values():
        check(data["pagesAt"]["theorem." + node["id"]] == node["page"], node["id"])
    print(f"{len(chapters)} reading sections, {len(locations)} anchors, {len(links)} links, "
          f"{len(results)} results and {len(pairs)} editorial connections.")
    subprocess.run(["node", "math-check.cjs"], cwd=HOME, check=True,
                   input=json.dumps({"chapters": chapters}), text=True)


def contents():
    check(PDF.is_file(), "Run python3 Complete/build.py first")
    chapters, nodes = read_edition()
    date = re.search(r"\\newcommand\{\\editiondate\}\{([^}]+)\}", tex("volume"))[1]
    aux = (TEX / (PDF.stem + ".aux")).read_text()
    pages = int(re.search(r"\\@abspage@last\{(\d+)\}", aux)[1])
    lean = rows("lean.tsv")
    modules = {row["module"] for row in lean}
    check(len(modules) == len(lean), "Repeated Lean source")
    for row in lean:
        row["source"] = (ROOT / "Review" / (row["module"] + ".lean")).read_text()
        imports = re.findall(r"^import (\w+)\s*$", row["source"], re.M)
        row["imports"] = [name for name in imports if name != "Mathlib"]
        check(set(row["imports"]) <= modules, ("Missing Lean companion", row["module"]))
    data = dict(chapters=chapters, nodes=nodes, reading=rows("reading.tsv"),
                pdf=PDF.name, sha256=hashlib.sha256(PDF.read_bytes()).hexdigest(),
                date=date, pages=pages, lean=lean,
                toolchain=(ROOT / "Review/lean-toolchain").read_text().strip(),
                licenses={p.name: (p / "LICENSE").read_text() for p in
                          (KATEX, FONTS / "inter", FONTS / "source-serif-4")})
    verify(data)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the local draft without rewriting it")
    parser.add_argument("--zip", action="store_true", help="also create a portable folder archive")
    opts = parser.parse_args()
    data = contents()
    for js in ["app.js", "map.js"]:
        subprocess.run(["node", "--check", js], cwd=HOME, check=True)
    text = (HOME / "index.html").read_text()
    katex = (KATEX / "dist/katex.min.js").read_text()
    # No remote source maps, network requests or absolute file system paths.
    katex = re.sub(r"(?m)^//# sourceMappingURL=.*", "", katex)
    payload = json.dumps(data, separators=(",", ":"), ensure_ascii=False).replace("<", "\\u003c")
    for token, value in [("CSS", styles()), ("KATEX", katex), ("MAP", (HOME / "map.js").read_text()),
                         ("APP", (HOME / "app.js").read_text()), ("EDITION", payload)]:
        check(text.count("@@" + token + "@@") == 1, token)
        check("</script" not in value.lower(), ("Unescaped script closing tag", token))
        text = text.replace("@@" + token + "@@", value)
    check("/Users/" not in text and "/private/tmp/" not in text, "Local path in site")
    if opts.check:
        check(HTML.is_file() and HTML.read_text() == text, "Run python3 Website/build.py to refresh the draft")
    else:
        HTML.write_text(text)
    print(f"{HTML} · {HTML.stat().st_size:,} bytes · {data['pages']} pages · PDF SHA-256 {data['sha256']}")
    if opts.zip:
        with zipfile.ZipFile(ROOT / "Threefold-Reading-Edition.zip", "w", zipfile.ZIP_DEFLATED) as archive:
            for path in [HTML, PDF]:
                archive.write(path, path.name)


if __name__ == "__main__":
    main()
