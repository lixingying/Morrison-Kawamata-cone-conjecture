"""Build the standalone HTML reading edition next to its companion PDF."""
import argparse
import base64
import hashlib
from html import escape
import json
import re
import subprocess
import zipfile
from edition import HOME, check
from paper import PDF, HTML, read_paper
from Papers.manuscripts import AFFILIATION, EMAILS, REPOSITORY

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


def page_numbers(edition, locations):
    """Use exact PDF destinations, including the separately anchored proof headings."""
    pages = {k:edition.dest[k] for k in locations if k in edition.dest}
    pages["route"] = edition.dest[edition.labels["ch:route"][2]]
    check(set(pages) == set(locations), ("PDF targets missing", set(locations) - set(pages)))
    print(f"Matched {len(pages)} reader anchors to PDF pages.")
    return pages


def verify(data, edition):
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
        part = chapter.get("part")
        header = [chapter["dest"]]
        if part and part["first"] == key:
            header.append(part["dest"])
        for dest in [*header, *re.findall(r' id="([^"]+)"', content)]:
            check(dest not in locations, ("Duplicate anchor", dest))
            locations[dest] = key
        links.extend(re.findall(r'href="#read/([^"]+)"', content))
        numbers = sorted(int(i) for i in re.findall(r'data-m="(\d+)"', content))
        check(numbers == list(range(len(chapter["math"]))), ("Math missing", key))
        check(not re.search(r"\\[A-Za-z]|(?:\ue000|\ue002)", content), ("Markup leak", key))
    for target in links:
        check(target in locations, ("Missing anchor", target))
    labels, bib = edition.labels, edition.bib
    check(all(d in locations or d == labels["ch:route"][2] for _, _, d in labels.values()), "Unmapped label")
    check(all(("cite." + k) in locations for k in bib), "Unmapped reference")
    for k, result in results.items():
        check(locations["theorem." + k] == result["ch"], ("Misplaced result", k))
        check(result["proofs"] or result.get("start"), ("Missing proof route", k))
        for dest in result["proofs"] + ([result["start"]] if "start" in result else []):
            check(locations[dest] == ("26" if k == "A" else result["ch"]), (k, dest))
        for other, (source, target) in result["uses"].items():
            check(source in ["theorem." + k, *result["proofs"]] and locations[target] == results[other]["ch"],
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
    data["locations"] = locations
    data["pagesAt"] = page_numbers(edition, locations)
    for part in edition.parts:
        check(locations[part["dest"]] == part["first"] and
              data["pagesAt"][part["dest"]] == part["page"], ("Part mismatch",part["number"]))
        check('href="#read/'+part["dest"]+'"' in chapters["0"]["html"],
              ("Missing link in the introduction",part["number"]))
    for node in results.values():
        check(data["pagesAt"]["theorem." + node["id"]] == node["page"], node["id"])
    print(f"{len(chapters)} reading sections, {len(locations)} anchors, {len(links)} links, "
          f"{len(results)} results and {len(pairs)} editorial connections.")
    subprocess.run(["node", "math-check.cjs"], cwd=HOME, check=True,
                   input=json.dumps({"chapters": chapters}), text=True)


def contents():
    check(PDF.is_file(), "Run python3 Papers/build.py first")
    edition, chapters, nodes, reading = read_paper()
    data = dict(chapters=chapters, nodes=nodes, reading=reading, order=list(chapters),
                pdf=PDF.name, sha256=hashlib.sha256(PDF.read_bytes()).hexdigest(),
                pages=edition.pages, author=edition.reader.metadata.author,
                affiliation=AFFILIATION, emails=EMAILS, repository=REPOSITORY,
                licenses={p.name: (p / "LICENSE").read_text() for p in
                          (KATEX, FONTS / "inter", FONTS / "source-serif-4")})
    verify(data, edition)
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
    for token, value in [("AUTHOR", escape(data["author"])), ("AFFILIATION", escape(data["affiliation"])),
                         ("CSS", styles()), ("KATEX", katex), ("MAP", (HOME / "map.js").read_text()),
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
        import sys
        subprocess.run([sys.executable, "Review/recheck.py", "--check-final"], cwd=HOME.parent, check=True)
        with zipfile.ZipFile(HTML.parent / "Threefold-Reading-Edition.zip", "w", zipfile.ZIP_DEFLATED) as archive:
            for path in [HTML, PDF]:
                archive.write(path, path.name)


if __name__ == "__main__":
    main()
