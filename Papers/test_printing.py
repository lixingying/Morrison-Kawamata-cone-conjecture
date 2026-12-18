"""Read the visible text under the author links in all three PDF printings."""
import unittest

import pypdfium2 as pdfium

from Papers.check import Printing
from Papers.manuscripts import AUTHOR, EMAILS, REPOSITORY, REVIEW_TITLE, papers


class AuthorLinks(unittest.TestCase):
    def test_main_heading_levels_and_contents(self):
        edition = Printing(papers()["main"])
        def headings(page):
            sizes = {}
            def record(text, cm, tm, font, size):
                if font and "Bold" in font["/BaseFont"] and text.strip():
                    sizes[" ".join(text.split())] = size
            edition.reader.pages[page-1].extract_text(visitor_text=record)
            return sizes
        contents = headings(edition.dest["contents.0"])
        top = contents["Contents"]
        roots = [(1, "Introduction"), *[(p["page"], "Part " + p["number"] + ". " + p["title"])
                                       for p in edition.parts],
                 *[(h[3], h[2]) for h in edition.heads[-2:]]]
        for page, title in roots:
            self.assertEqual(headings(page)[title], top)
            self.assertIn(title, contents)
        sub = headings(edition.dest["section.12"])
        section = sub["12. Complex differentials and capacity"]
        self.assertGreater(top, section)
        self.assertGreater(section, sub["12.1. Rank at a Euclidean point"])

    def test_project_and_email_targets(self):
        for key, paper in papers().items():
            with self.subTest(paper=key), pdfium.PdfDocument(str(paper.pdf)) as doc:
                edition = Printing(paper)
                self.assertEqual(edition.reader.metadata.author, AUTHOR)
                note, = [p for kind, _, title, p, _ in edition.heads
                         if kind == "section" and title == paper.review_title]
                cover = " ".join(edition.text[1].split())
                self.assertRegex(cover, AUTHOR + r"\s+Abstract\.")
                disclosure = " ".join(edition.text[note].replace("\x02", "-").split())
                self.assertIn("OpenAI Codex (GPT-6.3 Astra) to develop the proofs", disclosure)
                self.assertNotRegex(disclosure, r"\bCodex\b(?! \(GPT-6\.3 Astra\))")
                self.assertIn("Independent AI reviewers (GPT-6.3 Astra and Claude Opus 5.5)", disclosure)
                self.assertEqual(disclosure.count("Claude Opus 5.5"), 1)
                self.assertIn("in several rounds", disclosure)
                self.assertIn("three separate rounds, Codex (GPT-6.3 Astra)", disclosure)
                self.assertIn("directed acyclic graph (DAG)", disclosure)
                self.assertIn("the full DAG", disclosure)
                self.assertEqual("interactive map (Proof.html)" in disclosure, key == "main")
                self.assertNotIn("Scripts also checked", disclosure)
                if key == "main":
                    self.assertEqual(paper.review_title, REVIEW_TITLE)
                    self.assertIn("Jihao Liu [98, Theorem 1.3] and the author independently", disclosure)
                    self.assertIn("The Git commit (not public at the time) containing the original manuscript "
                                  "is dated 14 December 2026 at 03:39:09.", disclosure)
                    for value in ("Beijing time (UTC+8)", "15 December 2026 at 10:14:51",
                                  "18 December 2026 at 01:30:27", "01:53:48 on the same day"):
                        self.assertIn(value, disclosure)
                    self.assertRegex(disclosure, r"GitHub repository [^.]+and an interactive map \(Proof\.html\)")
                    self.assertNotIn("77 arguments", disclosure)
                self.assertNotIn("peer review", disclosure)
                contact = " ".join(edition.text[edition.pages].split())
                self.assertIn("xingyinglimath@gmail.com, lixingying@westlake.edu.cn", contact)
                if key != "main":
                    self.assertEqual(paper.review_title, "AI assistance and review")
                    self.assertNotIn("Liu26", edition.bib)
                    entry, = (line for line in paper.bib.splitlines() if line.startswith(r"\bibitem{MK}"))
                    self.assertTrue(entry.endswith(", preprint."))
                links = []
                for n in sorted({note, edition.pages}):
                    page = doc[n-1]
                    text = page.get_textpage()
                    for ref in edition.reader.pages[n-1].get("/Annots", []):
                        obj = ref.get_object()
                        url = obj.get("/A", {}).get("/URI", "")
                        if url:
                            label = text.get_text_bounded(*map(float, obj["/Rect"]))
                            links.append((n, url, label.strip()))
                self.assertIn((note, REPOSITORY, "GitHub repository"), links)
                if key == "main":
                    self.assertIn((note, REPOSITORY + "/commit/74ab1beb77ff49fdf44b76170e758382d2d9a36d",
                                   "Git commit"), links)
                    self.assertIn((note, "https://jihaoliu.org/abs/2612.0044/", "LiuXiv"), links)
                    self.assertIn((note, "https://hexagonmath.org/2612.03531v1", "Hexagon"), links)
                for email in EMAILS:
                    self.assertIn((edition.pages, "mailto:" + email, email), links)


if __name__ == "__main__":
    unittest.main()
