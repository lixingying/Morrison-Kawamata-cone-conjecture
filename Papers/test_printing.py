"""Read the visible text under the author links in all three PDF printings."""
import unittest

import pypdfium2 as pdfium

from Papers.check import Printing
from Papers.manuscripts import AUTHOR, EMAILS, REPOSITORY, REVIEW_TITLE, papers


class AuthorLinks(unittest.TestCase):
    def test_project_and_email_targets(self):
        for key, paper in papers().items():
            with self.subTest(paper=key), pdfium.PdfDocument(str(paper.pdf)) as doc:
                edition = Printing(paper)
                self.assertEqual(edition.reader.metadata.author, AUTHOR)
                note, = [p for kind, _, title, p, _ in edition.heads
                         if kind == "section" and title == REVIEW_TITLE]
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
                    self.assertRegex(disclosure, r"GitHub repository [^.]+and an interactive map \(Proof\.html\)")
                    self.assertNotIn("77 arguments", disclosure)
                self.assertNotIn("peer review", disclosure)
                contact = " ".join(edition.text[edition.pages].split())
                self.assertIn("xingyinglimath@gmail.com, lixingying@westlake.edu.cn", contact)
                if key != "main":
                    entry, = (line for line in paper.bib.splitlines() if line.startswith(r"\bibitem{MK}"))
                    self.assertTrue(entry.endswith(", preprint."))
                links = []
                for n in sorted({note, edition.pages}):
                    page = doc[n-1]
                    text = page.get_textpage()
                    for ref in edition.reader.pages[n-1].get("/Annots", []):
                        obj = ref.get_object()
                        url = obj.get("/A", {}).get("/URI", "")
                        if url == REPOSITORY or url.startswith("mailto:"):
                            label = text.get_text_bounded(*map(float, obj["/Rect"]))
                            links.append((n, url, label.strip()))
                self.assertIn((note, REPOSITORY, "GitHub repository"), links)
                for email in EMAILS:
                    self.assertIn((edition.pages, "mailto:" + email, email), links)


if __name__ == "__main__":
    unittest.main()
