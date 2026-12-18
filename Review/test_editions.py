"""Mutate the three printings and the frozen migration in memory only."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import articles
import abstracts
import migration
import recheck
from Papers.manuscripts import BIB
from test_routes import walk


class Editions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files, cls.labels = articles.current()
        cls.data = articles.dependencies(cls.files, cls.labels)[0]
        cls.events = [recheck.parse(s) for s in recheck.JOURNAL.read_text().splitlines()]
        cls.base = recheck.replay(cls.data, cls.events)
        cls.front = abstracts.inspect(cls.files, cls.base, recheck.parse)

    def revise(self, files):
        data = articles.dependencies(files, self.labels)[0]
        review = recheck.replay(data, self.events)
        return review, abstracts.inspect(files, review, recheck.parse)

    def change(self, paper, old, new):
        self.assertIn(old, self.files[paper])
        return {**self.files, paper: self.files[paper].replace(old, new, 1)}

    def test_editorial_fields_never_enter_a_mathematical_version(self):
        edits = [(r"\author{Xingying Li}", r"\author{Another Name}"),
                 ("Department of Artificial Intelligence", "Department of  Artificial Intelligence"),
                 ("xingyinglimath@gmail.com", "contact@example.org"),
                 (r"\date{}", r"\date{December 18, 2026}"),
                 (r"\date{}", r"\date{\today}"),
                 ("Opus 5.5", "Opus 5.5 "),
                 (r"\documentclass[11pt]", r"\documentclass[12pt]"),
                 (r"\vskip-10pt", r"\vskip-8pt"),
                 ("textwidth=6.25in", "textwidth=6.21in")]
        for old, new in edits:
            with self.subTest(field=old):
                files = {p: t.replace(old, new) for p,t in self.files.items()}
                review, report = self.revise(files)
                self.assertEqual(review.version, self.base.version)
                self.assertEqual(review.state, self.base.state)
                self.assertEqual(review.changes, self.base.changes)
                for paper in files:
                    self.assertNotEqual(report[paper]["display"], self.front[paper]["display"])
                    self.assertEqual(report[paper]["template"], self.front[paper]["template"])

    def test_only_the_internal_print_date_is_editorial(self):
        entry = dict(BIB.findall(self.files["S"]))["MK"]
        dated = self.change("S", entry, entry.removesuffix(".") + ", December 17, 2026.")
        self.assertEqual(self.revise(dated)[0].version, self.base.version)
        for changed in (entry.replace("https://", "https://example.org/"),
                        entry.replace("preprint.", "preprint, v2.")):
            with self.subTest(changed=changed):
                altered = articles.dependencies(self.change("S", entry, changed), self.labels)[0]
                keys = {k for k in self.data[5] if altered[5][k] != self.data[5][k]}
                self.assertIn("S.3", keys)
                self.assertTrue(all(self.data[0][k]["loc"].startswith("S:") for k in keys))

    def test_typesetting_commands_are_matched_in_full(self):
        for changed in (r"\clearpage\newcommand{\Unexpected}{X}", r"\clearpage\def\Mov{X}"):
            with self.subTest(replacement=changed):
                files = self.change("main", r"\clearpage\thispagestyle{plain}", changed)
                data = articles.dependencies(files, self.labels)[0]
                self.assertEqual({k for k in self.data[5] if self.data[5][k] != data[5][k]},
                                 {k for k,v in data[0].items() if v["loc"].startswith("main:")})

    def test_credit_is_limited_to_the_author_note(self):
        files = self.change("main", "not public at the time", "then private")
        review, report = self.revise(files)
        self.assertEqual(review.version, self.base.version)
        self.assertNotEqual(report["main"]["display"], self.front["main"]["display"])
        for old, new in ((r"\cite[Theorem~1.3]{Liu26}", r"\cite[Theorem~1.4]{Liu26}"),
                         ("LiuXiv:2612.0044", "LiuXiv:2612.9999"),
                         ("All times below", r"\cite{GT} All times below"),
                         ("All times below", r"\def\Mov{X} All times below")):
            with self.subTest(edit=new), self.assertRaisesRegex(ValueError, "citation"):
                self.revise(self.change("main", old, new))
        # Move the same citation from the attribution into the proof of A.
        text = self.files["main"]
        start = text.index("\\par\\smallskip\n  Jihao Liu")
        end = text.index(r"\par\endgroup}", start)
        moved = (text[:start] + text[end:]).replace(
            "Applying that theorem to", r"Applying that theorem \cite[Theorem~1.3]{Liu26} to")
        data, _, cites = articles.dependencies({**self.files, "main": moved}, self.labels)
        self.assertEqual([c[2:] for c in cites if c[3] == "Liu26"], [("Pairs-R", "Liu26", "Theorem~1.3")])
        self.assertNotEqual(data[5]["Pairs-R"], self.data[5]["Pairs-R"])

    def test_each_abstract_is_a_separate_consumer(self):
        for p, old, new in [("main", "P^3=1", "P^3=2"), ("S", "a finite-index", "every"),
                            ("Q", "we reduce finiteness", "we prove finiteness")]:
            with self.subTest(paper=p):
                files = self.change(p, old, new)
                audit, report = self.revise(files)
                self.assertEqual(audit.version, self.base.version)
                self.assertEqual(audit.changes, self.base.changes)
                self.assertEqual(report[p]["template"]["support_sha256"],
                                 self.front[p]["template"]["support_sha256"])
                self.assertNotEqual(report[p]["template"]["abstract_sha256"],
                                    self.front[p]["template"]["abstract_sha256"])
                for other in files.keys() - {p}:
                    self.assertEqual(report[other], self.front[other])
                with self.assertRaises(ValueError):
                    abstracts.check(report)

    def test_introduction_and_abstract_are_distinct_even_on_the_same_page(self):
        for paper, old, key in [("main", "A flop identifies", "Claim"),
                                ("S", "A flop of a special fiber", "MapSetup"),
                                ("Q", "Following Li and Li", "TargetSetup")]:
            with self.subTest(paper=paper):
                files = self.change(paper, old, old + " test")
                audit, report = self.revise(files)
                changed = {k for k in self.base.version if audit.version[k] != self.base.version[k]}
                self.assertEqual(changed, recheck.downstream(self.data[3], {key}))
                self.assertEqual(report[paper]["status"], "blocked")

    def test_commands_cannot_escape_the_mathematical_context(self):
        for field in (r"\author{Xingying Li}", "Opus 5.5", r"\begin{document}"):
            with self.subTest(field=field):
                macro = r"\newcommand{\Unexpected}{\operatorname{Mov}}"
                text = macro + "\n" + field if field == r"\begin{document}" else field[:-1] + macro + field[-1]
                data = articles.dependencies(self.change("main", field, text), self.labels)[0]
                dirty = {k for k in self.data[5] if data[5][k] != self.data[5][k]}
                self.assertEqual(dirty, {k for k,n in data[0].items() if n["loc"].startswith("main:")})
        for tex in [r"\renewcommand{\Mov}{X}", r"\input{file}", r"\cite{GT}", r"\ref{main:theorem}",
                    r"^^5cdef", r"}{", r"\end{abstract}"]:
            with self.subTest(tex=tex), self.assertRaisesRegex(ValueError, "abstract"):
                self.revise(self.change("main", "We study", tex + " We study"))

    def test_reading_a_display_value_makes_it_a_mathematical_input(self):
        marker = r"\begin{document}"
        context = self.change("main", marker, r"\newcommand{\Test}{\paperdate}" + "\n" + marker)
        def dated(day):
            return {**context, "main": context["main"].replace(
                marker, r"\newcommand{\paperdate}{" + day + "}\n" + marker)}
        first = articles.dependencies(dated("Monday"), self.labels)[0]
        second = articles.dependencies(dated("Tuesday"), self.labels)[0]
        self.assertNotEqual(first[5]["Pairs-R"], second[5]["Pairs-R"])

    def test_summary_notes_require_all_results_and_reasons(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            template = self.front["main"]["template"]
            blank = dict(template, date="2000-01-01", reviewer="Test fixture", outcome="aligned")
            for test in (blank, dict(blank, checks={"Pairs-R": "Partial only"})):
                (root / "Abstract-main.json").write_text(recheck.encode(test))
                report = abstracts.inspect(self.files, self.base, recheck.parse, root)
                self.assertNotEqual(report["main"]["status"], "aligned")
                with self.assertRaises(ValueError):
                    abstracts.check(report)

    def test_frozen_prefix_cannot_authorize_another_journal_or_mapping(self):
        original = self.events[:migration.SIGNED]
        self.assertIsNotNone(migration.versions(original))
        self.assertIsNone(migration.versions(original[:-1]))
        modified = deepcopy(original)
        modified[-1]["argument"] += "!"
        self.assertIsNone(migration.versions(modified))
        with patch.object(articles, "table", return_value=[{"key": "1.1", "v2": "0"*64}]):
            with self.assertRaisesRegex(ValueError, "migration table"):
                migration.versions(original)

    def test_post_migration_registration_and_revert_do_not_restore_passes(self):
        # Rebuild the registered graph even in a checkout with new obligations.
        versions = migration.versions(self.events)
        log = self.events[:migration.SIGNED]
        checks = {}
        for event in log:
            checks.update(event.get("requirements", {}))
        graph = {k:v["inputs"] for k,v in checks.items()}
        up = articles.closure(graph)
        original = ({}, graph, list(up), up, checks, versions, [])
        reviewed = recheck.replay(original, log)
        reviewed.final_check()
        self.assertEqual(reviewed.history.last, recheck.History(
            e for e in log if "batch" not in e).last)
        reverse = {k:set() for k in reviewed.graph}
        for k, deps in reviewed.graph.items():
            for d in deps:
                reverse[d].add(k)
        affected = walk(reverse, "20.9")
        changed = (*original[:5], {**versions, "20.9": recheck.digest("new hypothesis")}, [])
        for data in (changed, original):
            v = recheck.replay(data, log)
            self.assertEqual(v.dirty, {"20.9"})
            log += v.changes + [recheck.registration(v.next_number, v.changes, data[4])]
            v = recheck.replay(data, log)
            self.assertTrue(v.history.changed_since_round)
            self.assertEqual(set(v.unfinished()), affected)
            self.assertTrue(all(v.state[k] == "stale" for k in affected))
            with self.assertRaises(ValueError):
                v.final_check()

    def test_section_8_4_release_is_confined_to_the_reviewed_revision(self):
        # Reconstruct the historical version even after later edits.
        log = self.events[:2606]
        ids = dict(migration.versions(log))
        checks = {}
        for event in log:
            checks.update(event.get("requirements", {}))
        ids["HodgeNorm"] = log[migration.SIGNED]["content"]
        graph = {k:v["inputs"] for k,v in checks.items()}
        up = articles.closure(graph)
        data = ({}, graph, list(up), up, checks, ids, [])
        approved = recheck.replay(data, log)
        self.assertTrue(approved.history.changed_since_round)
        self.assertTrue(approved.scoped_release)
        self.assertEqual(set(approved.batches[2588][2]), {e["key"] for e in log[-11:]})
        approved.final_check()

        # The same text with an incomplete batch, a new edit with the same
        # graph, and even one more valid decision must not reuse the approval.
        missing = recheck.replay(data, log[:-1])
        changed = (*data[:5], {**ids, "HodgeNorm": recheck.digest("changed cone")}, [])
        edited = recheck.replay(changed, log)
        self.assertEqual(set(edited.unfinished()), approved.batches[2588][2])
        for item in (missing, edited):
            self.assertFalse(item.scoped_release)
            with self.assertRaisesRegex(ValueError, "Incomplete current"):
                item.final_check()
        extra = dict(approved.history.last["Pairs-R"],
                     previous=approved.history.previous("Pairs-R"), reviewer="In-memory test")
        later = recheck.replay(data, log + [extra])
        later.require_complete()
        self.assertFalse(later.scoped_release)
        with self.assertRaisesRegex(ValueError, "full new round"):
            later.final_check()

    def test_new_decision_also_expires_the_corresponding_abstract(self):
        if self.base.changes or self.base.unfinished():
            self.skipTest("This test needs a completed mathematical review")
        note = deepcopy(self.base.history.last["Pairs-R"])
        note.update(previous=self.base.history.previous("Pairs-R"),
                    reviewer="In-memory test", argument="Reassessment fixture")
        revised = recheck.replay(self.data, self.events + [note])
        report = abstracts.inspect(self.files, revised, recheck.parse)
        self.assertFalse(revised.unfinished())
        self.assertNotEqual(self.front["main"]["template"]["support_sha256"],
                            report["main"]["template"]["support_sha256"])
        self.assertEqual(self.front["Q"], report["Q"])
        self.assertEqual(self.front["S"], report["S"])
        with self.assertRaises(ValueError):
            abstracts.check(report)


if __name__ == "__main__":
    unittest.main()
