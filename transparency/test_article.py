#!/usr/bin/env python3
"""Regression tests for the article links, headings and exported names."""
import io
import unittest
import zipfile

from run import (GITHUB, PROOF_TAG, ROOT, check_arithmetic, check_arxiv_sources, check_article, check_lemmas,
                 check_original_answer, check_project_links)


def article_inputs():
    paper = ROOT / "paper"
    return [f.read_text(encoding="utf-8") for f in
            (paper / "paper.tex", paper / "02_Step_law.tex", paper / "12_Formal_verification.tex")]


class ArticleTest(unittest.TestCase):
    def setUp(self):
        self.main, self.steps, self.formal = article_inputs()
        self.names = ["AbsoluteMoment.Atomic.theorem1", "AbsoluteMoment.Atomic.corollary1",
                      "AbsoluteMoment.Atomic.corollary2"]

    def test_upload_matches_sources(self):
        sources = {p.name: p for p in (ROOT / "paper").glob("*.tex")}
        check_arxiv_sources(ROOT / "paper/paper-arxiv.zip", sources)
        for extra, stale in [(True, False), (False, True)]:
            data = io.BytesIO()
            with zipfile.ZipFile(data, "w") as archive:
                for name, path in sources.items():
                    archive.writestr(name, b"old" if stale and name == "paper.tex" else path.read_bytes())
                if extra:
                    archive.writestr("unrelated.txt", b"")
            with self.assertRaises(ValueError):
                check_arxiv_sources(data, sources)

    def test_numbered_links(self):
        check_article(self.main, self.steps, self.formal, self.names)

    def test_local_targets(self):
        self.assertGreaterEqual(check_project_links(self.formal), 10)

    def test_reject_broken_paper_links(self):
        for before, after in ((GITHUB, GITHUB.replace("JALB-epsilon", "wrong-owner")),
                              (PROOF_TAG, "old-commit"),
                              ("/main/paper", "/old-commit/paper"),
                              (PROOF_TAG + "/lean", "main/lean"),
                              ("Counterexample.lean", "counterexample.lean"),
                              ("TraceTheorem.lean", "Missing.lean"),
                              ("/blob/", "/tree/"),
                              ("lean/Counterexample.lean", "lean/../README.md")):
            with self.subTest(before=before), self.assertRaises(ValueError):
                check_project_links(self.formal.replace(before, after, 1))

    def test_reject_number_drift(self):
        for name, kind, label in (("theorem1", "theorem", "thm:law"),
                                  ("corollary1", "corollary", "cor:sqrt"),
                                  ("corollary2", "corollary", "cor:sharp")):
            heading = r"\newtheorem{" + kind + "}{" + kind.title() + "}"
            cases = [
                (self.main.replace(heading, heading + "[section]"), self.steps, self.formal, self.names),
                (self.main, self.steps.replace(label, "changed"), self.formal, self.names),
                (self.main, self.steps, self.formal.replace(name + "}", "changed}"), self.names),
                (self.main, self.steps, self.formal.replace(label, "changed"), self.names),
                (self.main, self.steps, self.formal, [n for n in self.names if not n.endswith("." + name)]),
            ]
            for index, args in enumerate(cases):
                with self.subTest(result=name, case=index), self.assertRaises(ValueError):
                    check_article(*args)

    def test_reject_reordered_corollaries(self):
        swapped = self.steps.replace("cor:sqrt", "temp").replace("cor:sharp", "cor:sqrt")
        with self.assertRaises(ValueError):
            check_article(self.main, swapped.replace("temp", "cor:sharp"), self.formal, self.names)

    def test_reject_counter_override(self):
        for src in (r"\setcounter{corollary}{4}", r"\addtocounter{theorem}{1}"):
            with self.assertRaises(ValueError):
                check_article(self.main, src + self.steps, self.formal, self.names)

    def test_arithmetic_references(self):
        body = "\n".join((ROOT / "paper" / file).read_text(encoding="utf-8") for file in
                         ("11_Appendix_5_adic_integers.tex", "12_Formal_verification.tex"))
        guide = (ROOT / "lean/docs/ProofMap.md").read_text(encoding="utf-8")
        record = (ROOT / "transparency/formal/checked.txt").read_text(encoding="utf-8")
        check_arithmetic(body, guide, record)
        for index, marker in ((0, "Other_bases.md"), (0, "BaseFive.lean"), (0, "ZetaWeight.lean"),
                              (1, "two_jump_coverage"), (1, "grouped_fractions"),
                              (2, "BaseChoice.last_digit"), (2, "ZetaWeight.signed_weight")):
            args = [body, guide, record]
            args[index] = args[index].replace(marker, "missing")
            with self.subTest(marker=marker), self.assertRaises(ValueError):
                check_arithmetic(*args)
        row = next(s for s in record.splitlines() if s.startswith("'BaseChoice.digit_sum'"))
        with self.assertRaises(ValueError):
            check_arithmetic(body, guide, record + "\n" + row + "\n")

    def test_original_units_and_replay_record(self):
        log = (ROOT / "transparency/formal/checked.txt").read_text(encoding="utf-8")
        check_original_answer(log)
        for old in ("example_in_original_units :", "not_forced_gaussian :",
                    "'OriginalQuestion.not_forced_gaussian'", "ManuscriptAudit with --fresh"):
            with self.subTest(old=old), self.assertRaises(ValueError):
                check_original_answer(log.replace(old, "missing"))

    def test_lemma_tracking(self):
        body = "\n".join(f.read_text(encoding="utf-8")
                         for f in sorted((ROOT / "paper").glob("[01][0-9]_*.tex")))
        folder = ROOT / "transparency/formal"
        index = (folder / "NumberedLemmas.lean").read_text(encoding="utf-8")
        transcript = (folder / "checked.txt").read_text(encoding="utf-8")
        check_lemmas(self.main, body, index, transcript)
        for part, before, after in (
                (0, "{Lemma}[section]", "{Lemma}"),
                (1, "lem:side", "lem:missing"),
                (1, r"\section{", r"\section*{"),
                (1, r"\begin{lemma}", r"\begin{lemma}\begin{lemma}"),
                (2, "IntegerError.lemma8_1", "Missing"),
                (3, "'SectionNine.Layout.linear_bound'", "'Missing'"),
                (3, "BridgeAudit.independent_power :", "Missing :")):
            args = [self.main, body, index, transcript]
            args[part] = args[part].replace(before, after)
            with self.subTest(before=before), self.assertRaises(ValueError):
                check_lemmas(*args)

    def test_reject_repeated_heading(self):
        with self.assertRaises(ValueError):
            check_article(self.main, self.steps * 2, self.formal, self.names)


if __name__ == "__main__":
    unittest.main()
