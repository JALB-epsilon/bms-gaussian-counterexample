#!/usr/bin/env python3
"""Regression tests for the article links, headings and exported names."""
import unittest

from run import ROOT, check_article


def article_inputs():
    paper = ROOT / "paper"
    return [f.read_text(encoding="utf-8") for f in
            (paper / "paper.tex", paper / "02_Step_law.tex", paper / "12_Formal_verification.tex")]


class ArticleTest(unittest.TestCase):
    def setUp(self):
        self.main, self.steps, self.formal = article_inputs()
        self.names = ["AbsoluteMoment.Atomic.theorem1", "AbsoluteMoment.Atomic.corollary1"]

    def test_numbered_links(self):
        check_article(self.main, self.steps, self.formal, self.names)

    def test_reject_number_drift(self):
        for name, kind, label in (("theorem1", "theorem", "thm:law"),
                                  ("corollary1", "corollary", "cor:sqrt")):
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

    def test_reject_repeated_heading(self):
        with self.assertRaises(ValueError):
            check_article(self.main, self.steps * 2, self.formal, self.names)


if __name__ == "__main__":
    unittest.main()
