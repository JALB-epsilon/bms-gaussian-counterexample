"""Coverage tests for external.py. Run with python3 tools/test_external.py."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest

if __package__:
    from .external import LEAN_COMMIT, REQUIRED_ROOTS, check_export, check_roots
else:
    from external import LEAN_COMMIT, REQUIRED_ROOTS, check_export, check_roots


class CoverageTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "sample.ndjson"
        self.names = sorted(REQUIRED_ROOTS) + ["Sample.κ"]
        self.records = [{"meta": {"lean": {"githash": LEAN_COMMIT},
                                  "format": {"version": "3.1.0"}}}]
        # Synthetic declaration headers exercise only the coverage scan.
        indices = {(): 0}
        for name in self.names:
            prefix = ()
            for part in name.split("."):
                child = prefix + (part,)
                if child not in indices:
                    indices[child] = len(indices)
                    self.records.append({"in": indices[child],
                                         "str": {"pre": indices[prefix], "str": part}})
                prefix = child
            self.records.append({"thm": {"name": indices[prefix], "type": 0, "value": 1}})

    def scan(self):
        self.path.write_bytes(b"".join(json.dumps(r).encode() + b"\n" for r in self.records))
        return check_export(self.path, self.names)

    def test_complete(self):
        report = self.scan()
        self.assertEqual(report["exported_roots"], len(self.names))
        self.assertEqual(report["sha256"], hashlib.sha256(self.path.read_bytes()).hexdigest())

    def test_numbered_results_required_before_export(self):
        for result in ("theorem1", "corollary1", "corollary2", "PaperLaw.limsup_charFun",
                       "theorem1_of_three_lemmas",
                       "theorem1_of_harmonics", "theorem1_of_band_estimates"):
            with self.subTest(result=result):
                roots = [name for name in self.names if name != "AbsoluteMoment.Atomic." + result]
                with self.assertRaisesRegex(ValueError, "Missing required public roots.*" + result):
                    check_roots(roots)

    def test_statement_equivalence_required_before_export(self):
        roots = [name for name in self.names if name != "MathlibWalkAudit.check_theorem1_iff"]
        with self.assertRaisesRegex(ValueError, "Missing required public roots.*check_theorem1_iff"):
            check_roots(roots)

    def test_complete_line_truncation(self):
        self.records.pop()  # The name is still present, its theorem is gone.
        with self.assertRaisesRegex(ValueError, "Missing 1 exported theorem.*Sample.κ"):
            self.scan()

    def test_definition_does_not_count(self):
        self.records[-1] = {"def": self.records[-1]["thm"]}
        with self.assertRaisesRegex(ValueError, "Missing 1 exported theorem"):
            self.scan()

    def test_proof_value_required(self):
        del self.records[-1]["thm"]["value"]
        with self.assertRaisesRegex(ValueError, "Incomplete theorem"):
            self.scan()

    def test_duplicate_record(self):
        self.records.append(self.records[-1])
        with self.assertRaisesRegex(ValueError, "Duplicate theorem"):
            self.scan()

    def test_string_with_dot_is_one_component(self):
        self.records[-2]["str"] = {"pre": 0, "str": "Sample.κ"}
        with self.assertRaisesRegex(ValueError, "Missing 1 exported theorem"):
            self.scan()

    def test_wrong_lean_commit(self):
        self.records[0]["meta"]["lean"]["githash"] = "wrong"
        with self.assertRaisesRegex(ValueError, "Unexpected Lean commit"):
            self.scan()


if __name__ == "__main__":
    unittest.main()
