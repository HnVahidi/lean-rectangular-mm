"""Negative controls: malformed evidence must never become a successful audit."""

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit_axioms import STANDARD_AXIOMS, load_config, parse_axioms
from check_sources import without_comments_and_strings


class AxiomEvidenceTests(unittest.TestCase):
    def test_accepts_real_lean_output_shapes_and_preserves_coverage_order(self):
        report = parse_axioms(
            "'X.first' does not depend on any axioms\n"
            "'X.second' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n",
            ["X.first", "X.second"], STANDARD_AXIOMS,
        )
        self.assertEqual(list(report), ["X.first", "X.second"])
        self.assertEqual(report["X.first"], [])

    def test_rejects_forbidden_axiom_and_missing_coverage(self):
        for axiom in ("sorryAx", "Lean.ofReduceBool", "X.assumed_result"):
            with self.subTest(axiom=axiom), self.assertRaisesRegex(ValueError, "disallowed"):
                parse_axioms(f"'X.result' depends on axioms: [{axiom}]\n", ["X.result"], STANDARD_AXIOMS)
        with self.assertRaisesRegex(ValueError, "missing"):
            parse_axioms("", ["X.result"], STANDARD_AXIOMS)

    def test_rejects_duplicate_or_partial_reports(self):
        line = "'X.result' does not depend on any axioms\n"
        with self.assertRaisesRegex(ValueError, "duplicate"):
            parse_axioms(line + line, ["X.result"], STANDARD_AXIOMS)
        with self.assertRaisesRegex(ValueError, "missing"):
            parse_axioms(line, ["X.result", "X.omitted"], STANDARD_AXIOMS)

    def test_respects_configured_axiom_subset(self):
        with self.assertRaisesRegex(ValueError, "disallowed"):
            parse_axioms("'X.result' depends on axioms: [Classical.choice]\n", ["X.result"], frozenset())

    def test_config_rejects_injection_and_nonstandard_permissions(self):
        config = {"solution_module": "Solution", "challenge_module": "Challenge",
                  "theorem_names": ["X.result"], "permitted_axioms": list(STANDARD_AXIOMS)}
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "comparator.json"
            for field, value in (("solution_module", "Solution\naxiom evil : False"),
                                 ("theorem_names", ["X.result\n#print axioms evil"]),
                                 ("permitted_axioms", ["sorryAx"])):
                with self.subTest(field=field), self.assertRaises(ValueError):
                    path.write_text(json.dumps({**config, field: value}), encoding="utf-8")
                    load_config(path)
            path.write_text('{"theorem_names": [], "theorem_names": ["X.result"]}', encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "duplicate JSON"):
                load_config(path)


class SourceHygieneTests(unittest.TestCase):
    def test_nested_comments_and_strings_do_not_hide_adjacent_real_holes(self):
        source = '/- sorry /- axiom -/ native_decide -/\n"sorry" -- sorry\nby sorry\n'
        masked = without_comments_and_strings(source)
        self.assertEqual(masked.count("sorry"), 1)
        self.assertEqual(masked.count("\n"), source.count("\n"))

    def test_unterminated_regions_fail_closed(self):
        for source in ('/- never closes', '"never closes'):
            with self.subTest(source=source), self.assertRaises(ValueError):
                without_comments_and_strings(source)


if __name__ == "__main__":
    unittest.main()
