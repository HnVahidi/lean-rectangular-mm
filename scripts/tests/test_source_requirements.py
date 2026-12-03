"""Reject invalid module surfaces before any submitted Lean build executes."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_sources import has_module_header, physical_lines, source_validation_errors


class ModuleSourceTests(unittest.TestCase):
    def test_module_header_follows_only_ordinary_comments(self):
        self.assertTrue(has_module_header("-- comment\n/- outer /- inner -/ end -/\nmodule\n"))
        for source in ("import Mathlib\n", "/-! docs -/\nmodule\n", "/-- docs -/\nmodule\n",
                       "\ufeffmodule\n", "module_name\n", "module.Inner\n", "moduleα\n"):
            with self.subTest(source=source):
                self.assertFalse(has_module_header(source))

    def test_challenge_holes_only_and_public_imports_fail(self):
        challenge = "module\npublic section\ntheorem X.result : True := by sorry\n"
        self.assertEqual(source_validation_errors("Challenge.lean", challenge), [])
        self.assertTrue(source_validation_errors("Proof.lean", challenge))
        for spelling in ("import Challenge", "public import Challenge", "public meta import Challenge",
                         "import all Challenge", "public import Challenge.Submodule"):
            with self.subTest(spelling=spelling):
                issues = source_validation_errors("Proof.lean", "module\n" + spelling + "\n")
                self.assertTrue(any("imports Challenge" in issue for issue in issues))
        self.assertEqual(source_validation_errors("Proof.lean", "module\npublic import Challenger\n"), [])

    def test_line_count_and_lakefile_exception(self):
        self.assertEqual(physical_lines("x\r\ny\n"), 2)
        self.assertEqual(physical_lines("x\ny"), 2)
        self.assertEqual(physical_lines(""), 0)
        self.assertEqual(source_validation_errors("lakefile.lean", "import Lake\n"), [])
        self.assertEqual(source_validation_errors("Proof.lean", "module\n" + "\n" * 9999), [])
        self.assertTrue(any("10,000" in issue for issue in
                            source_validation_errors("Proof.lean", "module\n" + "\n" * 10000)))

    def test_challenge_retains_stricter_line_and_byte_limits(self):
        self.assertTrue(any("Challenge" in issue and "1,000" in issue for issue in
                            source_validation_errors("Challenge.lean", "module\n" + "\n" * 1000)))
        self.assertTrue(any("100 KiB" in issue for issue in
                            source_validation_errors("Challenge.lean", "module\n-- " + "x" * 102400)))


if __name__ == "__main__":
    unittest.main()
