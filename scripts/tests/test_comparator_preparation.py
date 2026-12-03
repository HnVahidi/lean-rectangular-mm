"""Negative controls for local configuration/provenance; these do not fake proof replay."""

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from prepare_comparator import check_bwrap_version, check_toolchain, record_exit, sha256, strict_config


class ComparatorPreparationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.path = self.root / "comparator.json"
        self.config = {"challenge_module": "Challenge", "solution_module": "Solution",
                       "theorem_names": ["X.first"], "definition_names": ["X.definition"],
                       "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}

    def prepare(self, changes=None):
        self.path.write_text(json.dumps({**self.config, **(changes or {})}), encoding="utf-8")
        return strict_config(self.path, self.root / "toolchain")

    def test_legacy_switch_cannot_disable_kernels_or_reorder_selection(self):
        for value in (False, True, None, "false"):
            with self.subTest(value=value):
                config, names = self.prepare({"enable_nanoda": value})
                self.assertNotIn("enable_nanoda", config)
                self.assertEqual(list(config["external_kernels"]), ["nanoda", "con-ron"])
                self.assertEqual(names, ["X.first", "X.definition"])
                self.assertEqual(config["external_kernels"]["nanoda"],
                                 [str(self.root / "toolchain/bin/nanoda_bin")])

    def test_submitter_kernel_override_unknown_keys_and_holes_fail(self):
        for changes in ({"external_kernels": {}}, {"sandbox": False},
                        {"permitted_axioms": ["sorryAx"]},
                        {"theorem_names": []}, {"definition_names": ["X.first"]},
                        {"challenge_module": "Challenge\nrun_tac unsafe"}):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.prepare(changes)

    def test_duplicate_json_keys_fail(self):
        self.path.write_text('{"theorem_names": [], "theorem_names": ["X.result"]}', encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            strict_config(self.path, self.root)

    def test_old_alias_or_mismatched_toolchain_fails(self):
        for tc, version in (("leanprover/lean4:v4.32.0", "Lean (version 4.32.0, test)"),
                            ("leanprover/lean4:v4.35.0-rc1", "Lean (version 4.35.0-rc1, test)"),
                            ("leanprover/lean4:nightly", "Lean (version 4.36.0, test)"),
                            ("leanprover/lean4:v4.35.0-rc2", "Lean (version 4.35.0, test)")):
            with self.subTest(tc=tc), self.assertRaises(ValueError):
                check_toolchain(tc, version)
        check_toolchain("leanprover/lean4:v4.35.0-rc2", "Lean (version 4.35.0-rc2, test)")
        check_toolchain("leanprover/lean4:v4.36.0-rc1", "Lean (version 4.36.0-rc1, test)")

    def test_old_bubblewrap_fails(self):
        for version in ("bubblewrap 0.8.0", "unknown"):
            with self.subTest(version=version), self.assertRaises(ValueError):
                check_bwrap_version(version)
        check_bwrap_version("bubblewrap 0.12.0")

    def test_failure_does_not_claim_kernel_acceptance_and_tampering_fails(self):
        tool = self.root / "example-tool"
        tool.write_bytes(b"not a verifier; this test checks hashing only")
        config, _ = self.prepare()
        self.path.write_text(json.dumps(config), encoding="utf-8")
        report = self.root / "provenance.json"
        original = {"effective_configuration_sha256": sha256(self.path),
                    "tools": {"example": {"path": str(tool), "sha256": sha256(tool)}}}
        report.write_text(json.dumps(original), encoding="utf-8")
        record_exit(report, self.path, 1)
        result = json.loads(report.read_text(encoding="utf-8"))
        self.assertEqual(result["strict_local_outcome"], "failed")
        self.assertEqual(result["accepted_kernels"], [])
        self.path.write_text("{}", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "configuration changed"):
            record_exit(report, self.path, 0)
        self.path.write_text(json.dumps(config), encoding="utf-8")
        tool.write_bytes(b"changed tool")
        with self.assertRaisesRegex(ValueError, "tool changed"):
            record_exit(report, self.path, 0)


if __name__ == "__main__":
    unittest.main()
