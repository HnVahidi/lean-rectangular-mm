"""Exercise the wrapper's real argv boundary without invoking a fake verifier.

The stub only records the arguments that would reach Landrun. These tests do
not simulate, bypass, or claim successful Comparator or NanoDa verification.
"""

from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest


BASH = os.environ.get("PALOMAR_TEST_BASH") or shutil.which("bash")
ROOT = Path(__file__).resolve().parents[2]


@unittest.skipUnless(BASH, "Bash is required; all CI jobs use Ubuntu with Bash")
class LandrunArgumentBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="landrun-boundary-test-")
        self.addCleanup(self.temp.cleanup)
        self.stub = Path(self.temp.name) / "landrun-stub.sh"
        self.stub.write_text('#!/usr/bin/env bash\nprintf "%s\\0" "$@"\n', encoding="utf-8", newline="\n")
        self.stub.chmod(0o700)
        self.env = {**os.environ, "PALOMAR_LANDRUN_BIN": self.stub.as_posix()}

    def run_wrapper(self, args):
        return subprocess.run(
            [BASH, "scripts/landrun-wrapper.sh", *args], cwd=ROOT,
            env=self.env, capture_output=True, check=False,
        )

    def assert_forwarded(self, args, expected):
        result = self.run_wrapper(args)
        self.assertEqual(result.returncode, 0, result.stderr.decode(errors="replace"))
        self.assertEqual(result.stdout, b"".join(value.encode() + b"\0" for value in expected))

    def test_current_comparator_delimiter_and_exporter_delimiter_survive(self):
        options = ["--best-effort", "--ro", "/", "--rw", "/dev", "-ldd", "-add-exec", "--env", "PATH"]
        command = ["lean4export", "Challenge", "--", "RectangularMM.result"]
        self.assert_forwarded(options + ["--"] + command, options + ["--"] + command)

    def test_legacy_delimiter_free_shape_is_normalized(self):
        options = ["--rox", "/toolchain path", "--rwx", "/build path"]
        command = ["lake", "build", "Solution"]
        self.assert_forwarded(options + command, options + ["--"] + command)

    def test_only_outer_options_are_interpreted(self):
        # This flag belongs to the child, not Landrun; the sandbox is still on.
        command = ["solver", "--unrestricted-filesystem", "argument with spaces", "literal $() ; *"]
        # Windows CreateProcess -> Git Bash transport does not preserve embedded
        # newlines; Linux CI exercises that additional POSIX argv edge case.
        if os.name != "nt":
            command.append("a\nb")
        self.assert_forwarded(["--"] + command, ["--"] + command)

    def test_all_restriction_disabling_spellings_fail_before_landrun(self):
        for flag in ["--unrestricted-filesystem", "--unrestricted-network", "--unrestricted-scoped",
                     "-unrestricted-filesystem", "-unrestricted-network", "-unrestricted-scoped",
                     "--unrestricted-filesystem=true"]:
            with self.subTest(flag=flag):
                result = self.run_wrapper(["--best-effort", flag, "--", "true"])
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, b"")
                self.assertIn(flag.encode(), result.stderr)

    def test_missing_command_and_unknown_options_fail_closed(self):
        for args in [[], ["--"], ["--best-effort", "--"], ["--brand-new-flag", "--", "true"], ["--ro"]]:
            with self.subTest(args=args):
                result = self.run_wrapper(args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, b"")


if __name__ == "__main__":
    unittest.main()
