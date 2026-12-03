#!/usr/bin/env python3
"""Invoke the exact pinned Palomar metadata loader, without submitting anything."""

from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

PALOMAR_REVISION = "14aa8d6b3c2f14a8540605e37144560b9a00e7e7"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--palomar-checkout", type=Path, required=True)
    parser.add_argument("--metadata", type=Path, default=Path(__file__).resolve().parents[1] / "formalization.yaml")
    parser.add_argument("--check-sources", action="store_true",
                        help="Also invoke the pinned module-header and source-size checker")
    args = parser.parse_args()
    checkout = args.palomar_checkout.resolve()
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
    if actual != PALOMAR_REVISION:
        raise ValueError(f"Palomar checkout is {actual}; expected {PALOMAR_REVISION}")
    if subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=checkout, text=True).strip():
        raise ValueError("Palomar validator checkout has modified tracked files")
    sys.path.insert(0, str(checkout))
    from scripts.submission_contract import load_formalization_metadata

    load_formalization_metadata(args.metadata.resolve())
    if args.check_sources:
        from scripts.source_requirements import inspect_lean_sources
        report, issues = inspect_lean_sources(args.metadata.resolve().parent)
        if issues:
            raise ValueError("Pinned Palomar source requirements failed:\n" + "\n".join(map(str, issues)))
        print(f"Pinned source requirements passed for {report['files_checked']} Lean files.")
    print(f"Palomar metadata minimum passed using PalomarSubmission@{PALOMAR_REVISION}.")
    print("This does not verify the license text, prove theorems, or constitute registry acceptance.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
