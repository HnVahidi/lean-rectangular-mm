#!/usr/bin/env python3
"""Prepare a strict local Comparator check; this is not a Palomar report."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

from audit_axioms import LEAN_NAME, load_config, unique_object

PALOMAR_REVISION = "14aa8d6b3c2f14a8540605e37144560b9a00e7e7"
TEMPLATE_REVISION = "2891de4c48955af824969a263d31b25e7a9a1406"
TOOL_NAMES = ("lake", "lean", "leanexport", "leanchecker", "nanoda_bin", "con-ron")
ALLOWED_CONFIG_KEYS = {
    "challenge_module", "solution_module", "theorem_names", "definition_names",
    "permitted_axioms", "enable_nanoda",
}


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_toolchain(toolchain: str, lean_version: str) -> None:
    match = re.fullmatch(r"leanprover/lean4:v(\d+)\.(\d+)\.(\d+)(?:-rc(\d+))?", toolchain)
    if not match:
        raise ValueError("lean-toolchain must name an exact official Lean release")
    major, minor, patch = (int(match[i]) for i in (1, 2, 3))
    release_candidate = match[4]
    version = (major, minor, patch, int(release_candidate is None), int(release_candidate or 0))
    if major != 4 or version < (4, 35, 0, 0, 2):
        raise ValueError("current Palomar intake requires Lean v4.35.0-rc2 or later")
    actual = re.search(r"\bversion\s+(\d+\.\d+\.\d+(?:-rc\d+)?)\b", lean_version)
    expected = toolchain.removeprefix("leanprover/lean4:v")
    if not actual or actual[1] != expected:
        raise ValueError(f"active Lean does not match lean-toolchain: expected {expected}; got {lean_version!r}")


def check_bwrap_version(output: str) -> None:
    match = re.search(r"\b(\d+)\.(\d+)\.(\d+)\b", output)
    if not match or tuple(map(int, match.groups())) < (0, 12, 0):
        raise ValueError("Bubblewrap >= 0.12.0 is required; do not disable sandbox restrictions")


def strict_config(source: Path, prefix: Path) -> tuple[dict, list[str]]:
    config = json.loads(source.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    if not isinstance(config, dict):
        raise ValueError("Comparator configuration must be an object")
    if "external_kernels" in config:
        raise ValueError("external_kernels is verifier-owned and forbidden in the submitted configuration")
    unknown = set(config) - ALLOWED_CONFIG_KEYS
    if unknown:
        raise ValueError(f"unsupported submitted Comparator keys: {', '.join(sorted(unknown))}")
    challenge = config.get("challenge_module")
    if not isinstance(challenge, str) or not LEAN_NAME.fullmatch(challenge):
        raise ValueError("challenge_module must be a safe dotted Lean module name")
    _, declarations, _ = load_config(source)
    # Current production ignores this legacy switch, regardless of its value.
    config.pop("enable_nanoda", None)
    # Deliberately stricter than current production: no advisory-decline parser.
    config["external_kernels"] = {
        "nanoda": [str(prefix / "bin" / "nanoda_bin")],
        "con-ron": [str(prefix / "bin" / "con-ron")],
    }
    return config, declarations


def write_json(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def record_exit(provenance: Path, config: Path, exit_code: int) -> None:
    evidence = json.loads(provenance.read_text(encoding="utf-8"))
    if sha256(config) != evidence["effective_configuration_sha256"]:
        raise ValueError("effective Comparator configuration changed during verification")
    for tool in evidence["tools"].values():
        if sha256(Path(tool["path"])) != tool["sha256"]:
            raise ValueError(f"verifier tool changed during verification: {tool['path']}")
    evidence["completed_at_utc"] = datetime.now(timezone.utc).isoformat()
    evidence["comparator_exit_code"] = exit_code
    evidence["strict_local_outcome"] = "passed" if exit_code == 0 else "failed"
    evidence["accepted_kernels"] = ["Lean", "NanoDa", "con-ron"] if exit_code == 0 else []
    evidence["outcome_basis"] = (
        "Zero exit from the bundled lake comparator with both independent kernels required; "
        "configuration and tool digests unchanged. Inspect the retained real tool log as well."
        if exit_code == 0 else
        "Nonzero Comparator exit. No individual kernel acceptance is inferred. This helper does "
        "not classify the failure; production may treat a recognized con-ron limitation as advisory."
    )
    write_json(provenance, evidence)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--provenance", type=Path, required=True)
    parser.add_argument("--prefix", type=Path)
    parser.add_argument("--record-exit", type=int)
    args = parser.parse_args()
    if args.record_exit is not None:
        record_exit(args.provenance, args.config, args.record_exit)
        return 0
    if args.prefix is None:
        parser.error("--prefix is required when preparing a check")
    root, prefix = args.project.resolve(), args.prefix.resolve()
    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    lean_version = subprocess.check_output([str(prefix / "bin" / "lean"), "--version"], text=True).strip()
    check_toolchain(toolchain, lean_version)
    mathlib = root / ".lake/packages/mathlib/lean-toolchain"
    if mathlib.read_text(encoding="utf-8").strip() != toolchain:
        raise ValueError("the checked-out Mathlib toolchain does not exactly match the project")
    bwrap_path = shutil.which("bwrap")
    if not bwrap_path:
        raise ValueError("Bubblewrap is missing")
    bwrap_version = subprocess.check_output([bwrap_path, "--version"], text=True).strip()
    check_bwrap_version(bwrap_version)
    tools = {name: prefix / "bin" / name for name in TOOL_NAMES}
    tools["bwrap"] = Path(bwrap_path).resolve()
    source = root / "comparator.json"
    config, declarations = strict_config(source, prefix)
    write_json(args.config, config)
    source_commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=root, text=True).strip())
    evidence = {
        "kind": "local-strict-comparator-provenance-not-official-Palomar-report",
        "created_at_utc": datetime.now(timezone.utc).isoformat(),
        "source_commit": source_commit,
        "source_worktree_dirty": dirty,
        "toolchain": toolchain,
        "lean_version": lean_version,
        "bwrap_version": bwrap_version,
        "policy_reference": "28bd48b9b71bbb2a82c718ce761d5a4220ef8e60",
        "submission_reference": PALOMAR_REVISION,
        "template_reference": TEMPLATE_REVISION,
        "submitted_configuration_sha256": sha256(source),
        "effective_configuration_sha256": sha256(args.config),
        "lake_manifest_sha256": sha256(root / "lake-manifest.json"),
        "declarations": declarations,
        "tools": {name: {"path": str(path), "sha256": sha256(path)} for name, path in tools.items()},
        "strict_local_outcome": "not_run",
        "required_kernels": ["Lean", "NanoDa", "con-ron"],
        "accepted_kernels": [],
        "production_difference": "Production requires Lean and NanoDa and separately attempts con-ron, "
            "allowing recognized support/fuel/capacity declines. This local check requires all three "
            "bundled kernels, and does not apply the production con-ron release update or decline classifier.",
        "limitations": "This is a normal source checkout, not protected canonical-source reconstruction, "
            "production cgroup supervision, registry mechanical-report authentication or official acceptance. "
            "A dirty worktree is not evidence for the recorded commit alone.",
    }
    write_json(args.provenance, evidence)
    print(f"Prepared strict local Comparator check for {len(declarations)} selected declarations.")
    print(f"Toolchain: {toolchain}; source commit: {source_commit}; dirty worktree: {dirty}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
