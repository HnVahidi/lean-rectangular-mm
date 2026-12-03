#!/usr/bin/env python3
"""Check Lean's reported axiom closure of every Comparator-selected result.

This development check imports only the configured Solution module. Comparator
and NanoDa remain the independent verification boundary; elaborator output is
not an adversarial substitute for them.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path

STANDARD_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
AXIOM_LINE = re.compile(
    r"^'([^\r\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|"
    r"(does not depend on any axioms))\s*$", re.MULTILINE
)


def unique_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def load_config(path: Path) -> tuple[str, list[str], frozenset[str]]:
    config = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    if not isinstance(config, dict):
        raise ValueError("Comparator configuration must be an object")
    permitted = config.get("permitted_axioms")
    if not isinstance(permitted, list) or any(
        not isinstance(name, str) or name not in STANDARD_AXIOMS for name in permitted
    ):
        raise ValueError("permitted_axioms must be a subset of the three standard axioms")
    module = config.get("solution_module")
    if not isinstance(module, str) or not LEAN_NAME.fullmatch(module):
        raise ValueError("solution_module must be a safe dotted Lean module name")
    if module == config.get("challenge_module"):
        raise ValueError("Solution and Challenge must be different modules")
    theorems, definitions = config.get("theorem_names"), config.get("definition_names", [])
    if not isinstance(theorems, list) or not theorems or not isinstance(definitions, list):
        raise ValueError("theorem_names must be nonempty; definition_names must be a list")
    declarations = theorems + definitions
    if any(not isinstance(name, str) or not LEAN_NAME.fullmatch(name) for name in declarations):
        raise ValueError("audit supports only safe ASCII dotted declaration names")
    if len(set(declarations)) != len(declarations):
        raise ValueError("duplicate selected declarations are not permitted")
    return module, declarations, frozenset(permitted)


def parse_axioms(output: str, declarations: list[str], permitted: frozenset[str]) -> dict[str, list[str]]:
    found: dict[str, list[str]] = {}
    for match in AXIOM_LINE.finditer(output):
        name = match.group(1)
        if name not in declarations:
            # An imported file can print unrelated information. It cannot stand
            # in for an expected declaration, whose coverage is checked below.
            continue
        if name in found:
            raise ValueError(f"duplicate axiom report for {name}")
        axioms = [] if match.group(3) else [item.strip() for item in match.group(2).split(",") if item.strip()]
        unexpected = set(axioms) - permitted
        if unexpected:
            raise ValueError(f"{name} depends on disallowed axioms: {', '.join(sorted(unexpected))}")
        found[name] = axioms
    missing = [name for name in declarations if name not in found]
    if missing:
        raise ValueError(f"missing or unrecognized axiom reports: {', '.join(missing)}")
    return {name: found[name] for name in declarations}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--config", default="comparator.json")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    project = args.project.resolve()
    module, declarations, permitted = load_config(project / args.config)
    source = f"import {module}\n\n" + "".join(f"#print axioms {name}\n" for name in declarations)
    work = project / ".lake"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="axiom-audit-", dir=work) as temp:
        lean_file = Path(temp) / "AxiomAudit.lean"
        lean_file.write_text(source, encoding="utf-8")
        run = subprocess.run(
            ["lake", "env", "lean", str(lean_file)], cwd=project,
            text=True, encoding="utf-8", errors="replace", capture_output=True, check=False,
        )
    if run.returncode:
        raise RuntimeError(f"Lean axiom query failed:\n{run.stdout}\n{run.stderr}")
    result = parse_axioms(run.stdout, declarations, permitted)
    report = {
        "kind": "lean-print-axioms-development-check",
        "solution_module": module,
        "challenge_imported_by_query": False,
        "permitted_axioms": sorted(permitted),
        "declarations": result,
        "independent_verifier": False,
    }
    rendered = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    print(rendered, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
