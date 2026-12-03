#!/usr/bin/env python3
"""Fetch the cache for explicit Mathlib imports; Lake checks the full dependency closure."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
tracked = subprocess.check_output(
    ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*.lean"],
    cwd=root,
).decode("utf-8").split("\0")
imports = set()
for name in filter(None, tracked):
    imports.update(re.findall(
        r"^\s*(?:public\s+)?import\s+(Mathlib(?:\.[A-Za-z0-9_]+)*)\s*$",
        (root / name).read_text(encoding="utf-8"), re.MULTILINE,
    ))
if not imports:
    raise SystemExit("No explicit Mathlib roots found; refusing an accidental full-cache download")
print("Mathlib cache roots:", ", ".join(sorted(imports)), flush=True)
subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)], cwd=root, check=True)
