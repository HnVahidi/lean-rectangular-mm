#!/usr/bin/env python3
"""Supplementary hygiene check, not a Lean parser or proof trust boundary."""

from __future__ import annotations

import re
import json
import subprocess
from pathlib import Path


# Module-header recognizer and physical-line counter copied from PalomarSubmission
# 14aa8d6b3c2f14a8540605e37144560b9a00e7e7:scripts/source_requirements.py.
# MIT, copyright 2026 Kim Morrison; license retained in scripts/vendor/PalomarSubmission.LICENSE.
MAX_LEAN_SOURCE_LINES = 10_000
SOURCE_REQUIREMENTS_VERSION = 1
COMMENT_MARKER = re.compile(r"/-|-/")
# Lean 4 Init/Meta/Defs.lean identifier characters; Python Unicode classes
# are broader. A qualified identifier also continues across a dot.
ID_LETTER_LIKE = (
    r"\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
    r"\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
    r"\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
)
ID_FIRST = rf"A-Za-z_{ID_LETTER_LIKE}"
ID_REST = rf"{ID_FIRST}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
IDENTIFIER_CONTINUATION = re.compile(rf"[{ID_REST}]|\.[{ID_FIRST}«]")


def has_module_header(text: str) -> bool:
    """Recognize the initial marker, without confusing comments with headers.

    Documentation comments are commands, not header whitespace. Do not strip a
    BOM or arbitrary Unicode whitespace: Lean's header parser does not either.
    This cheap check precedes installation; execute confirms with --deps-json.
    """
    index = 0
    while index < len(text):
        if text[index] in " \r\n":
            index += 1
        elif text.startswith("--", index):
            end = text.find("\n", index + 2)
            index = len(text) if end < 0 else end + 1
        elif text.startswith("/-", index) and not text.startswith(("/--", "/-!"), index):
            # Lean consumes the character after the plain opener before
            # scanning its body (unlike nested openers). Match its parser.
            index += 3
            depth = 1
            while depth:
                marker = COMMENT_MARKER.search(text, index)
                if marker is None:
                    break
                depth += 1 if marker.group() == "/-" else -1
                index = marker.end()
            if depth:
                return False
        else:
            return text.startswith("module", index) and (
                IDENTIFIER_CONTINUATION.match(text, index + 6) is None
            )
    return False


def physical_lines(text: str) -> int:
    """LF/CRLF lines; an unterminated final line counts, a final LF adds none."""
    return text.count("\n") + int(bool(text) and not text.endswith("\n"))



def without_comments_and_strings(source: str) -> str:
    """Preserve offsets/newlines while masking nested Lean comments and strings."""
    out = list(source)
    index, depth, string = 0, 0, False
    while index < len(source):
        pair = source[index:index + 2]
        if depth:
            if pair == "/-":
                depth += 1
                out[index:index + 2] = "  "
                index += 2
                continue
            if pair == "-/":
                depth -= 1
                out[index:index + 2] = "  "
                index += 2
                continue
            if source[index] != "\n":
                out[index] = " "
        elif string:
            if source[index] == "\\":
                out[index] = " "
                index += 1
                if index < len(source):
                    out[index] = " "
            elif source[index] == '"':
                out[index], string = " ", False
            elif source[index] != "\n":
                out[index] = " "
        elif pair == "/-":
            depth = 1
            out[index:index + 2] = "  "
            index += 2
            continue
        elif pair == "--":
            while index < len(source) and source[index] != "\n":
                out[index] = " "
                index += 1
            continue
        elif source[index] == '"':
            out[index], string = " ", True
        index += 1
    if depth or string:
        raise ValueError("unterminated block comment or string")
    return "".join(out)


def source_validation_errors(name: str, text: str) -> list[str]:
    failures = []
    if physical_lines(text) > MAX_LEAN_SOURCE_LINES:
        failures.append(f"{name}: exceeds the 10,000 physical-line cap")
    if name == "Challenge.lean":
        if physical_lines(text) > 1000:
            failures.append(f"{name}: Challenge exceeds the 1,000 physical-line cap")
        if len(text.encode("utf-8")) > 100 * 1024:
            failures.append(f"{name}: Challenge exceeds the 100 KiB cap")
    if Path(name).name != "lakefile.lean" and not has_module_header(text):
        failures.append(f"{name}: must begin with module; module documentation follows the header")
    source = without_comments_and_strings(text)
    forbidden = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|Lean\.ofReduceBool)\b")
    for match in forbidden.finditer(source):
        if name == "Challenge.lean" and match.group() == "sorry":
            continue
        failures.append(f"{name}:{source.count(chr(10), 0, match.start()) + 1}: {match.group()}")
    if name != "Challenge.lean" and re.search(
        r"^\s*(?:(?:public|meta)\s+)*import(?:\s+all)?\s+Challenge(?:\.|\s|$)",
        source, re.MULTILINE,
    ):
        failures.append(f"{name}: proof source imports Challenge")
    return failures


def definition_hole_errors(config: dict, signatures: str) -> list[str]:
    """Only constructor-type anchors may be definition holes in this project.

    The pinned Comparator intentionally skips selected definition bodies.
    Semantic predicates must remain concrete dependencies so bodies are checked.
    """
    aliases = set(re.findall(
        r"^def ([A-Za-z_][A-Za-z0-9_]*_constructor) := "
        r"@RectangularMM\.[A-Za-z0-9_.]+\.mk\s*$",
        without_comments_and_strings(signatures), re.MULTILINE,
    ))
    allowed = {"RectangularMM.ModelSignatures." + name for name in aliases}
    return ["comparator.json: semantic definition must not be a definition hole: " + name
            for name in config.get("definition_names", []) if name not in allowed]


def main() -> int:
    project = Path(__file__).resolve().parents[1]
    output = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*.lean"],
        cwd=project,
    )
    files = sorted(set(name for name in output.decode("utf-8").split("\0") if name))
    if "Solution.lean" not in files or "Challenge.lean" not in files:
        raise ValueError("both root Challenge.lean and Solution.lean must be present")
    config = json.loads((project / "comparator.json").read_text(encoding="utf-8"))
    signatures = (project / "RectangularMM/ModelSignatures.lean").read_text(encoding="utf-8")
    failures = definition_hole_errors(config, signatures)
    for name in files:
        path = project / name
        if path.is_symlink():
            failures.append(f"{name}: submitted Lean source must not be a symbolic link")
            continue
        failures.extend(source_validation_errors(name, path.read_bytes().decode("utf-8")))
    if failures:
        raise ValueError("supplementary source hygiene failed:\n" + "\n".join(failures))
    print(f"Source hygiene, modules and size limits passed for {len(files)} Lean files; only Challenge holes are exempt.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
