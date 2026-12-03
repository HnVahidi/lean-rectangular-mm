#!/usr/bin/env bash
set -euo pipefail

# Adapted from PalomarRegistry/PalomarTemplate@2891de4c48955af824969a263d31b25e7a9a1406.
# Apache-2.0; see docs/THIRD_PARTY.md and scripts/vendor/PalomarTemplate.LICENSE.
# Local additions: selective cache, fail-closed configuration checks and tool provenance.
# STRICT LOCAL policy: Lean, NanoDa AND con-ron must accept. Production Palomar
# treats recognized con-ron support/capacity declines as advisory, in a separate replay.
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

for command_name in bwrap git lake lean python3; do
  if ! command -v "$command_name" >/dev/null 2>&1; then
    echo "error: $command_name is required for the strict local Comparator check" >&2
    exit 1
  fi
done

prefix=$(lean --print-prefix)
for tool in lake lean leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: active toolchain does not bundle $tool; require Lean v4.35.0-rc2 or later" >&2
    exit 1
  fi
done

config=$(mktemp "${TMPDIR:-/tmp}/rectangular-mm-comparator.XXXXXX")
trap 'rm -f -- "$config"' EXIT
mkdir -p .lake
python3 scripts/cache_mathlib.py
python3 scripts/prepare_comparator.py \
  --prefix "$prefix" --config "$config" --provenance .lake/comparator-provenance.json

echo 'Running strict local verification: Lean + NanoDa + con-ron; not official Palomar verification.'
set +e
"$prefix/bin/lake" comparator --config "$config"
result=$?
set -e
python3 scripts/prepare_comparator.py \
  --config "$config" --provenance .lake/comparator-provenance.json --record-exit "$result"
exit "$result"
