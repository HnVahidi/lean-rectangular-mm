# Building and verifying the formalization

The mathematical scope and cited prerequisites are described in [coverage.md](coverage.md).
`comparator.json` is the authoritative ordered selection: 19 theorem statements
and 14 constructor-type anchors. Only those anchors are definition holes;
semantic definitions remain concrete and are compared recursively. The three
permitted foundational axioms are `propext`, `Quot.sound` and `Classical.choice`.
Intentional `sorry` bodies occur only in the independent statement file
`Challenge.lean`; the proof development imported by `Solution.lean` has none.

## Build and development checks

Use Linux or WSL with Git, Elan, Bash and Python 3.11 or later. Run from the
repository root. Elan selects the exact version in `lean-toolchain`:
Lean `v4.35.0-rc2`. `lake-manifest.json` fixes Mathlib to
`065356127b1dc0016f66b7283ce0ce2c4055aa55` and fixes its transitive dependencies.
Do not replace the manifest with a moving branch or run `lake update` to
reproduce a release.

```sh
python3 -m unittest discover -s scripts/tests -v
python3 scripts/check_sources.py
python3 scripts/cache_mathlib.py
lake build
python3 scripts/audit_axioms.py --output .lake/axiom-audit.json
```

The cache command fetches only explicit Mathlib import roots; Lake still checks
their dependency closure. The tests exercise rejection of malformed evidence,
unsupported configurations, forbidden definition holes, and sandbox arguments.
The axiom audit queries every selected Solution declaration in configuration
order and fails on missing reports or disallowed axioms. Source hygiene is a
supplementary check, not a Lean parser or an independent proof checker.

## Metadata and independent replay

The metadata and source-requirement validator is pinned to PalomarSubmission
`14aa8d6b3c2f14a8540605e37144560b9a00e7e7`. Fetch it into temporary storage;
this command does not submit the project to a registry.

```sh
python3 -m pip install --require-hashes -r scripts/palomar-requirements.txt
palomar_dir=$(mktemp -d)
git -C "$palomar_dir" init -q
git -C "$palomar_dir" remote add origin https://github.com/PalomarRegistry/PalomarSubmission.git
git -C "$palomar_dir" fetch --depth 1 origin 14aa8d6b3c2f14a8540605e37144560b9a00e7e7
git -C "$palomar_dir" checkout --detach FETCH_HEAD
python3 scripts/validate_metadata.py --palomar-checkout "$palomar_dir" --check-sources
```

Strict replay requires Bubblewrap 0.12.0 or later, Linux user namespaces,
and the bundled `leanexport`, `leanchecker`, `nanoda_bin` and `con-ron` tools
from the pinned Lean distribution. If Bubblewrap is unavailable, the pinned
installer above can build an authenticated 0.12.0 archive. It requires a C
compiler, Meson, Ninja, pkg-config and libcap development headers.

```sh
mkdir -p .lake
bash "$palomar_dir/scripts/install_bwrap.sh" "$PWD/.lake/bwrap-bin"
export PATH="$PWD/.lake/bwrap-bin:$PATH"
set -o pipefail
bash scripts/verify-comparator.sh 2>&1 | tee .lake/comparator.log
```

The script validates toolchain/configuration compatibility and hashes the actual
tool executables. It invokes the bundled Comparator with Lean, NanoDa and
con-ron all required; any checker failure is fatal. It records the source commit,
worktree status, exact selected declarations, configuration hashes and tool hashes
in `.lake/comparator-provenance.json`. A dirty worktree result is not evidence
for its recorded commit alone. Keep the real log and inspect each kernel's
explicit acceptance; a retained artifact alone is not a successful check.

For release evidence, use a fresh checkout of the exact source commit, fetch the
pinned dependencies, run every command above, and retain the commit, source
hashes, dependency revisions, logs and ordered axiom report. Host-specific tool
paths should be removed from public copies while retaining executable names,
versions and hashes. Do not copy caches, credentials, private audit history or
build outputs into a source release.

## Continuous integration and interpretation

[The workflow](../.github/workflows/ci.yml) runs source/metadata checks, unit tests,
a complete Lake build, the selected axiom audit, and strict three-kernel replay
on Ubuntu 24.04. Actions and verifier sources are pinned by commit. Repository
permissions are read-only and checkout credentials are not persisted. Evidence
artifacts are named with the tested Git commit. All job failures and log-pipeline
failures are fatal. Hosted-run status must be checked for the exact commit;
preparing this workflow does not establish that it has run successfully.

Kernel acceptance establishes correctness of the selected Lean statements under
their explicit assumptions. It does not establish that omitted cited algorithms
have been formalized, that the statements capture every interpretation of the
paper, or that Palomar has registered or endorsed the project. This repository's
strict treatment of con-ron is stronger than the pinned production policy's
advisory handling of certain recognized con-ron limitations.
