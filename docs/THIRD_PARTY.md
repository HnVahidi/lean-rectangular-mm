# Third-party attribution and source provenance

The formalization code is distributed under the root [Apache-2.0 license](../LICENSE).
The accompanying manuscript has separate rights; that code license does not
relicense the paper. Paper authorship and source versions are recorded in
[coverage.md](coverage.md) and the project citation metadata.

## Verification integration

`scripts/verify-comparator.sh` derives from
[PalomarTemplate at 2891de4c48955af824969a263d31b25e7a9a1406](https://github.com/PalomarRegistry/PalomarTemplate/tree/2891de4c48955af824969a263d31b25e7a9a1406).
Its Apache-2.0 license is retained verbatim in
[`scripts/vendor/PalomarTemplate.LICENSE`](../scripts/vendor/PalomarTemplate.LICENSE).
Project changes add selective Mathlib caching, strict configuration validation,
toolchain compatibility checks and executable/configuration provenance.

The module-header recognizer and physical-line counter in
`scripts/check_sources.py` derive from
[PalomarSubmission source_requirements.py at 14aa8d6b3c2f14a8540605e37144560b9a00e7e7](https://github.com/PalomarRegistry/PalomarSubmission/blob/14aa8d6b3c2f14a8540605e37144560b9a00e7e7/scripts/source_requirements.py),
MIT licensed, copyright 2026 Kim Morrison. The unmodified MIT license is retained
in [`scripts/vendor/PalomarSubmission.LICENSE`](../scripts/vendor/PalomarSubmission.LICENSE).
The surrounding project integration and tests are local additions.
`scripts/palomar-requirements.txt` is an unmodified copy of that revision's
hash-pinned Python requirements. The metadata validator, source checker and
Bubblewrap installer are fetched from the same exact revision, rather than
vendored as untracked source.

`scripts/landrun-wrapper.sh` and its negative-control tests retain an older
adapter from Apache-2.0-licensed
[PalomarTemplate at 128a6c5ce5f48622e69927ccd639cbff401022e8](https://github.com/PalomarRegistry/PalomarTemplate/tree/128a6c5ce5f48622e69927ccd639cbff401022e8).
The adapter normalizes an option terminator and rejects sandbox-disabling flags.
It is not used by the current bundled Comparator/Bubblewrap replay entrypoint.
Its upstream Apache license is the same retained template license above.

## Libraries and runtime tools

Lean, Mathlib and their transitive dependencies retain their upstream authorship
and licenses. Exact library revisions are recorded in `lake-manifest.json`.
Comparator, `leanexport`, Lean's replay checker, NanoDa and con-ron come from the
pinned Lean distribution and retain their upstream licenses. Bubblewrap's
installer verifies its source archive by SHA-256; Bubblewrap retains its own
upstream license. The repository does not vendor these tool binaries or caches.

Attribution and successful local verification do not imply endorsement or
registration by the upstream projects. See [verification.md](verification.md)
for the reproducible commands and the limits of each check.
