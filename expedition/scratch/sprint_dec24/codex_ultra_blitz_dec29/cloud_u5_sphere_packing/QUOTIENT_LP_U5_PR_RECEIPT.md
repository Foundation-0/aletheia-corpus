# PR Receipt — quotient-lp-bounds spherical codes study

Date: 2026-12-29 UTC
Workspace: `cloud_u5_sphere_packing/`

## Pull request

| Item | Value |
|---|---|
| Repository | Foundation-0/quotient-lp-bounds |
| PR | [#46](https://github.com/Foundation-0/quotient-lp-bounds/pull/46) |
| Title | Add 21 exact spherical code constructions in dimensions 22 and 23 |
| Branch | `feat/spherical-codes-21-exact-constructions` |
| Base | main @ `0b490a4` (matches the commit inspected in the source report) |
| Head commit | `ec868fc` |
| State | OPEN |
| Files changed | 5, all under `studies/spherical-codes-21-exact-constructions/` |

## Part 1 — local extraction and verification

Extracted from `CLOUD_U5_REPORT.md` into standalone files: the complete
verifier, the codebook exporter, and the CI replay script. No Lean source
exists in the report; it explicitly states no Lean formalization was produced
or compiled, so the Lean build step was not applicable and is flagged as an
open gap in `PINGPONG_CRITIQUE_U5.md`.

| Check | Result |
|---|---|
| Verifier source SHA-256 | `b33557c6aaaf654b1f6edac419e55d9c1bdedc83f75a4b23def34d9b179e268b` (matches report) |
| `python3 -I -B` | RC=0, 766 stdout bytes, empty stderr |
| `python3 -I -O -B` | RC=0, 766 stdout bytes, empty stderr |
| `python3 -I -B -W error` | RC=0, 766 stdout bytes, empty stderr |
| Stdout SHA-256, all 3 modes | `9cde147e49a4fb600687770b083d668369befd4ebf8dfd8ef21c48b8e7a4dea5` (byte-identical, matches report) |
| Canonical data hash | `2287a5b1b6a64fca4c3c33e0b7e88b0a8a95d8b133f9f19c84a290fe349ddb5b` (matches report) |
| Entries verified | 21/21, exact rational arithmetic, unit norms, tight counts 1,005 / 1,650 |
| Pair checks | 85,491 per realization |
| Mutation rejection | 10/10 |
| Independent closed-form recomputation | 13/13 exact fractions and 21/21 twelve-decimal ceilings reproduce from the Section 2.1 parameters; 21/21 strictly below embedded baselines |
| Exporter smoke test | RC=0, exact-rational JSON codebook for 23/88 and 22/79 |

One transient mismatch during the independent cross-check (d=22, N=77) was
traced to a transcription typo in the local test harness, not in the report;
the report value, verifier stdout, and improvement column are mutually
consistent. No discrepancy in the report was found.

Law 4 flags (detailed in `PINGPONG_CRITIQUE_U5.md`): all 21 entries have
self-contained offline witnesses; 22/79 and 23/102 replace configurations
already marked suboptimal in the published table; dimension 23 entries 96 to
101 inherit baselines by deletion from the 102-point configuration; baselines
are a 2026-12-29 snapshot; no Lean formalization; nothing submitted externally.

## Part 2 — staging and ship

Staged into `studies/spherical-codes-21-exact-constructions/` from a clean
clone at `$HOME/.cache/pr_stage/qlp-u5` (never `/tmp`, which is write-restricted
on this host anyway). Excluded per instructions: logs, `.lake/`,
`lake-manifest.json`, the critique file, `__pycache__`, and the source report.
No Lean code existed, so no Lean re-verification or `.lake/` deletion applied.

Renames for external hygiene (internal campaign identifiers kept out of the
public repo; verifier content byte-identical, hash unchanged):

| Original name | Staged name |
|---|---|
| `verify_cloud_u5.py` | `verify_spherical_codes.py` |
| schema `cloud_u5.spherical_code.v1` | `spherical_codes.spherical_code.v1` |
| import/reference updates | `export_codebook.py`, `check.sh` |

Post-rename re-verification on the exact staged bytes: `check.sh` 3/3 PASS
with the pinned hash; exporter RC=0 with the new schema name.

Staged file SHA-256 (also in the PR's `SHA256SUMS`):

```text
0f7e869b894ddafb233489e347a4064048cae9a2d84dc3605fa96cb5c99bfd29  README.md
b33557c6aaaf654b1f6edac419e55d9c1bdedc83f75a4b23def34d9b179e268b  verify_spherical_codes.py
f967b1cc2cf1318f85d5e54f74b9e8f2aa749a10acb48a22072558b6948a5ccb  export_codebook.py
b8ad111279dc7fac536801820f628034951c0fcfb75656de14ffc910d66c1566  check.sh
```

## External writing gate (apros)

`verify_apros_gate.py --dupes --strict` results:

| Text | Local | Live (re-fetched) |
|---|---|---|
| `README.md` | 0 failures, 0 warnings | 0 failures, 0 warnings |
| PR body | 0 failures, 0 warnings | 0 failures, 0 warnings |

Manual sweeps confirmed zero em dashes, zero `@`-mentions, zero internal
identifiers, zero host paths, and zero model/vendor/CLI names in both texts.
The live PR body is byte-identical to the gated file except for a trailing
newline added by GitHub. The live verifier file fetched from the PR head
hashes to the pinned `b33557c6...` value.

## Cleanup

Staging directory `$HOME/.cache/pr_stage/qlp-u5` deleted after the live PR
verification. Local workspace retains the extracted files, the three stdout
captures, the critique, the PR body source, and this receipt.
