# Ship receipt: ASTRA85B -> Moissanite-Labs/weft-loom PR #101

Date: 2026-12-31. Branch `feat/quant-kl-gated-ssm-convergence`.
Commit: `811a966301d450d1790e88174a61b0db6b51a2d5`.
PR: https://github.com/Moissanite-Labs/weft-loom/pull/101 (OPEN)
Title: "Add quant KL-gated SSM convergence study: exact suite passes, empirical gates mixed"

## Layout shipped

- `studies/quant-kl-gated-ssm-convergence/README.md` (new prose, outside the seal)
- `studies/quant-kl-gated-ssm-convergence/bundle/` (15 sealed files: 14 manifested + `SHA256SUMS.txt`)

The `bundle/` subdirectory was required because `run_r4.py` `hygiene()` enforces
`Invalid: inventory` on any file next to it outside TRACKED + receipt + manifest.
All 15 sealed files are byte-identical to the source directory; no re-sealing was
needed because `STUDY_REPORT.md` and `MANUSCRIPT.md` already passed the apros gate
with 0 hard failures, so no prose fixes were made.

## GPU-custody digests (verbatim, identical before and after the entire workflow)

```
d34da1ab578dd7ea345dac8af751bd86f9f02ba72c2c18e6ddd97ca39833fc76  gpu_results.json
0b2afe8bb8f65cbbbac9e33533f749f631056a6c572f3388d90916a076cd15c3  DESIGN.md
9bcde7b6ad20ac34ae0c05806e4713ff9c8adfb8f1ea62efe4f33c5b9f4025e1  gpu_validate_nvidia_convergence.py
```

- Source dir `astra85_nvidia_quant_rl_ssm/`: `sha256sum -c SHA256SUMS.txt` = 14/14 OK, re-verified after all runs. Zero byte changes.
- `gpu_validate_nvidia_convergence.py` was never executed. No GPU was touched. All replays ran with `CUDA_VISIBLE_DEVICES=""`.
- `ALETHEIA_RESOURCE_GUARD_ACTIVE` remains in the immutable supervisor and its live-extracted doc references, as documented; custody was not broken over it.

## Fresh shallow clone verification (branch tip, commit 811a966)

- `sha256sum -c SHA256SUMS.txt` in `bundle/`: 14/14 OK.
- CPU-only replay `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`, verbatim output:

```
R4 CHECK PASS modes=3 usage=8 mutants=212 killed=212 survivors=0 misattributions=0 exception_only=0 inputs=176 sources=36 asserts=0 exact_floats=0 clean=PASS PYCACHE=0
```

- Counts: 212/212 mutants killed (176 input + 36 source), 0 survivors, 3 interpreter modes, 8 usage probes, PYCACHE=0 (no `__pycache__`/`*.pyc` anywhere in the fresh clone study tree).
- The same R4 CHECK PASS was reproduced on the staged copy before push (exit 0).

## CI status on PR #101 (all green)

| Check | Result |
| --- | --- |
| Analyze (actions) | pass |
| Analyze (c-cpp) | pass |
| Analyze (javascript-typescript) | pass |
| Analyze (python) | pass |
| CodeQL | pass |
| audit-ledger-tooling | pass |
| indexes | pass |
| siliconcordat-cut-bundle | pass |

Code-scanning default setup was already `configured` on the repo; no duplicate
`.github/workflows/codeql.yml` was added.

## apros gate (`verify_apros_gate.py --dupes --strict`), staged and live

| File | Hard failures | Warnings |
| --- | --- | --- |
| `README.md` (staged) | 0 | 2 (paragraph length) |
| `STUDY_REPORT.md` (staged, sealed) | 0 | 4 (paragraph length) |
| `MANUSCRIPT.md` (staged, sealed) | 0 | 30 (paragraph length) |
| `PR_BODY.md` (staged) | 0 | 1 (paragraph length) |
| Live PR body fetched via `gh pr view 101 --json body` | 0 | 1 (paragraph length) |

Live body matches the staged body except one trailing newline GitHub appends.
Live closing line verified verbatim: `Posted via an automated research workflow on behalf of ahrazzle.`

## Leak and cleanliness sweep (all staged PR files)

- Internal IDs (`ASTRA-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `EXP-*`, `AUDIT-*`, `P1-*`, `P2-*`, `CS-*`, `K-*`): NONE.
- `/home/<user>` and `/Users/<user>` paths: NONE. Username: NONE.
- Em/en dashes (U+2013/U+2014): NONE.
- `@`-mentions in prose: NONE (only Python matmul operators and a decorator inside sealed code files).
- `__pycache__` / `*.pyc` / `*.pyo`: NONE (PYCACHE=0).
- Model weights or binaries: NONE (all files text/JSON).

## Staging cleanup proof

```
$ rm -rf [REDACTED_SECRET:unix_home_path]/.cache/pr_stage/quant_kl_gated_ssm_weft_loom_ship
$ test ! -e [REDACTED_SECRET:unix_home_path]/.cache/pr_stage/quant_kl_gated_ssm_weft_loom_ship && echo STAGING_ASTRA85B_ABSENT_OK
STAGING_ASTRA85B_ABSENT_OK
```
