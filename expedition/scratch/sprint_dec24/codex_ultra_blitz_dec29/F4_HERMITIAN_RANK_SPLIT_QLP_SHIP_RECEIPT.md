# F4 Hermitian Rank-Split Bounds — QLP Ship Receipt (PR-B)

Shipped: 2026-12-30T10:07:56Z

## Pull Request

- URL: https://github.com/Foundation-0/quotient-lp-bounds/pull/51
- Repo: Foundation-0/quotient-lp-bounds
- Number: #51 (state: OPEN)
- Branch: `feat/f4-hermitian-rank-split-bounds` -> `main`
- Commit SHA: `2b01ed4cb0268f250bb792d6ebab61109def23d4`
- Base: `origin/main` @ `0b490a4` (branch was already clean at origin/main; no rebase needed)
- Title: "GF(4) Hermitian rank-split bounds: 125 new strict improvements, exact Farkas certificates, pure-Init Lean 4.37.1"

## Study

- Path: `studies/f4-hermitian-rank-split-bounds/`
- Committed file count: 151 (150 files listed in SHA256SUMS + SHA256SUMS itself)
- SHA256SUMS entry count: 150 (excludes SHA256SUMS and `.lake/`)
- `.lake/` build artifacts excluded via study-local `.gitignore` (`studies/f4-hermitian-rank-split-bounds/.gitignore`); zero `.lake/` and zero `__pycache__/` committed (verified by `git status` / `git ls-files`)

## Headline result

- 127 of 3,490 swept cells strictly beat the live codetables.de upper bound.
- 125 genuinely new improvements (118 unconditional + 7 table-dependent).
- 1 already known ([116,7] d=83, Sambale); 1 deduplicated cross-check ([98,16] over GF(4), 61 -> 60, first shipped in Foundation-0/math0#494).

## 3x R4 parity (CPU only, `CUDA_VISIBLE_DEVICES=""`)

Verifier: `verify_f4_hsplit_sweep.py` (stdlib only, zero floats, no bare asserts).

| Run | Flags | Exit | stderr | stdout SHA-256 |
|-----|-------|------|--------|----------------|
| 1 | `-I -B` | 0 | 0 bytes | `9431174cd71129338fcd3fa6d15affbd47de7c95adfed10571be894d9cd0bc36` |
| 2 | `-I -O -B` | 0 | 0 bytes | `9431174cd71129338fcd3fa6d15affbd47de7c95adfed10571be894d9cd0bc36` |
| 3 | `-I -B -W error` | 0 | 0 bytes | `9431174cd71129338fcd3fa6d15affbd47de7c95adfed10571be894d9cd0bc36` |

- stdout byte-identical across all 3 runs (`cmp` OK).
- 3x R4 SHA-256: `9431174cd71129338fcd3fa6d15affbd47de7c95adfed10571be894d9cd0bc36`
- Output ends with `ALL CHECKS PASSED`, reports `floats_used: false`.
- Re-confirmed in a fresh clone: 3x byte-identical, same SHA-256, and byte-identical to the staged run.

## Lean verification (from `opus08_prB_lean_verify.log`; not re-run per instructions)

- `lake build`: PASS, exit 0, 2m27s. All 7 landmark theorems depend only on `[propext, Classical.choice, Quot.sound]`:
  `cell_98_16_d61`, `noCode_98_16_d61`, `noCode_116_7_d83`, `noCode_143_13_d97`, `noCode_191_10_d136`, `noCode_195_10_d139`, `noCode_197_7_d144`.
- `leanchecker --fresh`: PASS rc=0 on all 4 root modules:
  - LibPart 34.7s
  - CertData 2m41s
  - LPPart 43.0s
  - Main 3m05s

## apros gate verdicts (`verify_apros_gate.py --dupes --strict`)

- Study `README.md`: PASS, 0 failures, 0 warnings.
- `PR_BODY.md` (local, pre-post): PASS, 0 failures, 0 warnings.
- Live PR body (re-fetched via `gh pr view 51 --json body`): PASS, 0 failures, 0 warnings; byte-identical to local `PR_BODY.md` (modulo trailing newline); ends with "Posted via an automated research workflow on behalf of ahrazzle."

## Leak & quality gate (zero tolerance) — all clean

Scanned every committed file under `studies/f4-hermitian-rank-split-bounds/` (excluding `.lake/`):

- `/home/<user>` paths: 0 hits (also re-confirmed in fresh clone via `git grep -n '/home/'` = 0 hits).
- Internal IDs (`OPUS-8`, `ASTRA-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `CS-*`, `AUDIT-*`): 0 hits.
- Model/vendor/CLI names (`claude`, `opus`, `codex`, `astra`, `gemini`, `mistral`, `vibe`, etc.): 0 hits.
- Bare `assert` statements in Python (AST check on `verify_f4_hsplit_sweep.py`): 0.
- Secrets / `WEIGHTS=0` / private keys / tokens: 0 hits.
- Em/en dashes (`—`/`–`) in authored `.md` docs (README.md): 0.

## SHA256SUMS verification

- Staged repo: `sha256sum -c SHA256SUMS` = 150/150 OK, exit 0.
- Fresh clone: `sha256sum -c SHA256SUMS` = 150/150 OK, exit 0.

## Fresh-clone verification

- Cloned `feat/f4-hermitian-rank-split-bounds` into `$HOME/.cache/pr_stage/f4_hsplit_fresh_verify/` at commit `2b01ed4`.
- `git grep -n '/home/' studies/f4-hermitian-rank-split-bounds/`: 0 hits.
- No `.lake/` committed; 151 tracked files in study.
- `sha256sum -c SHA256SUMS`: 150/150 OK.
- 3x R4 parity: byte-identical, SHA-256 `9431174c...d0bc36`, matches staged run.
- Fresh-verify directory deleted after verification (only that directory; `opus08_dedup_ship/` left untouched, `math0/` still present).

## Notes

- Commit message intentionally omits any model/vendor co-author trailer to satisfy this repo's zero-tolerance ban on model/vendor/CLI names in the public research history.
