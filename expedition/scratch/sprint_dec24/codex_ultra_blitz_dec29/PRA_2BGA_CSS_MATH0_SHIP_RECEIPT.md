# PR-A ship receipt · `nonabelian-2bga-css-192-12-14` → `Foundation-0/math0` · 2026-12-30

**PR:** https://github.com/Foundation-0/math0/pull/503 (OPEN)
**Branch:** `feat/nonabelian-2bga-css-192-12-14` off `origin/main` (`e4162525`)
**Commit:** `de629e3a5d59f7bb81776dda81bcd31fab1deb42`
**Title:** Add study: exact verification of a [[192,12,14]] non-Abelian 2BGA CSS code

Shipped from a clean fresh clone (`$HOME/.cache/pr_stage/math0_pra_ship/`),
not from the pre-staged repo. Only `studies/nonabelian-2bga-css-192-12-14/`
was copied, excluding `lean/.lake/` and `__pycache__/`. A study-local
`.gitignore` ignores `lean/.lake/` and `__pycache__/`. No `lake build`,
`lean` or `leanchecker` was run during shipping (CPU-only, GPU worker
parallel); all Lean numbers below are cited from `PRA_LEAN_SHARD_RECEIPT.md`.

## Tracked content

- 75 tracked files under `studies/nonabelian-2bga-css-192-12-14/`
  (74 study files + study-local `.gitignore`).
- Zero `.lake/` files tracked, zero `__pycache__/` files tracked
  (verified in the ship clone and again in the fresh verification clone).
- `SHA256SUMS`: 74 entries (excludes itself and `lean/.lake/`), regenerated
  after the README/REPORT prose edits.
  - Staged clone: `sha256sum -c` 74/74 OK.
  - Fresh clone of the pushed branch: `sha256sum -c` 74/74 OK.

## Leak and quality audit (staged clone, all tracked files)

- `/home/` host paths: 0 hits (`git grep -n '/home/'`).
- Internal IDs (`OPUS-8`, `ASTRA-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`,
  `KG-*`, `CS-*`, `AUDIT-*`): 0 hits.
- Model/vendor/CLI names (`claude`, `opus`, `codex`, `astra`, `gemini`,
  `mistral`, `vibe`, `openai`, `anthropic`, etc.): 0 hits.
- Secrets/private keys/tokens: 0 hits.
- Bare `assert` in Python (AST scan of `verify_2bga_css_codes.py`,
  `scripts/pydist.py`): 0.
- Commit message carries no model/vendor co-author trailer.
- Fresh clone of the pushed branch re-verified: `/home/` hits 0, `.lake`
  tracked 0, `__pycache__` tracked 0.

## apros gate (`verify_apros_gate.py --dupes --strict`)

| File | Failures | Warnings |
| --- | ---: | ---: |
| `README.md` | 0 | 0 |
| `REPORT.md` | 0 | 0 |
| `PR_BODY.md` (staged) | 0 | 0 |
| Live PR #503 body (re-fetched via `gh pr view`) | 0 | 0 |

README.md and REPORT.md initially had 3 paragraph-length warnings (A8);
the long paragraphs and the contiguous bullet list were split, the gate was
re-run to 0/0, and `SHA256SUMS` was regenerated afterwards. The live PR body
matches the staged file except for a trailing newline GitHub appends.
Live body archived at `PRA_PR503_LIVE_BODY.md` next to this receipt.

## Python R4 parity (CPU-only, `CUDA_VISIBLE_DEVICES=""`)

`verify_2bga_css_codes.py`, three modes, in both the staged clone and the
fresh clone of the pushed branch:

| Mode | rc | stderr | stdout SHA-256 |
| --- | ---: | ---: | --- |
| `-I -B` | 0 | empty | `bf2f8ee0cbb8506964dd59f001c600d9f5015116c2dcac9c1b0654b2f5273e9b` |
| `-I -O -B` | 0 | empty | `bf2f8ee0cbb8506964dd59f001c600d9f5015116c2dcac9c1b0654b2f5273e9b` |
| `-I -B -W error` | 0 | empty | `bf2f8ee0cbb8506964dd59f001c600d9f5015116c2dcac9c1b0654b2f5273e9b` |

All six outputs byte-identical (`cmp` clean), each reporting
`ALL CHECKS PASSED` and `floats_used: false`. The stdout SHA-256 matches the
value recorded in `PRA_LEAN_SHARD_RECEIPT.md`.

## Lean summary (cited from `PRA_LEAN_SHARD_RECEIPT.md`, not re-run)

- Clean `lake build` on Lean 4.37.1: rc=0 in 15.46 s, 13/13 `.olean`
  reproduced byte for byte.
- `leanchecker --fresh`: 13/13 modules rc=0; max RSS 719,072 KiB
  (702.2 MiB) for `CssOrthWeight`.
- 43/43 original certificate signatures preserved; 71/71 public theorems
  use only `[propext, Classical.choice, Quot.sound]`.
- Full per-module build/fresh/RSS table: see `PRA_LEAN_SHARD_RECEIPT.md`.

## Stage cleanup (confirmed deleted)

- `$HOME/.cache/pr_stage/math0_pra_ship/`
- `$HOME/.cache/pr_stage/math0_pra_fresh_verify/`
- `$HOME/.cache/pr_stage/opus08_dedup_ship/`
- Leftover already-shipped cache dirs (all 8 present, all deleted):
  `physics0_j1j2_exact`, `cuprate_lean_build`, `door75_evidence`,
  `pr32_snapshot`, `hf_spotcheck`, `pr_context_verify`, `r4_parity_meta08`,
  `ref102`.

No other directory in `$HOME/.cache/pr_stage/` was deleted (logs, JSON
records and scripts remain), and `$HOME/.cache/aletheia-snaps/` was not
touched.
