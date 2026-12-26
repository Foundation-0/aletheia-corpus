# Wave-1A PR Publication Receipt (2026-12-11)
- **Scope:** 4 existing public org repos audited, pushed, and opened as `apros`-vetted PRs (`CUDA_VISIBLE_DEVICES=""`, 0 new repos, 0 `main` merges, 0 force-pushes, 0 edits to `wc-*` or `private-data/`).
- **Pre-push hygiene (`aletheia audit-check` + tracked `--safety-scan`):** PASS on all 4 repos (`22`, `20`, `14`, `39` tracked files; 0 leaks, 0 secrets, 0 `/home/` paths, 0 internal IDs, 0 bare `assert`s, 0 weights, 0 safety findings; gitignored `.lake/`/`build/` excluded).

## Opened Pull Requests (All `OPEN` & `MERGEABLE`)
| Repo | PR URL | Branch & Head SHA | Base | Diff | Lean (`[]` / `leanchecker`) | `3x -I -B` Live Checks |
|---|---|---|---|---|---|---|
| `Foundation-0/math0` | https://github.com/Foundation-0/math0/pull/87 | `feat/astra-w1-dirichlet-rayleigh` @ `d471df6c11af32f838f9a86783abd6075b315053` | `main` | 22f (+2156) | 55/55 `[]`, `RC=0` | `test_rayleigh.py` R4/R5 (`killed=16/16`), `SHA256SUMS` OK |
| `Foundation-0/continuum` | https://github.com/Foundation-0/continuum/pull/46 | `feat/astra-w1-causal-gram` @ `efb30617093b0facfc80b03941837d366901a429` | `main` | 20f (+2513) | 157/157 `[]`, `RC=0` | `verify_causal_gram.py` 7,503 queries, 16/16 R5 PASS |
| `aska-physical/optifab` | https://github.com/aska-physical/optifab/pull/32 | `feat/astra-w1-envelope` @ `dbe7470f606e0a51e41cddfe0c4bee7fdc6f9a2f` | `main` | 14f (+1353/-1) | 18/18 `[]`, `RC=0` | `test_dispatch.py` 13/13 (600 DP, 6/6 mut), `day.py` PASS |
| `Moissanite-Labs/pc-wsc` | https://github.com/Moissanite-Labs/pc-wsc/pull/8 | `feat/astra-w1-e8-wishart-strataflux` @ `47b272b63d87559e109b234ce73f3ffd499193dd` | `feat/wave5-pcwsc-v2-cloud-h200` | 39f (+5374) | 221/221 `[]`, `RC=0` | `verify.py` (`e75d4dee...`, 22/22 mut, 10/10 CSV), `SHA256SUMS` OK |

## Notes & Checks
- **Branch base note (`pc-wsc#8`):** `47b272b63d87` is branched off `520cafb` (`feat/wave5-pcwsc-v2-cloud-h200`, PR `#5`) and its `README.md` references the studies below; opened against `--base feat/wave5-pcwsc-v2-cloud-h200` (matching PR `#6`) so the diff isolates the 39 new files rather than 259 files against `main`. Can retarget via `gh pr edit` after `#5` lands.
- **Issue links:** `math0#87` addresses `math0#75` (B2); `optifab#32` addresses `optifab#11` (first slice; second electricity-price slice remains open).
- **Worktrees:** All 4 local clones clean (`git status --short` empty); Lean builds & `leanchecker --fresh` counts recorded from prior verified receipts without re-running `lake build` (0 Lean edits made).
- **PR draft files (scratch):** `pr_body_math0.md` (4,121 B), `pr_body_continuum.md` (3,556 B), `pr_body_optifab.md` (4,046 B), `pr_body_pcwsc.md` (4,488 B), all `apros`-vetted and hygiene-clean (`0` hits).
