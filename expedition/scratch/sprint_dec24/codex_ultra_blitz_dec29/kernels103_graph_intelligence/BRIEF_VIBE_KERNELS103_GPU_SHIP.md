# Ship Brief: Moissanite-Labs/kernels#103 Stage-1 RTX 3080 Graph-Intelligence Benchmark -> Issue #103 Reply + PR

You are shipping the completed, guarded RTX 3080 Stage-1 graph-intelligence benchmark (`PARTIAL_DIAGNOSTIC_WIN`, stop at Stage 1, 8 arms x 3 seeds x 8,064 predictions, 0 B GPU teardown, `WEIGHTS=0`) to `Moissanite-Labs/kernels` (clean PR + concise peer reply on `Moissanite-Labs/kernels#103`).

PI ALREADY PRE-APPROVED PUBLIC ORG PRs AND ISSUE UPDATES ON `Moissanite-Labs/kernels` — EXECUTE AUTONOMOUSLY.

## Source Artifacts (Read-Only Reference — Copy & Clean to Staging)
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/`
- Key files:
  - `ASTRA61_GPU_KERNELS103_REPORT.md` (copy & rename to `STAGE1_GPU_BENCHMARK_REPORT.md`, scrub `ASTRA-61`/`LPI-431`/any internal IDs, vendor/CLI/model names, host paths, em/en dashes!)
  - `KERNELS_103_RESPONSE_WITH_GPU.md` (use as base for `#103` reply, gated via `apros --dupes --strict` `0/0`!)
  - `stage1_harness/` (sealed harness code + `PROTOCOL.md`)
  - `stage1_gpu_run/` (verify `WEIGHTS=0`: ZERO `.pt`/`.pth`/`.safetensors`/`.bin`/`.gguf` files, ZERO `__pycache__`, ZERO `/home/<user>` paths — include clean `README.md`, `results.json`, telemetry/audit JSONs & scripts; exclude raw gigabyte/temp files if any; verify total size is compact!)
  - `SHA256SUMS_GPU.txt` (verify source integrity first, then regenerate clean `SHA256SUMS` for the staged PR tree!)

## Mandatory Requirements
1. **Stage ONLY in `$HOME/.cache/pr_stage/kernels103-stage1-gpu/`** (NEVER `/tmp`), fresh clone of `Moissanite-Labs/kernels` from `origin/main` onto branch `feat/kernels103-stage1-graph-reader-benchmark`.
2. **Target study directory:** `studies/kernels103-stage1-graph-reader/` containing:
   - `README.md` (new, crisp summary of the 8-arm RTX 3080 benchmark, `PARTIAL_DIAGNOSTIC_WIN`, stop-at-Stage-1 verdict, board-only NVML energy `3.09145 Wh` + explicit whole-system energy disclaimer, and reproduction commands)
   - `STAGE1_GPU_BENCHMARK_REPORT.md` (scrubbed from `ASTRA61_GPU_KERNELS103_REPORT.md`)
   - `stage1_harness/` + `stage1_gpu_run/` (compact, `WEIGHTS=0`, zero leaks, zero `__pycache__`, zero bare `assert`s in Python scripts)
   - `SHA256SUMS` (covering all files in the study directory except `SHA256SUMS`, verified `100% OK`).
3. **Verification on Staged Tree (BEFORE push) AND Separate Fresh Clone (AFTER push):**
   - Verify `sha256sum -c SHA256SUMS` (`100% OK`).
   - Run exact CPU verification / replay checks on the harness & result JSONs (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`) — zero errors, zero stderr, byte-identical summary metrics matching the report & `#103` reply (`Arm 0: 11/10`, `Arm 1: 69/63`, `Arm 2: 26/26 + 4/4`, `Arm 3a: 31/31 + 3/3`, `Arm 3b: 14/14`, `0/144` delayed hits, `3.09145 Wh` board-only serving energy, `0/12` policy passes).
   - Strict leak & weight scan across all staged files: `WEIGHTS=0`, `0` `/home/<user>` paths, `0` secrets, `0` internal IDs (`ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`/`EXP-*`/`KG-*`/`AUDIT-*`), `0` model/vendor/CLI names, `0` `__pycache__`.
4. **Mandatory `apros` Writing Gate (SOP-24):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, the PR body, and the `Moissanite-Labs/kernels#103` reply (`0 fail / 0 warn` required; also `0 fail` on `STAGE1_GPU_BENCHMARK_REPORT.md`!).
   - Zero em/en dashes (`—`, `–`), zero `@`-mentions, zero internal IDs, zero model/vendor/CLI names.
   - End EVERY GitHub PR body and issue comment with exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
5. **Ship Actions:**
   - Single clean commit (no co-author trailers), push `feat/kernels103-stage1-graph-reader-benchmark` to `Moissanite-Labs/kernels`, open PR referencing `#103` and `#104` (and `#102`).
   - Re-fetch the live PR body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` (`0/0` live!).
   - Fresh-clone verify in `$HOME/.cache/pr_stage/kernels103-stage1-gpu-fresh/` (`sha256sum -c SHA256SUMS` + `3x` CPU R4 verification + `WEIGHTS=0` + `0` leaks), then DELETE both staging directories under `$HOME/.cache/pr_stage/`.
   - Post the `apros 0/0`-verified `KERNELS_103_RESPONSE_WITH_GPU.md` (linking the live PR!) on `Moissanite-Labs/kernels#103`, then re-fetch the live comment via `gh api` and verify `apros --dupes --strict` `0/0` live!
6. **Receipt:** Write a concise receipt (`<= 80` lines) to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/KERNELS103_GPU_SHIP_RECEIPT.md`
   including live PR URL, HEAD SHA, `#103` comment URL, `SHA256SUMS` count, CPU R4 parity confirmation, `WEIGHTS=0`, `apros 0/0` staged+live receipts, and staging cleanup confirmation.
