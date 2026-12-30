# Ship ASTRA-38-GPU (Fair BF16 Pre-Cast Serving, Controlled Calibration, & 64K Retrieval) to Moissanite-Labs/kernels

You are packaging and opening a clean, `WEIGHTS=0`, self-verifying PR to `Moissanite-Labs/kernels` under subdirectory `studies/complexspinor-precast-bf16-64k/` on branch `feat/complexspinor-precast-bf16-64k`.

## Source & Reference Context
- Primary source directory (READ-ONLY — do NOT modify files in place):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra38_gpu_precast_pareto_64k`
- Reference prior PRs in `Moissanite-Labs/kernels`:
  - `kernels#96` (ComplexSpinor + learned deterministic graph reader study)
  - `kernels#97` (`studies/complexspinor-fused-nl5-cuda-kernel/`, `WEIGHTS=0` packaging template — inspect `git fetch origin` or `studies/complexspinor-fused-nl5-cuda-kernel/` if merged, or mirror its exact clean `WEIGHTS=0` discipline!)
- Mandatory skills to read BEFORE writing ANY external prose (`README.md`, `REPORT.md`, `REPRODUCE.md`, PR title/body):
  1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
  2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
  3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`

## Staging & Workspace Rules
1. Clone `https://github.com/Moissanite-Labs/kernels.git` (or `gh repo clone Moissanite-Labs/kernels`) into `$HOME/.cache/pr_stage/kernels_precast_64k/` (NEVER `/tmp`). Create branch `feat/complexspinor-precast-bf16-64k` from latest `origin/main`.
2. **STRICT `WEIGHTS=0` & SIZE HYGIENE:**
   - NEVER copy `.npz`, `.pt`, `.pth`, `.bin`, `.safetensors`, `.onnx`, `.so`, `.cubin`, `.ptx`, `.ttir`, `.ttgir`, `.llir`, `.gz`, `build/`, `inputs/`, `raw/`, `snapshots/`, `*.log`, or `BRIEF_*.md`!
   - Copy into `studies/complexspinor-precast-bf16-64k/`:
     - All clean Python/CUDA/shell source files (`nl5.cu`, `compile.sh`, `attention.py`, `auditlib.py`, `calibration_audit.py`, `chart.py`, `decode.py`, `design.py`, `evaluate.py`, `fit.py`, `fused.py`, `guard.sh`, `inference.py`, `inspect_long.py`, `kernel_scan.py`, `lengths.py`, `lock.py`, `long_audit.py`, `memory.py`, `models.py`, `mount_test.py`, `online.py`, `onlinecheck.py`, `precast.py`, `precision.py`, `publication.py`, `rebuild.py`, `reproduce.sh`, `run_r4.py`, `seal.py`, and any other top-level `.py`/`.sh`/`.cu` scripts EXCEPT the raw-evidence-coupled `verify_astra38_gpu.py`/`mutate_astra38_gpu.py` — rename/strip any internal names cleanly!).
     - Compact data & decision artifacts (`ARCHIVE.csv`, `ATEN.csv`, `CAUSAL.csv`, `DECISIONS.json`, `FACTORIAL.csv`, `FP32.csv`, `LOCK.json`, `LOCK.sha256`, `LONG.csv`, `LONG_SEEDS.csv`, `MUTATIONS.json`, `ONLINE.csv`, `PARITY.csv`, `PASSIVE.csv`, `POOLED.csv`, `PRECAST.csv`, `PREREGISTRATION.json`, `PREREGISTRATION.sha256`, `PROBES.csv`, `PROFILE.csv`, `R4.json`, `SERVING.csv`, `WORKER_ENERGY.csv`, `WORKERS.csv`, `SERVING_AND_64K_SCALING.svg`). Omit multi-MB raw dumps (`DEVICE_OPS.csv` 3MB and `FP32_ROWS.csv` if >500KB — instead include a compact `DEVICE_OPS_SUMMARY.csv` / `FP32_SUMMARY.json` if needed, keeping total PR size lean `< 2 MiB`!).
   - Scrub EVERY copied source/JSON/CSV/SVG file for host paths (`[REDACTED_SECRET:unix_home_path]`), internal IDs (`ASTRA`, `OPUS`, `CLAUDE`, `CODEX`, `GEMINI`, `VIBE`, `MISTRAL`, `SWARM`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`, `kaizen`, `aletheia`, `sprint_dec`, `codex_ultra_blitz`), and verify zero regressions!
     - **IMPORTANT:** If `PREREGISTRATION.json` / `LOCK.json` / `DECISIONS.json` / `R4.json` / `WORKERS.csv` contain internal labels or `/home/` paths, write clean public sanitized JSON/CSV copies OR strip paths/internal prefixes cleanly while documenting exact original SHA-256 receipts honestly without leaking any username or internal ID!
3. **Standalone `WEIGHTS=0` Verifier & Mutation Suite (`verify_study.py` + `mutate_study.py`):**
   - Pure Python stdlib ONLY (zero `torch`, zero `numpy`, zero bare `assert`s, checked via AST!).
   - `verify_study.py`:
     - Verifies `SHA256SUMS` for all files in the study directory.
     - Recomputes from raw `SERVING.csv` all pooled `tok/s`, `us/step`, `Delta us`, `tok/J`, `J/tok`, and verifies `15/15` strict wins of `NL5-precast` vs both `A` and `A-precast` (`B=1: 5,188.7 tok/s`, `B=128: 386,998.5 tok/s`, `64.55x` tok/s, `83.41x` tok/J vs `A-precast`), plus `3/3` per-seed strict wins across all 5 batch sizes.
     - Verifies matched BF16 pre-cast parity (`0` diffs across `67,104` bytes for `NL5-precast` and `cal2-precast`, `0/15` hidden/logit/cache mismatches) AND verifies the honest FP32 arithmetic divergence (`1,761/22,368` NL5, `1,929/22,368` cal2).
     - Verifies controlled `2x3` calibration lock (`cal2` `w15d1` failed validation qualification by 3 multi-hop hits `1,115 < 1,118`, passed `0/10` on both archived grids; original `NL5` passed `10/10` on both).
     - Verifies `16K/32K/64K` streaming accuracy (`NL5`: `95.31% -> 93.06% -> 16.75%`; `cal2`: `62.67% -> 61.02% -> 63.63%`) and exact FIFO attribution at `64K` (`193 + 906 = 1,099 / 1,152 = 95.40%` recoverable, `6,302` evictions, `17,990/18,432` exact facts, `1,152/1,152` exact questions; `0` evictions for `cal2`, `75,497,472` positions with `0` parity diffs).
     - Verifies `WORKERS.csv` clean teardown (`0` live bytes, `<= 2 MiB` post-exit) and `0` bare `assert`s across all `.py` files in the study directory.
   - `mutate_study.py`:
     - Runs at least `24` distinct in-memory negative mutation families covering serving pools, parity diffs, FP32 divergence, calibration lock, 64K FIFO counts, eviction totals, worker teardown, and SHA256SUMS integrity, requiring **100% kill rate (`0` survivors)**.
   - Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`, `0` stderr, byte-identical stdout) on BOTH `verify_study.py` and `mutate_study.py`!
4. **Prose & `apros` Gate (`0/0` strict):**
   - Write crisp, honest, Raz-voiced `README.md`, `REPORT.md` (clean adaptation of `ASTRA38_GPU_REPORT.md` with zero internal IDs/em-dashes/en-dashes/host paths), and `REPRODUCE.md`.
   - Include ALL honest negative/boundary findings prominently:
     - Full FP32 arithmetic diverges (`1,761` NL5 / `1,929` cal2 greedy bytes) while matched BF16 pre-casting is exact (`0` diffs).
     - No calibration candidate qualified (`cal2` fell 3 multi-hop hits short on validation and passed `0/10` on archived grids).
     - At `64K`, `NL5` collapses to `16.75%` due to `6,302` 32-slot FIFO evictions (`906` FIFO-caused misses out of `959` total misses; unlimited replay recovers `95.40%`), while `cal2` holds `63.63%` with `0` evictions.
     - Reference `kernels#96` and `kernels#97` cleanly as prior work in this repo.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, `REPRODUCE.md`, and the staged PR body file — require **0 failures AND 0 warnings**!
   - Run full zero-leak scan across ALL staged files: `0` `/home/` or `/Users/` paths, `0` internal IDs (`ASTRA`, `OPUS`, `CLAUDE`, `CODEX`, `GEMINI`, `VIBE`, `MISTRAL`, `SWARM`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`, `kaizen`, `aletheia`, `sprint_dec`, `codex_ultra_blitz`), `0` em/en dashes (`—`, `–`), `0` `@`-mentions, `WEIGHTS=0`, `0` `__pycache__`.
   - End the PR body with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
5. **Push, Open PR, Fresh-Clone Verify, Clean Up, & Write Receipt:**
   - Seal `SHA256SUMS` inside `studies/complexspinor-precast-bf16-64k/` and re-run `3x R4` AFTER final seal!
   - Commit, push `feat/complexspinor-precast-bf16-64k`, and open PR via `gh pr create --repo Moissanite-Labs/kernels ...`.
   - Re-fetch the LIVE PR body via `gh pr view <num> --repo Moissanite-Labs/kernels --json body -q .body` and run `verify_apros_gate.py --dupes --strict` + zero-leak scan on the live PR body!
   - Run ONE fast fresh clone (`git clone --depth 1 --branch feat/complexspinor-precast-bf16-64k ...`) into `$HOME/.cache/pr_stage/kernels_precast_64k_verify/`, run `sha256sum -c SHA256SUMS` + `3x R4` on `verify_study.py` and `mutate_study.py`, verify byte-identical digests, then **DELETE BOTH staging directories** (`rm -rf "$HOME/.cache/pr_stage/kernels_precast_64k" "$HOME/.cache/pr_stage/kernels_precast_64k_verify"`).
   - Write final concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_PRECAST_64K_SHIP_RECEIPT.md`
     with exact PR URL, commit SHA, file count, total size, `3x R4` digests, mutation kill count, `apros 0/0` confirmation, leak scan `0`, fresh-clone confirmation, and staging cleanup confirmation.
