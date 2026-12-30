# Vibe Flash PR Shipper Brief: Ship Door 45 (CUDA-Graph L2-Crossover `Kalman_CSp1 × Zorn 8D + LUT4` + Learned Symbolic Graph Trigger + Live RTX 3080 Verified Study) to `Moissanite-Labs/kernels`

**Model:** `vibe mistral-5-0-flash`. **Zero Gemini tokens.** Follow `apros` (`~/.agents/skills/apros/SKILL.md`, `verify_apros_gate.py --dupes --strict` MUST exit `0` with `0` failures and `0` warnings on PR title, PR body, `README.md`, and `REPORT.md`!).

## Source Directory & Mandatory Live Verification State
Source dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door45_braided_v2_l2_symbolic`
- Live RTX 3080 run COMPLETED and AUDITED (`gpu/STAGE1_VERDICT.json`, `receipt_sha256=c0635447126920bae5a8b945198499ee7d9fb88167b59dbf0b93d2f8e3254ba6`, `prereg_sha256=0370ced646361102aac243884b6dfc7b252315f372b8093bd53012058a7b1cea`).
- **HONEST PREREGISTERED VERDICT (NEVER MOVE GOALPOSTS!):** `5/6 PASS`, overall preregistered verdict `KILL` solely because `KG-1` demanded `>= 2.00x tok/s` over RoPE at every `L=2048` cell including toy width `d=256`, which measured `1.9117x tok/s` (`-4.4%` below `2.00x`, while still hitting `2.8067x tok/J` on `KG-3`!).
- **HEADLINE LIVE RTX 3080 NUMBERS (ALL AUDITED, `18/18` MUTATIONS REJECTED, `2 MiB` CLEAN EXIT VRAM, `198.85s` WALL TIME):**
  - `KG-2` PASS: `3,456/3,456` (`100%`) signed `2T` exact preservation, `0.0000` positive `bpb` drift across all 3 seeds, max mixed penalty `+0.009272 bpb`, destructive transport control confirmed.
  - `KG-3` PASS (Gross NVML `tok/J`): `2.81x` (`d=256`), `4.93x` (`d=1024`), `6.37x` (`d=2048, 4L`), `6.38x` (`d=2048, 12L`), **`8.30x` (`d=4096, L=2048`)** joint over RoPE; incremental `1.74x` (`d=256`) -> `3.08x` (`d=1024`) -> `4.17x` (`d=2048`) -> **`5.87x` (`d=4096`)** over dense Kalman!
  - `KG-4` PASS: Learned low-rank symbolic graph trigger + typed executor + Riccati verifier hit **`280/280` (`100%`)** exact held-out symbolic graph accuracy (`+31.43 pp` min gain over innovation routing), **`0/280`** matched-twin swap, **`1/560`** false triggers!
  - `KG-5` PASS: Strictly monotone incremental `tok/s` speedup across widths (`1.495x` at `d=256`, `2.594x` at `d=1024`, `4.143x` at `d=2048`, **`5.858x` at `d=4096`**), bandwidth linear fit $R^2 = 0.999912$ (`17.25 us/MiB`), completely inverting the ungraphed `d=256` slowdown (`0.47x` -> `1.50x`, `d* < 256`).
  - `KG-1` (`d >= 1024` real widths): `4.18x` (`d=1024, L=2048`), `6.31x` (`d=2048, 4L, L=2048`), `6.37x` (`d=2048, 12L, L=2048`), **`8.28x tok/s` (`d=4096, 4L, L=2048`)** joint over RoPE; `2.60x` -> `4.15x` -> **`5.86x`** incremental over dense Kalman! (Only `d=256, L=2048` at `1.9117x` missed the preregistered `2.00x` floor.)
  - `KG-6` PASS: `198.85s <= 280s`, `0 B` CUDA leak, `2 MiB` exit VRAM, `audit45.py` `18/18` mutation rejections!

## Staging & Packaging Rules (STRICT)
1. Clone `Moissanite-Labs/kernels` into **`$HOME/.cache/pr_stage/kernels-door45`** (NEVER `/tmp`!). Check open PRs (`gh pr list`) and existing `studies/` layout so we match repo conventions cleanly (e.g. compare against PR #87 `braided-kalman-zorn-graph` or `studies/kalman-zorn-graph-v2-l2-crossover/`).
2. Stage clean code, assets, preregistration, live `gpu/STAGE1_VERDICT.json`, verifier/audit scripts, `README.md`, and an updated `REPORT.md` (updated from the pre-GPU draft to incorporate the live RTX 3080 verdict, full 14-cell table, `audit45.py` `18/18` receipt, honest `5/6 PASS` / `KG-1` `d=256=1.9117x` disclosure, AND a direct **Apple Silicon M1 Max SLC-crossover handoff section** for `@orda-aska` comparing RTX 3080 4 MiB L2 vs M1 Max 48 MiB SLC / unified bandwidth!).
3. **CRITICAL HYGIENE:**
   - **Resolve symlink `data`** properly (inspect what files in `data` are actually needed and how small they are — NEVER copy huge binary weights or broken symlinks! If `data` is small text/JSON datasets < 5 MB, copy only the exact files needed by `run_door45_gpu_bench.py` / `audit45.py`, or verify exact sizes first!).
   - **EXCLUDE:** `astra_ultra_door45.log`, `vibe_*.log`, `__pycache__`, `.pyc`, any tarballs/zips/large checkpoints.
   - **ZERO internal IDs** in public filenames, code comments, `README.md`, `REPORT.md`, PR title, or PR body: **NEVER write `Door 45`, `Door 40`, `Door 30`, `LPI-*`, `SOP-*`, `CS-*`, `Track S*`, `KG-1`..`KG-6`** (wait: check if `audit45.py` / `gpu/STAGE1_VERDICT.json` uses `"KG-1"` as JSON keys — DO NOT mutate the sealed `PREREG_SHA256SUMS` or `gpu/STAGE1_VERDICT.json`! Just keep the JSON receipt immutable so `audit45.py` passes replay `100%`, and in public prose/titles/README/PR body refer to `Gate 1`..`Gate 6` or describe the six preregistered checks cleanly and NEVER use `Door 45`, `Door 40`, `LPI-*`, `SOP-*`, `CS-*`, `/home/<user>`, or any model/vendor/CLI names!).
   - **Wait on `PREREG_SHA256SUMS` immutability:** Because `audit45.py gpu/STAGE1_VERDICT.json` checks `PREREG_SHA256SUMS` against the exact scripts (`audit45.py`, `run_door45_gpu_bench.py`, etc.), keep the sealed script filenames untouched inside the study directory so `CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B audit45.py gpu/STAGE1_VERDICT.json` passes `RC=0` with `18/18` mutation rejections INSIDE THE FINAL STAGED GIT CLONE! Also strip any `[REDACTED_SECRET:unix_home_path]` literal path from unsealed prose (`README.md`, `REPORT.md`, PR body) — verify zero `/home/` hits across the entire staged directory!
4. **Verification inside the final staged git clone (CPU-only, `CUDA_VISIBLE_DEVICES=""`):**
   - Run `CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B audit45.py gpu/STAGE1_VERDICT.json` -> MUST exit `0` with `18/18` rejected mutations and `receipt_sha256` match!
   - Run `sha256sum -c PREREG_SHA256SUMS` -> exit `0`!
   - Run R4 3-mode parity on `r4_45.py` or CPU smoke if fast (`<= 60s`, zero GPU access).
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on PR title, staged PR body, `README.md`, `REPORT.md` -> MUST be **`0` failures, `0` warnings**!
   - Run `grep -rnE "[REDACTED_SECRET:unix_home_path]|Door 45|Door 40|Door 30|LPI-|SOP-|CS-[0-9]|Track S|codex|astra|gemini|claude|mistral|vibe" README.md REPORT.md PR_BODY.md` -> MUST be 0 hits!
5. **Open PR on `Moissanite-Labs/kernels`:**
   - Branch: `feat/kalman-zorn-l2-crossover-symbolic-routing` (base `main`).
   - Push & open PR via `gh pr create`.
   - Re-fetch live PR body via `gh pr view <num> --json body -q .body` and re-run `verify_apros_gate.py --dupes --strict` on the live fetched body -> `0/0`!
   - Delete `$HOME/.cache/pr_stage/kernels-door45` after verifying PR live.
6. **Write Receipt:**
   - Write `KERNELS_DOOR45_PR_RECEIPT.md` in the current working directory (`door45_braided_v2_l2_symbolic/`) with PR URL, branch, commit SHA, file count, live `audit45.py` output summary, `apros` 0/0 results, and staging cleanup confirmation.
