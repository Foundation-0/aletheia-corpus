# Task: Scrub and Ship Complex Spinor Long-Context Scaling Study to `Moissanite-Labs/kernels`

You are a careful, zero-leak PR shipping engineer running **CPU-only** (`CUDA_VISIBLE_DEVICES=""`). Do NOT touch the GPU, do NOT run `torch` on CUDA, do NOT run Lean.

## Objective
Package and open a clean, branch-protected PR to **`Moissanite-Labs/kernels`** placing the completed RTX 3080 long-context crossover study (`T = 1024..8192`) at:
- Target path: `studies/complex-spinor-long-context-scaling/`
- Branch name: `feat/complex-spinor-long-context-scaling`
- Source directory (read-only reference): `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra24_gpu_long_context/`
- Stage clone directory (NEVER `/tmp`!): `$HOME/.cache/pr_stage/kernels_long_context_scaling/` (MUST delete `rm -rf` after fresh-clone verification!)
- Final receipt file to write: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/ASTRA24_KERNELS_PR_SHIP_RECEIPT.md`

## Mandatory Scope, Hygiene & Verification Rules

1. **Read Skills & Gates First:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` (and check `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`).
   - Every prose document (`README.md`, `REPORT.md`, staged PR body file, and re-fetched live PR body after creation) MUST pass `verify_apros_gate.py --dupes --strict` with **0/0 findings**.
   - Raz's voice, British/clean direct prose, ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`ASTRA-24`, `ASTRA-24-GPU`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`), ZERO model/vendor/CLI names (`codex`, `astra`, `opus`, `claude`, `vibe`, `mistral`, `gemini`, `neon`), ZERO `/home/` host paths anywhere!
   - End the PR body with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`

2. **Exact File Selection & Host-Artifact Exclusion:**
   - Clone `https://github.com/Moissanite-Labs/kernels.git` (or `gh repo clone Moissanite-Labs/kernels`) into `$HOME/.cache/pr_stage/kernels_long_context_scaling/` on a fresh branch from `origin/main`.
   - Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra24_gpu_long_context/verify_audit.py` and `mutations.py` first to see which data/JSON/CSV files they read!
   - Include ONLY the clean study source scripts (`kernel_scan.py`, `models.py`, `numerical.py`, `stimuli.py`, `run_benchmark.py`, `reduce_results.py`, `crosscheck.py`, `check_corpus.py`, `verify_audit.py`, `mutations.py`, `run_r4.py`, `visualize.py`, `write_report.py`), compact primary artifacts (`PREREGISTRATION.json`, `PREREGISTRATION.sha256`, `CORPUS.json`, `ENVIRONMENT.json`, `CPU_REPLAY.json`, `TRAIN_SCALING.csv`, `DECODE_SCALING.csv`, `WIKITEXT_NLL.csv`, `EXTRAPOLATION.csv`, `NEEDLE_RECALL.csv`, `NVML.json`, `VERDICTS.json`, `MUTATIONS.json`, `R4.json`, `r4/{isolated,optimized,warnings}.stdout`, `SCALING.html`), plus clean `README.md`, `REPORT.md`, and regenerated `SHA256SUMS`.
   - **STRICTLY EXCLUDE:** `ASTRA24_GPU.zip`, `scan_arrays.npz`, `raw/` (and all `*.log`, `*.run.json`, `*.power.json`, `*.post_mib`), `astra24_gpu_long_context.log`, `BRIEF_*.md`, `guard.sh`, `queue.sh`, `package.py`, `RECEIPTS.sha256` (if host-coupled to `raw/`), `__pycache__/`, `.pyc`.
   - **CRITICAL:** If `verify_audit.py` or `mutations.py` checks `RECEIPTS.sha256` or `raw/` or `scan_arrays.npz` or `ENVIRONMENT.json` fields containing host paths/usernames, adapt `verify_audit.py` cleanly so it verifies all shipped primary CSV/JSON/preregistration/CPU-replay/NVML/verdicts artifacts self-contained on CPU without needing the excluded 35 MB `raw/` or `scan_arrays.npz` — and NEVER weaken any numerical, statistical, paired-win, gate (`G1`–`G6`), or mutation check! Keep `PREREGISTRATION.json` intact (check if it has any `/home/` or `ASTRA-24` strings; if `PREREGISTRATION.json` has a `/home/` path or internal ID, document the original SHA-256 honestly in `REPORT.md` or strip ONLY non-metric host paths and clearly note if SHA-256 was re-pinned for public release, WITHOUT fabricating preregistration provenance!). Even better: inspect `PREREGISTRATION.json`, `CORPUS.json`, `ENVIRONMENT.json`, `CPU_REPLAY.json`, `VERDICTS.json`, `NVML.json`, `MUTATIONS.json`, `SCALING.html`, and all `.py` files with `rg -a` for `/home/`, `shahid`, `ASTRA`, `codex`, `claude`, `opus`, `vibe`, `mistral`, `gemini`, `LPI-`, `SOP-` before staging.

3. **Scientific Honesty (Preserve Exact Numbers & Failed Gates):**
   - Headline result MUST remain 100% honest: **No all-metric crossover through `T = 8,192` bytes (`G1 PASS`, `G4 PASS`; `G2/G3/G5/G6 FAIL`).**
   - Preserve exact measured numbers at `T = 8,192`:
     - Complex Spinor 1-Step (`C`) vs Flash SDPA (`A`): training `19.994 vs 32.898 ms/step` (`1.65x` faster), training NVML `6,111 vs 3,449 tok/J` (`1.77x`), WikiText-2 test NLL `1.94695 vs 2.34370 nats/byte` (`-0.39675`, `12/12` wins across `T=1024..8192`), cache `44,032 B vs 33,681,408 B` (`765x` smaller).
     - Real Diagonal 1-Step (`R`) led raw training speed/energy (`16.656 ms/step`, `7,951 tok/J`).
     - At `T = 4,096` (`32x` `mod-32` phase extrapolation), complex phase cleanly separated from real decay: `H: 700/768`, `C: 652/768` vs `R: 128/768` and `A: 0/768`.
     - Honest remaining gaps: Flash SDPA (`A`) kept peak training allocation (`339.50 vs 546.99 MiB`) and eager `B=1` pooled decode latency (`1.358 vs 1.622 ms/byte`), and all dense neural cores collapsed on distance-`4,000` verbatim key-value retrieval (`A: 8`, `C: 9`, `R: 7`, `H: 26` out of `384`), motivating CUDA-Graphed batched decode, activation checkpointing, and a separate deterministic external memory layer.
   - Include the NVML telemetry disclaimer (`nvml_avg_power_w`, board-level NVML `tok/J` vs GPU-only).

4. **Mandatory Verification Gates (Staged AND Fresh Clone):**
   - Run `rg -a '/home/|shahid|ASTRA-24|astra24|codex|claude|opus|vibe|mistral|gemini|LPI-|SOP-|CS-[0-9]' studies/complex-spinor-long-context-scaling/` -> MUST be `0` hits!
   - Check zero bare `assert`s in `*.py` (`ast` check -> `0`).
   - Run `3x R4` parity on CPU (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) of `verify_audit.py` and `mutations.py` -> byte-identical stdout SHA-256 across all 3 runs, `RC=0`, `0` mutation survivors (target `560/560` or full suite `100%` kill rate).
   - Regenerate `studies/complex-spinor-long-context-scaling/SHA256SUMS` covering every file in the study directory (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` (`RC=0`).
   - Run `verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, and staged PR body -> `0/0` on every file.
   - Single clean commit on `feat/complex-spinor-long-context-scaling`, check `git grep '/home/'` (`0` hits) and `git status` (only files under `studies/complex-spinor-long-context-scaling/`).
   - Push branch (`git push -u origin feat/complex-spinor-long-context-scaling`) and open PR via `gh pr create`.
   - Re-fetch live PR body via `gh pr view <num> --repo Moissanite-Labs/kernels --json body -q .body` and run `verify_apros_gate.py --dupes --strict` on it (`0/0`).
   - Fresh-clone the PR branch into `$HOME/.cache/pr_stage/kernels_long_context_verify/`, run `sha256sum -c SHA256SUMS`, `3x R4` parity on `verify_audit.py` + `mutations.py`, and `git grep '/home/'` (`0`).
   - Delete BOTH `$HOME/.cache/pr_stage/kernels_long_context_scaling/` and `$HOME/.cache/pr_stage/kernels_long_context_verify/`!

5. **Write Final Receipt (`ASTRA24_KERNELS_PR_SHIP_RECEIPT.md`):**
   - Record exact live PR URL, commit SHA, file count, `SHA256SUMS` count/result, `3x R4` SHA-256s (staged + fresh clone), mutation kill count, `apros 0/0` checks (all 4 texts including live PR body), `0` `/home/` & internal-ID leak confirmation, and confirmation that both stage dirs were deleted.
