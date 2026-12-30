# Task: Scrub and Ship Complex Spinor + Deterministic Graph-Memory Serving Study to `Moissanite-Labs/kernels`

You are a meticulous, zero-leak PR shipping engineer running **CPU-only** (`CUDA_VISIBLE_DEVICES=""`). Do NOT touch the GPU, do NOT run `torch` on CUDA, do NOT run Lean.

## Objective
Package and open a clean, branch-protected PR to **`Moissanite-Labs/kernels`** placing the completed RTX 3080 CUDA-graphed batched serving + activation-checkpointed training + deterministic typed graph-memory study (`T = 8,192`, `B = 1..128`) at:
- Target path: `studies/complex-spinor-graph-memory-serving/`
- Branch name: `feat/complex-spinor-graph-memory-serving`
- Source directory (READ-ONLY — do NOT modify files here!):
  `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra26_gpu_spinor_graph/`
- Stage clone directory (NEVER `/tmp`!): `$HOME/.cache/pr_stage/kernels_spinor_graph_serving/` (delete `rm -rf` after fresh-clone verification!)
- Fresh-clone verify directory: `$HOME/.cache/pr_stage/kernels_spinor_graph_verify/` (delete `rm -rf` after verification!)
- Final receipt file to write: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/ASTRA26_KERNELS_PR_SHIP_RECEIPT.md`

## Mandatory Scope, File Selection & Zero-Leak Hygiene

1. **Read Skills & Gates First:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
   - Every prose file (`README.md`, `REPORT.md`, staged PR body, and re-fetched live PR body after creation) MUST pass `verify_apros_gate.py --dupes --strict` with **0/0 findings**.
   - Zero em dashes (`—`), zero `@`-mentions, zero internal IDs (`ASTRA-26`, `ASTRA-26-GPU`, `ASTRA-24`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`, `AUDIT-*`), zero model/vendor/CLI names (`astra`, `codex`, `opus`, `claude`, `vibe`, `mistral`, `gemini`, `neon`), zero `/home/` paths or username (`shahid`) anywhere!
   - End the PR body with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
   - Commit message must have zero vendor or co-author trailers.

2. **Exact File Selection & Host-Artifact Exclusion:**
   - First inspect `verify_audit.py`, `mutations.py`, `replay.py`, `metrics.py`, and `PREREGISTRATION.json` in the source directory to see which files are required for self-contained CPU replay and auditing!
   - **STRICTLY EXCLUDE:** `ASTRA26_GPU.zip`, `raw/` (and all `*.log`, `*.run.json`, `*.power.json`, `*.post_mib`), `weights/` (ZERO binary model weights in git — `WEIGHTS=0`!), `astra26_gpu_spinor_graph.log`, `BRIEF_*.md`, `guard.sh`, `queue.sh`, `cpu.sh`, `package.py`, `RECEIPTS.sha256` (if referencing `raw/` or `weights/`), `__pycache__/`, `.pyc`.
   - Include clean study Python scripts (`check_corpus.py`, `decode.py`, `fit.py`, `graph.py`, `kernel_scan.py`, `limit.py`, `metrics.py`, `models.py`, `mutations.py`, `online.py`, `phase.py`, `plot.py`, `prompts.py`, `reduce.py`, `replay.py`, `retrieval.py`, `run_benchmark.py`, `run_r4.py`, `serving.py`, `stimuli.py`, `verify_audit.py`, `wiki_features.py`, `wiki.py`, `write_report.py`), compact primary artifacts (`CAPACITY.csv`, `CORPUS.json`, `DECODE.csv`, `DECODE_POOLED.csv`, `detectors.json`, `MUTATIONS.json`, `PHASE.csv`, `PREFIXES.json`, `PREREGISTRATION.json`, `PREREGISTRATION.sha256`, `R4.json`, `r4/{isolated,optimized,warnings}.stdout`, `RECALL.csv`, `SERVING.svg`, `TRAIN.csv`, `VERDICTS.json`, `WIKI_CLASSES.npz` [211 KB compact feature replay input if needed by `verify_audit.py` and verified leak-free!], `WIKITEXT.csv`, `WORKERS.csv`), plus clean `README.md`, `REPORT.md` (derived from `ASTRA26_GPU_REPORT.md` with internal titles/refs rewritten cleanly to public study names, e.g. `Moissanite-Labs/kernels#94` instead of `ASTRA-24`), and regenerated `SHA256SUMS`!
   - **Adaptation Rule (Same Clean Pattern as `kernels#94`):**
     - If `verify_audit.py`, `replay.py`, or `mutations.py` expects `raw/` or `weights/` or `RECEIPTS.sha256`, adapt them cleanly so the shipped bundle verifies 100% self-contained on CPU against all shipped CSV/JSON/detectors/replay artifacts without weakening ANY gate (`G1`–`G6`), paired-seed calculation, causal/graph replay, or mutation check!
     - If `PREREGISTRATION.json` or any JSON contains `/home/` paths or internal `ASTRA-26`/`ASTRA-24` identifiers, scrub ONLY those non-metric identifiers/paths, preserve the original preregistration SHA-256 (`4007f69e900442d8205da7830269fa98d329ca93982988c396d975407031280e`) alongside the public-release SHA-256 in `REPORT.md` and `verify_audit.py`, and document any adaptation transparently in `REPORT.md`!

3. **Scientific Honesty (Preserve Every Exact Result, Failed Gate & Scope Limit):**
   - **5/6 gates PASS (`G1`, `G3`, `G4`, `G5`, `G6`), `G2` FAIL (honest):**
     - `G1` (CUDA-graphed serving at `T = 8,192`): `C` wins all 3 metrics vs Flash SDPA `A` from `B = 1` (`5,071.3 vs 3,127.4 tok/s`, `15.86 vs 47.90 MiB`, `138.84 vs 79.84 tok/J`); `C+G` wins all 3 from `B = 8`. At `B = 128`: `C` `417,764.9 tok/s` (`70.20x`), `35.22 MiB`, `6,286.99 tok/J` (`83.40x`); `C+G` `285,179.8 tok/s` (`47.9x`), `42.43 MiB`, `7,085.01 tok/J` (`94.0x`) vs `A` `5,951.4 tok/s`, `4,135.97 MiB`, `75.38 tok/J` (`A` OOMs at `B = 237` / `7,612.46 MiB`). Explicitly preserve that `C+G` failed the strict `B = 1` all-seed test and `A` did not OOM by `B = 128`.
     - `G2` (Checkpointed training — **FAIL**): `C-ckpt` cut peak training allocation from `546.99` to `235.62 MiB` (below `A`'s `339.50 MiB`) with matching losses/parameter digests, winning all 3 metrics on `2/3` seeds (`24043`, `24089`) and missing `3/3` on seed `24017`.
     - `G3` (Held-out 1/2/3-hop typed graph retrieval at distance `4,000` & `8,000`): `C+G` `2,304/2,304` (`100.0%`, `1,152/1,152` counterfactual pairs) vs `A` `6/2,304`, `C/G-off` `7/2,304`, `H` `13/2,304`, scrambled-edge null `31/2,304` (`1.345%`), `72` causal cut tests with `0.0` max discrepancy. Preserve exact scope limits (typed byte protocol with supervised boundaries, task-specific fits, trigger precision `87.344%` / recall `100.0%`).
     - `G4` (`T = 4,096` cached `mod-32` phase extrapolation): `C+G` and `C` `652/768` (`0` trigger events) vs `R` `128/768`, `A` `0/768`.
     - `G5` (WikiText-2 at `T = 8,192`, zero domain flag): `C+G` `1.947023` vs `A` `2.344238` nats/byte, max degradation over `C` `0.000220` nats/byte (`4` overrides out of `1,572,864` test bytes).
     - `G6` (Audit): `3x R4` byte-identical, `0` mutation survivors, `SHA256SUMS` verified, board-level NVML power disclaimer preserved (`nvml_avg_power_w`, board-level `tok/J` not GPU-only, no idle subtraction).

4. **Mandatory Verification Gates (Staged AND Fresh Clone):**
   - `rg -a '/home/|shahid|ASTRA-26|astra26|ASTRA-24|astra24|codex|claude|opus|vibe|mistral|gemini|LPI-|SOP-|CS-[0-9]' studies/complex-spinor-graph-memory-serving/` -> `0` hits!
   - AST check: `0` bare `assert`s across all `.py` files!
   - `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_audit.py` and `mutations.py` -> byte-identical stdout SHA-256 across all 3 runs, `RC=0`, `0` mutation survivors!
   - Regenerate `SHA256SUMS` (all files in study dir except `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` (`RC=0`).
   - `verify_apros_gate.py --dupes --strict` `0/0` on `README.md`, `REPORT.md`, staged PR body, and re-fetched live PR body!
   - Push single clean commit on `feat/complex-spinor-graph-memory-serving` to `Moissanite-Labs/kernels`, open PR via `gh pr create`, re-fetch live PR body & check `apros 0/0`.
   - Fresh-clone pushed branch into `$HOME/.cache/pr_stage/kernels_spinor_graph_verify/`: verify `sha256sum -c SHA256SUMS`, `3x R4` parity on `verify_audit.py` + `mutations.py`, `git grep '/home/'` (`0`).
   - Delete BOTH `$HOME/.cache/pr_stage/kernels_spinor_graph_serving/` and `$HOME/.cache/pr_stage/kernels_spinor_graph_verify/`!

## Final Receipt (`ASTRA26_KERNELS_PR_SHIP_RECEIPT.md`)
Record live PR URL, commit SHA, file count, `SHA256SUMS` count/result (staged + fresh clone), `3x R4` SHA-256s for `verify_audit.py` & `mutations.py` (staged + fresh clone), mutation kill counts, `apros 0/0` on all 4 texts, `0` `/home/` & internal-ID leak confirmation, and confirmation both stage dirs were deleted.
