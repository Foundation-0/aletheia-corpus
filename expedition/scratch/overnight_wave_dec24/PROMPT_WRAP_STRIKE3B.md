# Strike 3B Wrap-Up, R4 Audit & PR Ship (Fast `vibe` Worker — ZERO GPU TOUCH!)

`task-80900` (`qwen4-max`) completed the live RTX 3080 GPU experiment (`STAGE1_VERDICT_3B.json`, 134 KB) and hit its 1200s wall-clock cap just before writing `SUMMARY_STRIKE3B.md` and `SHA256SUMS`.
**DO NOT RUN ANY GPU CODE** (another worker owns the GPU lock!). CPU-only audit, summarization, why-peel verification, and PR shipping only!

## Directory to Inspect
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike3b_layer2_inversion/`
Inspect ALL files (`STAGE1_VERDICT_3B.json`, `exp_layer2_inversion.py`, `smoke_cpu.py`, `strike_runtime_3b.py`, `run_guarded.sh`, `receipts/*`, `verification/*`, `cartography/*`).

## Tasks
1. **Verify Exact Results from `STAGE1_VERDICT_3B.json` (NO GUESSING — exact numbers only!):**
   - Extract the exact Grammar and CPython paired-seed BPB numbers across ALL tested arms (flat, Layer 1, Layer 2 Entropy-Spike / Factored Super-Symbol Target Head, reversed/shifted/misaligned nulls!), parameter counts, dense FLOP counts, roundtrip/idempotency lossless codec audits, NVML power/energy telemetry, peak VRAM, and exit `memory_allocated() == 0`.
   - Confirm whether `KG-ML-1B` (Causal Entropy-Spike Boundaries and/or Lossless Factored Layer-2 Discrete Super-Symbol Target Head) **PASSED** or **FAILED** against the misaligned/reversed null gates (`>= +0.01 BPB` or preregistered threshold)! Be 100% brutally honest (Law 4).
2. **Run CPU-only R4 3-Mode Verification (`CUDA_VISIBLE_DEVICES=""`):**
   - Run `smoke_cpu.py` (or any existing CPU verifier in `verification/`) across `-I -B`, `-I -O -B`, and `-I -B -W error` (using `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""`) and verify `py_compile` + zero bare `assert`s + byte-identical stdout!
   - Write `SHA256SUMS` covering all verified files in `strike3b_layer2_inversion/`.
3. **Write `SOP27_WHY_PEEL_STRIKE3B.md` (inside `strike3b_layer2_inversion/`):**
   - Concise, honest SOP-27 Why-Peel explaining what the live GPU numbers actually proved (whether factored discrete super-symbol targets broke the reversed-null wall from Strike 3, OR if another deeper structural obstruction emerged!).
4. **Ship Clean Standalone PR to `Moissanite-Labs/weft`:**
   - Branch `feat/layer2-super-symbol-inversion` off `origin/main` in a fresh `/tmp/wt_strike3b_ship` clone (NEVER conflict with open PR `#517`! Place files cleanly under `experiments/layer2-discrete-super-symbol/`).
   - Include plain-English first-principles `README.md` + exact paired-seed BPB & NVML tables + honest PASS/FAIL verdict + verified scripts + `STAGE1_VERDICT_3B.json` + cleaned why-peel + `SHA256SUMS`.
   - Enforce `apros` prose rules strictly: **ZERO** em dashes (`—`), **ZERO** internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Track S*`, `AUDIT-*`, `Strike 3B`), **ZERO** `/home/<user>` paths, **ZERO** secrets.
   - Verify `sha256sum -c SHA256SUMS`, open PR (verify `OPEN` + `MERGEABLE`), post a brief update on `Moissanite-Labs/quant#140`, and delete `/tmp/wt_strike3b_ship`!
5. **Write `<=25`-line Summary:**
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike3b_layer2_inversion/SUMMARY_STRIKE3B.md`
   Include exact Grammar & CPython BPB tables, exact PASS/FAIL verdict on every arm, NVML telemetry, R4 receipt SHA-256, PR URL, and cleanup confirmation!
