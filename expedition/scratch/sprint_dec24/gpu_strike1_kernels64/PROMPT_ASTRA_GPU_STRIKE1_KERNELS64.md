# RTX 3080 (`sm_86`) Cross-Vendor Hardware Replay of `Moissanite-Labs/kernels#64`

You are running an independent CUDA (`sm_86`) hardware verification strike on the local NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB VRAM) to cross-check the Apple Silicon M1 Max peer PR **`Moissanite-Labs/kernels#64`**.

## Background Context (Read First)
1. Read `$HOME/Projects/expedition/scratch/sprint_dec24/orda_aska_wave_dec27/ORDA_ASKA_CONVERGENCE_ANALYSIS.md` (focus on the `kernels#64` section) and `$HOME/Projects/expedition/scratch/sprint_dec24/orda_aska_wave_dec27/pr_raw/kernels_64.json` (or fetch the PR branch cleanly).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before drafting the staged GitHub reply comment.

## Strict Safety & Host Hygiene Rules
- **Host Guard (`K-06`):** Wrap every GPU build/run that touches the GPU via:
  ```bash
  python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- <command>
  ```
- **Temp Checkout Location:** Checkout `Moissanite-Labs/kernels` PR `#64` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/gpu_kernels64/` (create cleanly, remove temporary build binaries/checkout after saving logs & receipts, or leave zero weights/binaries inside `$HOME/Projects/expedition/`).
- **Zero Weights / Binaries in `expedition/`:** Store ONLY text receipts, JSON metrics, and markdown in `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/`.
- **Post-Run GPU Check:** After running the GPU workload, verify `nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader` shows `< 50 MiB` used and `0%` util.
- **No Unbounded Processes:** Never run `pkill -f` or `killall`. Cap CPU threads (`OMP_NUM_THREADS=4`).
- **Do NOT push or post to GitHub.** Stage the comment cleanly on disk; a separate light shipper will verify and post it.

## Exact Tasks
1. **Checkout PR #64 (`Moissanite-Labs/kernels#64`):**
   - Clone `Moissanite-Labs/kernels` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/gpu_kernels64/repo` and fetch `pull/64/head:pr-64` (record exact commit SHA).
   - Inspect all files added/changed in PR #64 (especially `serial.cu`, any CUDA/Metal harnesses, test scripts, and README/docs).
2. **Verify Local CUDA Toolchain & GPU State:**
   - Record exact `nvidia-smi` GPU name, driver version, CUDA version, `nvcc --version`, compute capability (`sm_86`).
3. **Compile and Execute `serial.cu` (and any other CUDA kernels in PR #64) on RTX 3080 (`sm_86`):**
   - Compile `serial.cu` cleanly targeting `-arch=sm_86` (and check whatever exact compiler flags PR #64 specifies, plus check whether `--fmad=true` vs `--fmad=false` or default flags match the PR's instructions/arms).
   - Execute under `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900`.
   - Compare every single output word (all `245,936` FP32 words, or exact count reported by PR #64) bit-for-bit against:
     (a) the exact integer / Python oracle in PR #64 (and/or an independent zero-shared-code exact Python `fractions.Fraction`/`int` RNE verifier), AND
     (b) the peer's published Apple Silicon M1 Max witness digest(s) (e.g., `e5248b86` and any per-arm digests in PR #64).
   - If ANY single word differs between RTX 3080 `sm_86`, M1 Max, and the exact oracle: isolate the minimal counterexample (exact index, inputs, hex bit patterns, ULP diff, FMA vs split-mul-add explanation) and verify whether it reproduces deterministically across 3 runs!
   - If bit-exact parity holds across all words and arms: verify determinism across 2-3 independent runs and record wall time + exact SHA-256 / CRC / witness digests.
   - Also run any Gaussian LUT4 / sign-splitting / non-free obstruction test in PR #64 on RTX 3080 (`sm_86`) if CUDA code exists for it, and verify exact match with our prior CPU check (commuting `3860` & `5144` or whatever exact indices PR #64 tests).
4. **Stage Peer Reply Comment (`COMMENT_KERNELS64_RTX3080.md`):**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/COMMENT_KERNELS64_RTX3080.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - **CRITICAL:** Do NOT include `> Automated posting by agentic team with human oversight.` because `Moissanite-Labs/kernels#64` already carries that footer on an earlier comment in the same thread!
   - Include: exact PR commit SHA tested, RTX 3080 `sm_86` + `nvcc` + driver version, exact compile flags, exact word-for-word parity counts & witness digests vs M1 Max & exact oracle, any discrepancies (or explicit confirmation of 0-bit diff across all words), and next concrete step if relevant.
   - **Zero** internal IDs (`LPI-`, `SOP-`, `V19`, `Track S`, `CS-`, `K-06`, `AUDIT-`), **zero** `/home/` paths, **zero** em-dashes (`—`), **zero** vendor/model/CLI names.
   - Run:
     ```bash
     python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/COMMENT_KERNELS64_RTX3080.md" --dupes --strict
     ```
     Fix until **`0 failure(s), 0 warning(s)`**!
5. **Cleanup & Write Receipt (`ASTRA_GPU_STRIKE1_RECEIPT.md`):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/gpu_kernels64/` cleanly after verifying all outputs are saved in `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/`.
   - Confirm `nvidia-smi` shows `< 50 MiB` VRAM used and `0%` GPU util.
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/ASTRA_GPU_STRIKE1_RECEIPT.md` with:
     - Exact PR #64 commit SHA and files verified
     - Exact hardware/toolchain versions (`sm_86`, driver, `nvcc`)
     - Exact commands, compile flags, determinism counts, and witness digests (RTX 3080 vs M1 Max vs exact oracle)
     - Any divergences or obstructions found (exact hex/indices)
     - Post-run `nvidia-smi` reading and temp cleanup confirmation
     - `verify_apros_gate.py --dupes --strict` verdict (`0 failure(s), 0 warning(s)`) for `COMMENT_KERNELS64_RTX3080.md`
