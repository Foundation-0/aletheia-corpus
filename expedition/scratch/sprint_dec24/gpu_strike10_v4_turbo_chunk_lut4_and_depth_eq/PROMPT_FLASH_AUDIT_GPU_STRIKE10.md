You are an independent, adversarial systems/CUDA/empirical-ML auditor performing a **blinded 7-gate audit** + **`SOP-27` Retrodictive Future-Back Inversion & Recursive "Why?" Peel** of a real-silicon GPU benchmark package.

EXECUTION RULES (CRITICAL):
- **NEVER call `self.wait` or sleep/poll!** Run synchronous bash commands only.
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the RTX 3080 GPU!**
- **READ-ONLY SOURCE:** NEVER modify anything inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/`. Copy it into `/tmp/audit_g10_sandbox` for all compilation/replay tests and DELETE `/tmp/audit_g10_sandbox` + any temp scripts before finishing!
- ZERO model/vendor/CLI/agent names in any public deliverable check (measurement library provenance keys like `pynvml`/`torch_version` in telemetry JSON are fine if documented).

TARGET DELIVERABLE (READ-ONLY):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/`
(Cross-check summary claims against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/GPU_STRIKE10_RECEIPT.md` for consistency ONLY — internal receipt names MUST NOT appear in `deliverable/`.)

EXECUTE ALL 7 BLINDED AUDIT GATES:
1. **Gate 1 — Manifest, size, weights, hygiene, `apros`:**
   - Run `sha256sum -c SHA256SUMS` inside source deliverable -> 100% OK, 0 failures.
   - Confirm total size `< 15 MiB`, `0` model weights (`*.pt/*.pth/*.bin/*.safetensors/*.gguf/*.ckpt/*.npy/*.npz`), `0` ELF/shared objects, `0` `.lake/`/`__pycache__`/`*.pyc`, `0` `.log` files in `SHA256SUMS`.
   - Grep entire deliverable for `/home/`, `/Users/`, em dashes (`—`) in prose, internal IDs (`GPU_STRIKE*`, `OPUS56_*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), secrets. Must be ZERO!
   - Verify the uncontrolled-laptop GPU board-only NVML disclaimer is present in BOTH `README.md` AND `RESULTS.md` AND raw NVML telemetry JSONs!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict` -> MUST be `0/0`!
2. **Gate 2 — CPU-only 3-mode byte-identical replay:**
   - In `/tmp/audit_g10_sandbox`, execute the package's CPU replay script under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (or `bash reproduce_cpu.sh` + verify all 3 modes explicitly!). Confirm exit 0 and byte-identical stdout SHA-256 across all 3 modes!
3. **Gate 3 — CUDA & Python static hygiene (`nvcc` + AST):**
   - Compile EVERY `.cu` file in `/tmp/audit_g10_sandbox` cleanly for `sm_86` (`nvcc -std=c++17 -O3 -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-Wconversion` or `bash src/build.sh` — CPU-only compile, NEVER run GPU kernels!). Confirm exit 0 & 0 warnings!
   - Run a clean throwaway AST check over EVERY `.py` file in `/tmp/audit_g10_sandbox`: confirm ZERO bare `assert` statements, ZERO shadowed nested loop variables, ZERO mutable defaults, ZERO unguarded eval/exec.
4. **Gate 4 — Independent zero-shared-code numerical recomputation from raw JSONs:**
   - Write a fresh zero-shared-code stdlib Python audit script in `/tmp/audit_g10_zsc.py` (delete at teardown) that reads ONLY the raw JSON / NVML result files in `deliverable/` and independently recomputes:
     * Exp 1 (`v4-Turbo` vs `bnb`, `bnb_cached`, `nf`, `v4`): all 6 axes (KL, Top-1, Raw PPL, Fitted PPL, paired median `tok/s` & `tok/J` ratios), plus `0/384` greedy flips, `0.0` max abs diff, `6/6` full-logit hashes.
     * Exp 2 (`chunk_lut4_gemv.cu` & `chunk_gemv_bf16.cu` isolated `0` mismatches & speedups `W=4,6,8`; Suite A `59.458 tok/s` / `1.644x` vs Turbo / `3.073x` vs `v4_ref` & Suite B `0.9999x`, `2,304/2,304` exact tokens & `18/18` final cache hashes).
     * Exp 3 (Depth-essential pointer mask across seeds `11, 22, 33`: `A` vs `B` vs `C` accuracy, hard accuracy, loss, exit %, `1.292-1.302x` speed & `1.288-1.301x` `tok/J` ratios, repeat parity).
     * All 10 NVML stage telemetry summaries (sample counts, ~100 Hz rate, peak board MiB `<= 5.8 GiB`, `live_bytes == 0`, `post_mib < 50`).
   - Verify EVERY number reported in `README.md`, `RESULTS.md`, and `GPU_STRIKE10_RECEIPT.md` matches your independent recomputation (flag any discrepancy as R1/R2/R3!).
5. **Gate 5 — Honest Scope & Adversarial Anti-Overclaim Audit:**
   - Check that Exp 1 honestly notes the second-iteration engineering refinement (`30.9 -> 36.885 tok/s`) without hidden replication claims, that Exp 2 honestly distinguishes isolated cache-reuse assumptions (no hardware transaction counter) and notes workspace memory (`430 MB` snapshot+workspace), and that Exp 3 honestly scopes the pointer mask as synthetic bounded message passing (NOT general natural language or equilibrium convergence!).
6. **Gate 6 — `SOP-27` Retrodictive Future-Back Inversion & Recursive "Why?" Peel:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/SOP27_WHY_PEEL_GPU_STRIKE10.md` containing:
   - Stage A -> B bare-operator extraction for all 3 wins (`half2` LUT + `uint4` coalesced decode + precomputed modulation; weight-read amortization + exact reduction-tree associativity + zero-weight suffix-Trie speculation; causal bounded-depth monotonicity + static two-graph zero-sync dispatch).
   - Future-back inversion (why did prior `v4` sit at `19.57 tok/s` when exact bit-identical weights ran at `36.885 tok/s` and `59.46 tok/s` with zero-weight lookup?).
   - 5-layer recursive "Why?" peel + explicit T1-T4 false-bedrock sieve.
   - Bare-operator transfer matrix to our other pillars (including `LPI-411` medium deconvolution / static mirror-aberration equalization & `SphereMap`/`Weft`/`Dory`!).
7. **Gate 7 — Teardown & Final Verdict:**
   - Delete `/tmp/audit_g10_sandbox`, `/tmp/audit_g10_zsc.py`, and all temp files; verify source deliverable untouched & `sha256sum -c SHA256SUMS` still 100% OK.
   - Write final verdict report (`VERDICT: PASS` or `FAIL`, defect counts `R1_critical`, `R2_major`, `R3_minor`, command/digest receipts) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/AUDIT_FLASH_GPU_STRIKE10_VERDICT.md`.
