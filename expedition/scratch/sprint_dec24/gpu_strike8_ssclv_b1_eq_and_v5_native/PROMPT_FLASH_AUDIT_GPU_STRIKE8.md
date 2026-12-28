You are an independent blinded auditor running a strict 7-gate verification + SOP-27 recursive Why-Peel on a GPU systems/ML package (`deliverable/`).

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER run GPU benchmarks or touch the RTX 3080!
- Treat `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/deliverable/` as STRICTLY READ-ONLY! Do NOT edit any file inside it.
- NEVER call `self.wait` or background subshells! Run each bash command synchronously in 5-6 consolidated shell commands so the entire audit completes cleanly in <8 minutes.
- Copy `deliverable/` to `/tmp/audit_g8_sync`, run all checks there, and DELETE `/tmp/audit_g8_sync` before exiting.
- Keep your verdict and Why-Peel completely blinded: ZERO model/vendor/CLI/agent names.

TARGET:
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/deliverable/`
- Companion receipt (read-only context for consistency cross-check): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/GPU_STRIKE8_RECEIPT.md`

RUN ALL 7 GATES INDEPENDENTLY:

1. **Gate 1 — Manifest, File-Type & Hygiene Scan:**
   - `rm -rf /tmp/audit_g8_sync && cp -r [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/deliverable /tmp/audit_g8_sync`
   - Run `cd /tmp/audit_g8_sync && sha256sum -c --status SHA256SUMS` and report exact file count (`101`).
   - Verify ZERO weights (`.safetensors`, `.bin`, `.pt`, `.pth`, `.gguf`), ZERO ELF binaries / `.so` / `.o` / `.a`, ZERO `__pycache__`/`*.pyc`, ZERO `/home/` host paths, ZERO internal tracking IDs (`GPU_STRIKE*`, `STRIKE*`, `Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `AUDIT-*`, `CS-*`), ZERO model/CLI/agent names in ALL files (including decompressed `.gz` telemetry if any).

2. **Gate 2 — Independent 3-Mode CPU Replay (`reproduce_cpu.sh`):**
   - Run `reproduce_cpu.sh` (or the exact underlying Python replay scripts) in `/tmp/audit_g8_sync` under all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`).
   - Confirm exit code 0 in all 3 modes AND byte-identical stdout SHA-256 across all 3 modes, matching `0fb873ea49d3fdefb64df3830de963734a546e6fea62c061bf0a8be1e4876c79` (or exact measured SHA-256) and consistent with `RESULTS.md` and `README.md`.

3. **Gate 3 — Independent CUDA Compile Gate (CPU-only `nvcc`, NO GPU execution):**
   - Inspect all `.cu` / `.cuh` / `.cpp` files in `/tmp/audit_g8_sync/src/` (and confirm ZERO conditional CUDA graph calls `cuGraphInstantiateWithFlags` / `cudaGraphConditionalHandle` if banned).
   - Compile each `.cu` file independently with `nvcc -std=c++17 -O3 -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-Wconversion` to `/tmp/audit_g8_sync/_compile_test/` (then delete `_compile_test/`). Must exit 0 with 0 warnings!

4. **Gate 4 — Python AST & CodeQL-Class Static Security Audit:**
   - Parse AST of EVERY `.py` file in `/tmp/audit_g8_sync/`:
     - Confirm `0` bare `assert` statements.
     - Confirm `0` shadowed nested loop variables (`py/nested-loops-with-same-variable`: check every `For` inside `For` sharing a target `Name`!).
     - Confirm `0` `shell=True`, `pickle`, `eval`, `exec`, `yaml.load`, unsafe `mktemp`, bare `except:`, or unused/duplicate imports that CodeQL flags.

5. **Gate 5 — Raw Telemetry, NVML & Number Consistency Check:**
   - Independently recompute from raw JSON/CSV/telemetry in `/tmp/audit_g8_sync/results/` (using a short zero-shared-code check script in `/tmp`):
     - Peak sampled VRAM (`<= 5.8 GiB`), zero live CUDA bytes / `<50 MiB` exit on every stage, uncontrolled-laptop board-only NVML disclaimer present in `README.md` & `RESULTS.md`.
     - Verify headline numbers in `README.md` & `RESULTS.md` match raw result JSONs:
       * Gate 1 (`SSCLV`): `384/384` tokens, `72/72` final cache matches, `0.8950x` speed, `0.9011x` efficiency.
       * Gate 2A (Equilibrium batch 1): `1.256-1.259x` speed, `1.255-1.261x` efficiency, `0/6,144` flips, `15/15` warmed rounds PASS; batch 64 FAIL; batch 2,048 `1.317-1.319x` PASS; WikiText-2 FAIL.
       * Nemotron v5 causal KL `0.06512` / Top-1 `88.09%`, native decisions KL `0.02390` / `122/128` vs `123/128`.
       * Dory v5 fusion KL `0.02940` / Top-1 `90.53%` / `99.67%` speed, plus the PPL increase vs `v4`.

6. **Gate 6 — Mandatory `apros` Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/audit_g8_sync/README.md --dupes --strict` and on `/tmp/audit_g8_sync/RESULTS.md` -> confirm `0` errors and `0` warnings on both.
   - Delete `/tmp/audit_g8_sync` completely (`rm -rf /tmp/audit_g8_sync`).

7. **Gate 7 — SOP-27 Recursive Why-Peel (T1–T4 False-Bedrock Sieve) + Next-Experiment Diagnosis:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/SOP27_WHY_PEEL_GPU_STRIKE8.md` (`<= 90` lines, blinded):
   - Strip labels (`Stage A -> B`) to bare mathematical & hardware operators for ALL FIVE findings:
     1. **Batch-1 Equilibrium Static Two-Graph Dispatcher (`1.256-1.259x` PASS vs Batch-64 `~1.20x` FAIL):** Why single-stream static two-graph beat single-pass launch overhead at B=1 and saturated compute at B=2048, while B=64 fell in the occupancy/synchronization trough.
     2. **Dory `SSCLV` (`384/384` exact recovery, `72/72` cache match, `0.8950x` speed FAIL):** Isolate the exact arithmetic/memory/launch wall (shared packed weight reads vs serial single-token uncompressed adapters + state updates) and quantify what chunk-parallel verification (`WY` recurrent scan + batched adapters) would need to clear `>1.15x`.
     3. **WikiText-2 Adaptive vs Shallow PPL Mismatch (FAIL):** Isolate WHY adaptive equilibrium dominated `1,024/1,024` vs `~50/1,024` on structured algorithmic depth yet trailed fixed-`K=2` shallow on WikiText-2 (capacity/entropy/halting-threshold/training-objective mismatch!).
     4. **Dory `SphereMap v5` KL/Top-1 Win (`0.02940`, `90.53%`, `99.67%` speed) vs PPL Increase Paradox:** Isolate WHY per-token KL & Top-1 improved across ALL 8 windows while raw & calibrated PPL rose vs `v4` (tail-probability / outlier / low-prob log-loss mechanics!).
     5. **Nemotron Native Decision KL Win (`0.02390`) vs `122/128` Discrete Tie-Break:** Isolate whether that 1-item flip is a margin-zero boundary artifact or systematic bias.
   - Apply T1–T4 false-bedrock sieve to each layer and end with the TOP 3 highest-leverage concrete, falsifiable next-wave experiments.

OUTPUTS:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/SOP27_WHY_PEEL_GPU_STRIKE8.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/AUDIT_FLASH_GPU_STRIKE8_VERDICT.md` (`<= 45` lines, blinded: `VERDICT: PASS` or `VERDICT: FAIL`, exact `R1`/`R2` defects if any, compact 7-gate table, and `Shipping recommendation`).
