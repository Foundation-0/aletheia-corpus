You are an independent blinded auditor running a strict 7-gate verification + SOP-27 recursive Why-Peel on a real-silicon RTX 3080 ML/CUDA deliverable before it is submitted to `Moissanite-Labs/kernels`.

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- Treat `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/deliverable/` as STRICTLY READ-ONLY! Do NOT edit any file inside `deliverable/`.
- Keep your verdict completely blinded: zero model/vendor/CLI/agent names (other than the public benchmark-target models Dory-2.0-4B and Nemotron-3.5-Decision-8B) in the verdict or Why-Peel.

TARGET:
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/deliverable/`
- Executive receipt (for cross-checking every headline number against raw telemetry): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/GPU_STRIKE7_RECEIPT.md`

RUN ALL 7 GATES INDEPENDENTLY:
1. **Gate 1 — Manifest & Weight-Free Hygiene:**
   - Inside `deliverable/`, run `sha256sum -c --status SHA256SUMS` (verify `87/87` or exact count OK).
   - Confirm ZERO weights (`.safetensors`, `.bin`, `.pt`, `.gguf`), ZERO ELF binaries, ZERO `__pycache__`/`.pyc`, ZERO `/home/` host paths, ZERO internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`, `ALETHEIA_*`), ZERO agent/vendor/org names (incl. inside `.csv.gz` / `.json` / `.mib` files!).
2. **Gate 2 — Strict CUDA C++ Compilation (if `.cu` files present):**
   - For every `.cu` file under `deliverable/`, compile to `/tmp/audit_g7_<name>.o` with `nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror,-Wconversion -c` -> must exit 0 with 0 warnings/stderr lines, then delete `/tmp/audit_g7_*.o`.
3. **Gate 3 — AST Hygiene, `bash -n` & 3-Mode CPU Replay:**
   - AST-scan all `.py` files: confirm `0` bare `assert`s.
   - Run `bash -n` on all `.sh` files.
   - Run CPU-only replay (`reproduce_cpu.sh` or python verifier) in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) and confirm exit 0, byte-identical output, and `0` `__pycache__` created.
4. **Gate 4 — Independent Zero-Shared-Code Number Reconciliation:**
   - Recompute EVERY headline number directly from raw JSON/CSV telemetry inside `deliverable/` (0 shared code):
     - Dory v5 65/65 vs release-layout follow-up (KL `0.08163 -> 0.07806`, release-layout `0.06278`, `88.13%` Top-1, `19.500 tok/s`, NF4 `24.883 tok/s`).
     - Nemotron-3.5-8B v5 (`α=0.75`, KL `0.03243` vs v3 `0.04042` & NF4 `0.03846`, Top-1 `926/1024`, `22.039 tok/s`).
     - Dory early-exit table (`fixed-4 384/384 @ 19.417 tok/s`, `skip-all-p4 170/384`, `p3-state-transfer 170/384`, `mlp-skip-state-keep 67/384 @ 17.541 tok/s`, ring freezing `6/64`, short readout `16/64`, transfer KL `0.03244` vs frozen `0.10522`).
     - 3-seed Equilibrium Looped LM: hard cases `1024/1024` across all 3 seeds vs shallow `52, 53, 47`; fused batch 2,048 `1.313–1.319x` speed, `1.313–1.322x` tok/J, `0/6144` flips, mean depth `3.00`; batch-1 `1.210–1.215x`; standard Arm A `K=8` PPL drift `0.029%–0.054%`.
     - NVML board telemetry across all 14 completed stages (peak `<= 5,391.19 MiB`, `Live B = 0`, `Exit MiB = 2`, uncontrolled-laptop disclaimer present, honest disclosure of interrupted conditional-graph attempt).
5. **Gate 5 — Static Security / CodeQL Hygiene:**
   - Verify no `shell=True`, `pickle`, `eval`, `exec`, `yaml.load`, shadowed nested loop vars, bare `except`, or implicit narrowing in C++/CUDA.
6. **Gate 6 — Mandatory `apros` Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on EVERY `.md` file inside `deliverable/` -> must report `0 failure(s), 0 warning(s)`.
7. **Gate 7 — SOP-27 Recursive Why-Peel (T1–T4 False-Bedrock Sieve):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/SOP27_WHY_PEEL_GPU_STRIKE7.md` (`<= 80` lines):
     - Peel all 3 findings to certified bedrock (T1–T4 sieve):
       1. Why `SphereMap v5` release-layout (`0.06278` KL on Dory, `0.03243` KL on Nemotron-8B) beat both v3/v4 and NF4 on KL while 65/65 full protection and 512-token calibration failed (activation-RMS tail variance + mixer-pin sensitivity).
       2. Why Dory live early-exit broke on BOTH `mlp-skip-state-keep` (`67/384`) AND `p3-state-transfer` (`170/384`): isolating the **two coupled obstructions** — (a) **re-entry coupling** (Pass-4 MLP feeds the Conv1D ring & DeltaNet recurrence on the *same* step, so keeping only mixer state without Pass-4 MLP output still corrupts the ring!) and (b) **exit-step readout mismatch (`16/64` even with repaired Pass-4 state!)**.
       3. Why Equilibrium Looped LMs beat shallow `K=2` controls by **`1,024/1,024` vs `~50/1,024`** AND beat fixed `K=4` by **`1.319×` real `tok/s` & `1.322×` `tok/J`** at batch 2,048 (`0/6,144` flips) while batch-1 hit `1.215×` (Python/kernel launch floor vs fused dispatch amortization — and why standard Arm A stayed stable at `K=8` on synthetic tasks vs blowing up on WikiText-2!).
     - Propose 2 concrete next-wave `GPU_STRIKE8` experiments grounded strictly in these exact obstructions.

OUTPUTS (write both cleanly):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/SOP27_WHY_PEEL_GPU_STRIKE7.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/AUDIT_FLASH_GPU_STRIKE7_VERDICT.md` (`<= 45` lines, containing 7-gate table, exact independent counts, any blockers `R1..Rn` or `None`, and final line `VERDICT: PASS` / `VERDICT: CONDITIONAL_PASS` / `VERDICT: FAIL`).
