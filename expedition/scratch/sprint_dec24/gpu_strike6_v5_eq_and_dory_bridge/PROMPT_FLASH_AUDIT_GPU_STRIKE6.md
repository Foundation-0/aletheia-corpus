# Independent Blinded 7-Gate Audit + SOP-27 Why-Peel of `GPU_STRIKE6` Deliverable

Audit the deliverable at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike6_v5_eq_and_dory_bridge/deliverable` strictly read-only (do NOT modify files inside `deliverable/`).

**Required outputs:**
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike6_v5_eq_and_dory_bridge/AUDIT_FLASH_GPU_STRIKE6_VERDICT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike6_v5_eq_and_dory_bridge/SOP27_WHY_PEEL_GPU_STRIKE6.md`

Run strictly CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). Do NOT touch the GPU (`GPU_STRIKE7` may be using it!).

## 7 Gates to Verify
1. **Manifest & Weight-Free Hygiene:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` -> 100% OK, covering every file except `SHA256SUMS` itself.
   - Verify `WEIGHTS = 0` (no `.safetensors`, `.bin`, `.pt`, `.pth`, `.ckpt`, `.gguf`, `.o`, `.so`, ELF binaries, `.tar.gz`, `__pycache__/`, `*.pyc`).
   - Verify zero internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`), zero `/home/` host paths, zero `ALETHEIA_*` env vars, zero model/agent/vendor names inside `deliverable/` (including decompressed `.csv.gz` if any!).
2. **CUDA C++ Strict Compilation (CPU-only `nvcc -c`):**
   - Find any `.cu` files in `deliverable/` and compile each to `/tmp/audit_g6_*.o` with `nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror,-Wconversion -c` -> verify exit 0, ZERO warnings (check for uncast `size_t -> unsigned int` grid dims!). Delete `/tmp/audit_g6_*.o` afterward.
3. **Python AST & 3-Mode CPU Replay Parity:**
   - AST-scan every `.py` file under `deliverable/` -> 0 bare `assert`s.
   - Check `bash -n` on all `.sh` files.
   - Run the CPU replay script(s) under all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, using `$HOME/.venvs/aletheia-gpu/bin/python3` if NumPy is required, with `CUDA_VISIBLE_DEVICES=""`), verifying exit 0 and byte-identical deterministic replay!
4. **Independent Number & Telemetry Reconciliation (Zero-Shared-Code Spot Check):**
   - Cross-check EVERY headline number in `GPU_STRIKE6_RECEIPT.md` and `deliverable/RESULTS.md` directly against raw JSON/CSV telemetry inside `deliverable/`:
     - Qwen `v5` (`8.478 PPL`, `0.03393 KL`, `91.33% Top-1`, `89.17% Top-5`, `132.60 tok/s`, `1.925 tok/J`, `7/8` windows vs NF4), `v5_row` (`134.25 tok/s`, `1.989 tok/J`, `0.05958 KL`), Gemma `v5` (`153.740` raw, `55.775` calibrated, `0.20184 KL`, `83.03% Top-1`, `26/32` windows vs NF4).
     - Exact logit-loss identity `ΔL_text = KL + E[(p_teacher - y_onehot) · Δl]` (`+0.00708 - 0.01612 = -0.00904` Qwen; `+0.01144 - 0.02850 = -0.01706` Gemma).
     - 3-seed Equilibrium Arm B strict (`1.477×` speed, `1.469×` tok/J, `3072/3072`), Arm B budget (`1.863×` speed, `1.861×` tok/J, `3072/3072`), Arm C budget (`1.883×`, `1.878×`, `3068/3072`), Arm A blowup (`82.53 -> 147.96`), all 3 per-seed rows (`11/22/33`).
     - Dory isolated perturbation table (`repair=0/64`, `kv=1/64`, `dynamic=10/64`, `both=10/64`) and live/replay policy numbers (`margin`: `379/384` replay vs `170/384` live).
     - NVML telemetry across all 13 stages: `Hz ~ 100`, `Peak MiB <= 4200`, `Live B = 0`, `Exit MiB = 2`, uncontrolled laptop disclaimer present.
   - Report ANY discrepancy (`0` expected) or remediation item `R1..Rn` needed before shipping as PR #108 (`Moissanite-Labs/kernels`).
5. **CodeQL / Static Security Check:** Inspect Python/shell/C++ for common CodeQL alerts (unvalidated subprocess, unsafe temp files, shadowed loops, implicit narrowing casts).
6. **`apros` Gate:** Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every `.md` file inside `deliverable/` -> MUST be `0/0` PASS.
7. **SOP-27 Recursive Why-Peel + T1–T4 False-Bedrock Sieve (`SOP27_WHY_PEEL_GPU_STRIKE6.md`):**
   - Peel all 3 pillars down to certified bedrock:
     - **T1 (`SphereMap v5` vs `NF4`):** Why did `NF4` previously beat `v4`/`BF16` on raw PPL while losing on KL/Top-1, and why does AWQ equalization (`α = 0.50 / 0.25`) fused into the Hadamard sign vector crush BOTH KL and raw PPL at zero runtime cost? (Exact `ΔL = KL + E[(p-y)·Δl]` decomposition + activation-outlier variance equalization before spherical quantization!)
     - **T2 (Equilibrium Arm B `1.863×` speedup):** Expose the false-bedrock trap honestly disclosed in the receipt — strong damping (`1.2%` step cap) makes passes 3–4 nearly redundant on static language modeling, so beating `K=4` fixed depth does NOT yet prove Pareto superiority over a matched fixed `K=2` shallow model (requires matched `K=2` control + variable-difficulty multi-step task!).
     - **T3 (Dory live early-exit failure):** Peel why teacher-forced replay got `379/384` (`98.7%`) while live autoregressive decode collapsed to `170/384`: isolated perturbation proves attention KV (`1/64` flip) is minor while freezing pass-4 Conv1D + DeltaNet recurrent state (`10/64` flips, `KL = 0.1052`) is the dominant obstruction — separating **readout continuity** (solved by Rank-256 bridge) from **recurrent state-advance continuity** (requires MLP-skip / state-preserving pass 4 or learned state transition!).
     - **T4 (Certified bedrock boundary):** Exact boundary of what is proven vs what remains open for Strike #7.

Write concise `AUDIT_FLASH_GPU_STRIKE6_VERDICT.md` (`<= 65` lines) with the 7-gate table, any blockers/remediations `R1..Rn`, and final `VERDICT: PASS` or `VERDICT: PASS_WITH_REMEDIATIONS` or `VERDICT: FAIL`.
