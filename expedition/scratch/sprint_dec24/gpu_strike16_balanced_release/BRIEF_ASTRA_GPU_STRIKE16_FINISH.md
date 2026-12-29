# Astra GPU_STRIKE16 Finalization: Fix `fit drift` in `stage.py`, Complete Disk-Reload `K-3` & Stage HF Release

You are finishing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/`, where `M+NormFold` (`16K-75/25` + zero-FLOP `norm.weight` fold) ALREADY passed `K-1`, `K-2`, and `K-4` (`WikiText-2 -31.100% KL / PPL 20.9537`, `GSM8K -28.341% KL`, `ARC -19.826% KL`, `24/24` window wins vs `0/24` Null, `+0.0034%` speed parity, `0 B` extra weights).

## Exact Failure Encountered at the End of the Previous Run
The background release process (`experiment.py results release`) completed all 39 layers and failed at `deliverable/stage.py:39`:
```
  File ".../deliverable/stage.py", line 39, in refit
    check(details == read(out / ("fit_" + arm + ".json")), "fit drift")
ValueError: fit drift
```

## Task (Exact & Honest Diagnosis -> Clean Staging -> Verified Disk Reload)
1. **Diagnose `fit drift` (`stage.py:39`):**
   - Inspect `deliverable/stage.py`, `deliverable/sweep.py`, and `results/fit_M.json` to see what `details` contains (e.g., whether `details` includes a runtime/memory field like `elapsed`/`peak_mib`, or floating-point reduction non-determinism across runs, or a real code mismatch).
   - **Rule:** Never silence a real mathematical bug! If the drift is purely a volatile timing/memory telemetry field or harmless ~1e-7 cuBLAS reduction noise (or if determinism can be tightened), fix `stage.py` cleanly so it verifies the mathematical fit invariants (e.g., exact config/arm/layer counts and bounded numerical agreement / exact scale fidelity) AND verifies the exact released checkpoint directly on ALL 3 splits (`WikiText-2`, `GSM8K`, `ARC-Challenge`)!
2. **Complete `K-3` On-Disk Staging & Cold Reload Verification:**
   - Wrap GPU execution via `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1200 -- <cmd>` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.
   - Stage `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` cleanly (`WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!).
   - Verify on the **staged disk checkpoint**:
     - `model.safetensors` has exact `0` extra weight bytes and identical tensor keys/dtypes/shapes vs original `Dory-2.0-4B-SphereMap-v4-LUT4`.
     - Fresh cold load from `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` achieves **`max_logit_diff == 0.0`** (or exact measured value if tiny FP16/BF16 noise — report honestly!) vs the measured `M+NormFold` evaluation on ALL 3 splits (`WikiText-2`, `GSM8K`, `ARC-Challenge`), AND independently re-confirm all `K-1` thresholds (`WikiText-2 KL <= -30% & PPL <= 21.0163`, `GSM8K KL <= -25%`, `ARC KL <= -17%`, `24/24` window wins) directly from the **cold-loaded disk checkpoint**!
     - Run `test_cpu.py` and `verify_gpu.py` inside the staged release directory and record exact exit codes & outputs.
     - Run `nvidia-smi` / NVML telemetry cleanly and verify VRAM returns to `< 50 MiB` on exit.
3. **SOP-13 & `apros` Gate on Staged HF Release:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing/editing `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/README.md`.
   - Include real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + mandatory thermal/ambient/fan/power disclaimer), honest reporting of both the KL/PPL/Top-1/24-of-24 wins AND the greedy continuation counts vs baseline A, upstream licenses (`LICENSE`, `LICENSE-APACHE-2.0.txt`, `NOTICE_UPSTREAM_LICENSE.txt`), ZERO internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `STRIKE`), ZERO host paths (`/home/`, `shahid`), ZERO em dashes (`—`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/README.md` -> require `0/0`.
   - Generate `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/SHA256SUMS` covering every file except `SHA256SUMS`, and verify `(cd [REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv && sha256sum -c SHA256SUMS)` passes 100%.
4. **R4 Verification on `deliverable/`:**
   - Re-run `deliverable/` unit tests across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), update `deliverable/SHA256SUMS`, and verify `deliverable/README.md` passes `verify_apros_gate.py --dupes --strict` `0/0`.
   - Confirm `0` `.safetensors`/`.pt`/`.bin` files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
5. **Update Report:**
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/ASTRA_GPU_STRIKE16_REPORT.md` cleanly with:
     - Final verdict (`PROMOTE` if all 4 gates `K-1..K-4` pass on the cold-loaded disk checkpoint, else honest `NO_RELEASE`),
     - Exact root cause of the `fit drift` error and how it was fixed,
     - Exact cold-loaded disk checkpoint metrics across all 3 splits, `max_logit_diff`, `0` extra bytes, `SHA256SUMS` count, `apros 0/0`, `test_cpu.py`/`verify_gpu.py` RCs, and staged HF path.
