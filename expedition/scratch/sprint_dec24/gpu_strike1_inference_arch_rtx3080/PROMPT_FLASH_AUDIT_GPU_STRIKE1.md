You are conducting an independent, blinded adversarial audit of a real-GPU inference-architecture and quantization kernel benchmark deliverable (CPU-only audit — do NOT run GPU kernels!).

### Target Deliverable (READ-ONLY — do NOT modify the source tree!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike1_inference_arch_rtx3080`

### Rules
- Copy the deliverable (excluding `*.log` and `PROMPT_*`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/gpu_strike1_audit/` (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`).
- Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/gpu_strike1_audit/` (`chmod -R u+w` first) before finishing.
- Blinded review: zero model/vendor/CLI/worker names anywhere in your verdict.
- Write your concise verdict (`<=45` lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike1_inference_arch_rtx3080/AUDIT_FLASH_GPU_STRIKE1_VERDICT.md`

### Mandatory 7-Gate Adversarial Checklist
1. **Manifest & File Integrity:** Verify `sha256sum -c SHA256SUMS` (`38/38 OK`? check exact file count and inspect whether `deliverable/` or root holds `SHA256SUMS`). Run a **case-insensitive** leak scan across all hashed files for: `sprint_dec|local4[0-9]|local5[0-9]|lpi-|exp-q|sop-|cs-|track s|/home/|\.html|co-authored-by|gpu_strike`. Report exact file:line of any match!
2. **JSON Telemetry & Arithmetic Consistency:** Independently recompute all summary tables in the receipt and README directly from the raw JSON/CSV telemetry files using `python3 -I -B` (and check Python scripts parse/compile under `-I -B`, `-I -O -B`, `-I -B -W error` with zero bare `assert`s in tests). Verify: `1,152/1,152` Meridian bridge vs `1/1,152` neural; `300,473/497,664` ClockGate saved & `0` flips; `39`/`40` real weight tiles (`0.079198` Mixed-4 vs `0.090441` v3; `W80` `36/39`); all 9 CUDA latency/bandwidth/NVML power/energy cells (`0.9075x`, `0.9688x`, etc.); NVML board-power disclaimer present.
3. **Code & CUDA Kernel Integrity Check:** Inspect the CUDA/Python source code for bugs, silent fallbacks, bare `assert`s, or static-analysis `cpp/int-overflow` hazards (if any `.cu`/`.cpp`/`.hpp` files exist). Confirm why packed LUT-4 lost to FP16 (e.g. batch loop / bandwidth) is accurately diagnosed and not glossed over.
4. **Honesty & Scope Disclosure (Law 4):** Verify every negative/null result is stated plainly (graph reachability near chance, Fold80 lost 40/40, no confirmed kurtosis crossover, packed kernel lost all 9 cells vs FP16, Age-clock inconsistent across seeds, laptop board power excludes host CPU/RAM energy).
5. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on EVERY public `.md` file in the hashed deliverable. Require `0` failures, `0` warnings.
6. **Zero Weight / Cache Hygiene:** Confirm `WEIGHTS=0` (no `.safetensors`/`.bin`/`.pt`/`.gguf` checkpoint files committed) and zero `__pycache__` / `.o` / ELF binaries inside the hashed tree.
7. **Ship-Readiness & Target Repo:** Recommend exact canonical target repo (`Moissanite-Labs/weft-loom` vs `Moissanite-Labs/kernels`) and list any hygiene fixes needed in PR copy.

End with `## OVERALL VERDICT: PASS (7/7)` or `## OVERALL VERDICT: FAIL (<N>/7)`.
