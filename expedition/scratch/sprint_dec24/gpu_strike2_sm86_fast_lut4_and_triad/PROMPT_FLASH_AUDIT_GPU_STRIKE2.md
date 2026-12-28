You are an independent blinded technical auditor and SOP-27 Why-Peel analyst.
Do NOT mention any model, vendor, CLI, or agent names anywhere in your outputs.

Target directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad

You have TWO required deliverables in that directory:

### Deliverable 1: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/SOP27_WHY_PEEL_GPU_STRIKE2.md`
Apply SOP-25 + SOP-27 recursive "Why?" peeling and the mandatory 4-test false-bedrock sieve (T1 prototype/capacity/bug split, T2 basis/metric/representation swap, T3 dual/quotient/inversion flip, T4 explicit true-bedrock certificate or `FALSE_BEDROCK_SUSPECT`) to ALL THREE surprises in `GPU_STRIKE2_RECEIPT.md` and `BENCHMARK.md`:
1. **Surprise A (`Scalar-4` `2.72-3.57x` vs `LUT-4` `1.56-2.18x` & `W80` `1.59-2.25x` bandwidth gap + `70/150` FP32 pointwise gate falsification):**
   - Strip to bare hardware/numerical operators: memory-bound vs ALU/LUT-lookup-bound regime on SM 86 (`325 GB/s` vs `191 GB/s`), and IEEE-754 non-associative reduction order (`0` bit diffs vs ordered CPU reference, `1.04e-6` L2 vs dense FP32).
   - Apply T1-T4: identify whether the `191 -> 325 GB/s` gap is a kernel representation artifact (T2: shared/global LUT indexing vs warp-register `__shfl_sync` + `half2` packed table) and whether the `70/150` failure was an ill-posed absolute pointwise threshold on unnormalized inner products vs relative L2.
2. **Surprise B (`LUT-4` / `Mixed-4` crushing `W80` and `NF4` on 12 full Qwen attention matrices):**
   - Contrast `W80` (`0.095013` output err) vs `LUT-4` (`0.061075`) & `Mixed-4` (`0.060714`) vs `NF4` (`0.071524`) & `v3` (`0.070623`). Why did `W80` win residual tiles previously yet trail `LUT-4` by `+55%` output error on full attention matrices? Strip to bare distribution/quantizer operators (uniform vs non-uniform spherical codebook vs Walsh-80 structured lattice).
3. **Surprise C (`TRIAD-GAUGE` sharp `fit16` `0.45%` -> `fit32` `100.0%` phase transition & `ClockGate` `0/71680` flips vs `HALT` `11472` & `residual` `65992`):**
   - Strip to bare linear-algebraic operators: orthogonal Procrustes identifiability on `O(d)` requires `rk(A) = d` (or `d-1` on `SO(d)`), hence `N < d` leaves an unidentifiable `O(d-N)` subgroup! Contrast with zero-probe shared canonical frame `W_0`. Explain why certified `ClockGate` achieves `0/71680` flips at `60.5%` step savings while empirical stopping flips massively (`16.0%` / `92.1%`).

### Deliverable 2: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/AUDIT_FLASH_GPU_STRIKE2_VERDICT.md`
Run a strict 7-Gate Blinded Audit (CPU-ONLY! Do NOT touch GPU — `CUDA_VISIBLE_DEVICES=""`!):
- **Gate 1 (Hygiene, Privacy & `apros`):** Scan ALL files in `deliverable/` (or the tracked manifest files in `SHA256SUMS`) for `/home/<user>` paths, secrets, `Co-Authored-By`, model/vendor/CLI names, or internal IDs (`LOCAL*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `Track S*`, `sprint_dec`, `GPU_STRIKE`). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md_file> --dupes --strict` on EVERY `.md` file in the deliverable (`0/0`!).
- **Gate 2 (SHA256SUMS Integrity & `WEIGHTS=0`):** Verify `sha256sum -c SHA256SUMS`, confirm ZERO weight files (`.safetensors`, `.bin`, `.pt`, `.gguf`), ZERO compiled ELF binaries / `.cubin` / `.so` / `.o` / `__pycache__` in the shippable deliverable tree!
- **Gate 3 (CPU-Safe Code & R4 Python Parity):** Run AST scan for bare `assert`s across ALL `.py` files (must be `0`!). Run any CPU-only unit tests / verification scripts / parity checks (capped `timeout 60`, `CUDA_VISIBLE_DEVICES=""`) under `-I -B`, `-I -O -B`, `-I -B -W error`.
- **Gate 4 (Results CSV / JSON Cross-Check):** Independently parse `results/*.csv` and `results/*.json` with a small clean script (no `python3 -c` multiline; write temp script in `/tmp` and remove!) to confirm EVERY headline number in `GPU_STRIKE2_RECEIPT.md` and `BENCHMARK.md` (`2.722-3.574x`, `1.585-2.250x`, `1.561-2.179x`, `0.060714`/`0.061075`/`0.070623`/`0.071524`/`0.095013`, `0/71680`, `11472/71680`, `65992/71680`, `60.496%`, NVML power/energy, `Exit MiB = 2`) matches raw data files identically!
- **Gate 5 (Honesty & Scope Accounting, Law 4):** Confirm all falsifications (`70/150` pointwise FP32 gate, universal `1.8x B1 / 1x B4` failure for `LUT-4`/`W80`, `fit8`/`fit16` falsified, `fit32` probe-budget falsified, NVML laptop board-power disclaimer, logical step savings != wall time) are reported candidly without burying or inflating!
- **Gate 6 (PROACTIVE CODEQL `cpp/int-overflow` & CUDA/C++ HYGIENE CHECK — CRITICAL!):** Inspect EVERY `.cu`, `.cuh`, `.cpp`, `.hpp`, `.h` file line-by-line for:
  - Signed `int` / `int32_t` multiplications widened to `size_t`, `uint64_t`, `int64_t`, or used in pointer arithmetic / `malloc` / `cudaMalloc` / `memcpy` / array indexing!
  - Unchecked dimension products (`M * K`, `rows * cols`, `batch * stride`, `row * stride`, etc.) in signed `int`.
  - List EVERY SINGLE file:line site that could trip GitHub CodeQL `cpp/int-overflow` so the PR shipper fixes ALL of them BEFORE pushing!
- **Gate 7 (PR Target Recommendation & Clean File List):** Recommend whether to ship as one clean `Moissanite-Labs/kernels` PR (or `weft-loom` PR, or split cleanly) and list the exact files + any Gate-1 / Gate-6 scrubs required for 1st-run CI + CodeQL GREEN!

Rules:
- STRICT CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`) — another GPU run may be active concurrently!
- NO `sleep` loops. Cap every subprocess cleanly (`timeout 90`).
- Start `AUDIT_FLASH_GPU_STRIKE2_VERDICT.md` with a clear `VERDICT: PASS` / `PASS_WITH_PR_COPY_FIXES` / `FAIL` line and concise Gate 1-7 table.
