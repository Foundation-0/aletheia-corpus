# Blinded Verification Audit & SOP-27 Why-Peel: Packed SM 86 LUT-4 v2, Real-LLM End-to-End Decode, Dory-2.0-4B Blueprint & Real-LLM ClockGate/TRIAD-GAUGE

You are an **independent blinded verifier**. Audit the package in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm`

Do NOT modify any existing source files in that directory. Write TWO new files only:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/AUDIT_FLASH_GPU_STRIKE3_VERDICT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/SOP27_WHY_PEEL_GPU_STRIKE3.md`

## Mandatory 7-Gate Blinded Audit Checklist
Do NOT invoke GPU execution (CPU-only audit; `CUDA_VISIBLE_DEVICES=""`). Inspect ALL scripts, C++/CUDA sources (`src/`), deliverable markdown/reports (`deliverable/`), `GPU_STRIKE3_RECEIPT.md`, `methods.md`, and `results/*.json` / `results/*.csv`.

1. **Gate 1 — Privacy, Host Paths, Internal IDs, Env Vars & Weight Hygiene:**
   - Verify `WEIGHTS=0` (zero `.safetensors`, `.bin`, `.pt`, `.pth`, `.gguf`, `.ckpt` weight blobs in the directory).
   - Scan ALL deliverable files and scripts for any absolute home paths (`/home/<user>`), internal project/run IDs (`GPU_STRIKE`, `Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`, `LOCAL4*`, `CLOUD*`), internal env vars (`ALETHEIA_*`), hardcoded cache paths, or model/vendor names. List EVERY exact `file:line` hit that must be scrubbed when preparing the public org PR.
2. **Gate 2 — Raw Data vs. Claim Reconciliation (Zero Fabrication):**
   - Independently parse the raw JSON/CSV artifacts under `results/` with a small read-only Python script (`python3 -I -B`) and cross-check EVERY single table number in `GPU_STRIKE3_RECEIPT.md` and `deliverable/` (projection bandwidth/speedup/B* across all 5 shapes, `Qwen2.5-1.5B-Instruct` PPL/KL/Top-1/Top-5/tok/s/mJ/tok/tok/J eager vs graph for FP16/LUT-4 v2 Design B & A/NF4/RTN-INT4, all 65 Dory-2.0-4B matrices, `ClockGate` 512/512 flip counts & savings, `TRIAD-GAUGE` N=16..1536 Top-1/Top-5, NVML board power/Wh/peak MiB/exit MiB). Report exact `matched / total` count and any discrepancy > 1e-4.
3. **Gate 3 — Manifest & SHA-256 Integrity:**
   - Verify `SHA256SUMS` / manifest checksums across all listed files. Report exact `ok / total`.
4. **Gate 4 — Zero Bare `assert` & Python R4 Hygiene:**
   - Run an AST scan over all `.py` files for bare `assert` statements (`ast.Assert`), unclosed file handles (`ResourceWarning`), and run CPU-only verifier tests under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (skipping any CUDA runtime execution).
5. **Gate 5 — Honest Falsification & Scope Accounting (Law 4):**
   - Verify that every negative or partial result is reported prominently without spin:
     - Universal `220 GB/s B1` (`2/5`) and `1.15x B4` (`2/5`) targets failed;
     - Eager decode lost `4/4` to FP16 while CUDA-Graph decode won `B=1` (`1.36x` B / `1.55x` A) and lost `B=4` (`0.96x`);
     - `NF4` beat `LUT-4` on raw PPL (`8.643` vs `8.721`) while `LUT-4` beat `NF4` on KL (`0.06645` vs `0.07353`), Top-1 (`89.21%` vs `87.65%`), and Top-5 (`86.58%` vs `85.33%`);
     - Dory-2.0-4B fidelity used embedding-derived activation proxies (no full recurrent forward pass claim);
     - `ClockGate` saved `0%` compute on real `Qwen2.5-1.5B`;
     - `TRIAD-GAUGE` low participation ratio (`PR=2.776`) failed to predict `N*` (`N*=1024`, governed by 99% rank `894`);
     - NVML board-power disclaimer (excludes CPU/RAM).
6. **Gate 6 — Proactive CodeQL Security & Compiler Audit (CRITICAL!):**
   - Inspect EVERY `.cu`, `.cuh`, `.cpp`, `.hpp`, `.h` file in `src/` and `deliverable/` for:
     - BOTH **signed** AND **unsigned** 32-bit `int * int` / `uint32_t * uint32_t` / `rows * cols` / `n * k` / `stride * idx` arithmetic implicitly widened to `size_t` / `int64_t` / pointer offset (`cpp/integer-overflow-tainted` and `cpp/multiplication-result-converted-to-larger-type` — CodeQL flags BOTH signed AND unsigned 32-bit products widened to 64-bit!).
     - Missing bounds checks, unchecked `cudaMalloc`/`cudaMemcpy`, format strings, or `popen`/shell injection.
   - List EVERY exact `file:line` needing `static_cast<std::size_t>(...)` or `int64_t` fixes before PR creation.
7. **Gate 7 — External Prose Gate (`apros`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every deliverable markdown document and report exact pass/fail counts.

## Mandatory SOP-27 Why-Peel & Expectation-Mismatch Inversion (`SOP27_WHY_PEEL_GPU_STRIKE3.md`)
Write a rigorous, stripped-to-operators (Law 5) SOP-27 Why-Peel peeling FIVE core empirical inversions/discoveries to bedrock (with T1-T4 false-bedrock checks and falsifiable next-wave predictions):
1. **Why did Design A (`byte-pair LUT`) lose narrowly to Design B on the synthetic 4096/11008/14336 grid yet decisively BEAT Design B (`132.93` vs `116.45 tok/s`, `2.294` vs `1.739 tok/J`) on ALL FOUR real `Qwen2.5-1.5B` CUDA-Graph decode regimes?** (Inspect `src/` to compare exact instruction/shared-mem/register/occupancy mechanics at real Qwen shapes like `1536x1536`, `1536x256`, `1536x8960`!)
2. **Why did `LUT-4` beat `NF4` on KL (`-9.6%`), Top-1 (`+1.56 pp`), and Top-5 (`+1.26 pp`) while trailing `NF4` slightly on raw PPL (`8.721` vs `8.643`) on `Qwen2.5-1.5B`, AND win `64/65` matrices on `Dory-2.0-4B`?** (Tail-log-probability sensitivity vs top-of-distribution mass and non-Gaussian / asymmetric weight distributions across SSM/attention/MLP families!)
3. **Why did eager decode lose `4/4` (`0.80–0.92x`) while CUDA-Graph replay jumped to `1.55x tok/s` and `2.05x tok/J` at `B=1`?** (CPU launch-latency bound vs DRAM-bandwidth bound, and why `B=4` crosses `B*`!)
4. **Why did real-LLM `ClockGate` certify `0%` compute saved on `Qwen2.5-1.5B` despite saving `60.5%` on synthetic `TRIAD-GAUGE`?** (Exact operator obstruction: worst-case spectral Lipschitz amplification vs residual skip geometry vs contraction of recurrent/SSM blocks — what concrete mathematical change is needed for certified real-LLM early exit?)
5. **Why did `TRIAD-GAUGE` have tiny participation ratio `PR=2.776` yet require `N*=1024` probes (`~r_99 = 894`), while `shared W_0` needed `N=0` probes (`640/640`)?** (Heavy-tailed singular spectrum of LLM residual streams vs worst-case Procrustes alignment sensitivity to tail subspace rotations!)

End `AUDIT_FLASH_GPU_STRIKE3_VERDICT.md` with a clear `VERDICT: PASS / CONDITIONAL_PASS / FAIL` and an exact PR-remediation checklist for shipping to `Moissanite-Labs/kernels`.
