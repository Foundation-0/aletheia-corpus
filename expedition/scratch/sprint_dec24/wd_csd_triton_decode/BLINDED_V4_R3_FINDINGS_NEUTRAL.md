VERDICT: FAIL
SHA256SUMS: `2cbf2c2e1af79f3750c1006e3592926938c12c91de25cc74793b9582f3d1c3c7`
All five manifest entries verified. Read-only CPU audit, zero GPU execution, zero file modifications.

**P0 — Correctness and memory-safety blockers**
- `wd_csd_v4_triton.py:466–482,1186–1193,262–276` — Index versions exclude `mode`. `dataclasses.replace(idx, mode=1)` on MODE=3 passes validation and reads packed V as full-width. N=32,D=64 reaches byte 1055 of a 1024-byte buffer.
- `wd_csd_v4_triton.py:430–439,621–629,898–915` — Certificate provenance is forgeable. Zeroing `cert.v_delta_cluster` before `build_index` preserves the seal and packed-tensor versions.
- `wd_csd_v4_triton.py:120,1232–1240,989–994` — Workspace disjointness omits certificate tensors and K spans. With Hq=Hkv, `ws.ub=cert.v_delta_cluster` passes validation and overwrites certified errors.
- Concrete witness for both preceding defects — MODE=3, N=32,D=64, Q=K=0, each V row containing `[0,0.5,1,…]`, margin=20. FP32 reconstruction error ≈0.0333333 versus forged bound ≈0.0000180 or aliased bound ≈0.0001401 (`wd_csd_v4_triton.py:703–711,1033–1049`).
- `wd_csd_v4_triton.py:860–875` — MODE=0 silently ignores supplied originals. BF16 V=1 from FP32 V_orig=1+2⁻⁹ incurs 0.001953125 error against approximately 0.0000180 certified under the preceding configuration.
- `wd_csd_v4_triton.py:524–560,919–939` — Scale-only fallback cannot establish original-data error without a verified quantizer relationship. Arbitrary accepted codes invalidate unconditional certification.
- `wd_csd_v4_triton.py:977–1025,1049` — Certification omits index-version and input-domain validation, trusts/clamps supplied pruning mass, and returns zero for empty rows even when poisoned Q produces NaN.

**P1 — Verification and benchmark gaps**
- `verify_v4_exact_bound.py:57–62` — Reproduced `_fl32_exact(Fraction(2,3))` raising `ValueError: negative shift count`. The claimed universal binary32 oracle is defective.
- `verify_v4_exact_bound.py:103–117,179–198` — Exact rational outputs receive an assumed accumulation allowance. No actual rounded online-softmax simulation establishes the exponential or underflow constants.
- `bench_wd_csd_v4_gpu.py:50–52,175–186,209–214` — Enforces 80 Hz, not mandatory 100 Hz. Missed deadlines without failed NVML calls escape the missed-sample counter.
- `bench_wd_csd_v4_gpu.py:426–434,458–462` — Mass violations tolerate +1e−12. A-priori violations contribute to the total but lack a dedicated reported counter.
- `wd_csd_v4_triton.py:8–10,1063–1064` — Graph capture/replay remains unverified. Certificate construction additionally creates CUDA tensors from Python scalars.

**Checks passed within CPU scope**
- `wd_csd_v4_triton.py:97–120,141–167,263–273,709–711` — Correct unsigned nibble ordering, cluster indexing and GQA mapping. Independent per-head compaction eliminates union-related dropping.
- `wd_csd_v4_triton.py:175–182,203–236,323–342` — Queue arithmetic passed counts 0–4096 across all tile caps and 140 mixed configurations. Empty-split guards and reduction algebra are sound for valid indices.
- `bench_wd_csd_v4_gpu.py:63–74,143–147,524–567,598–612,691–706` — Flash-only GQA, default six workloads, relative output confinement and strict post-exit NVML v2 guard are present. Zero bare asserts across all four Python files.

Fraction suite passed. CPU interpreter unavailable because `torch` is missing (`test_wd_csd_v4_cpu.py:570`). Live precision, graph safety, peak VRAM and zero violations remain unverified.
**Recommendation — Block GPU benchmarking until the P0 defects are closed.**
