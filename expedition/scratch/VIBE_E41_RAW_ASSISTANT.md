### Assistant Message #2

I'll conduct this audit systematically. Starting with the compact summary files and PR body in parallel.

---

### Assistant Message #12

Now reading the compact receipt files in parallel.

---

### Assistant Message #22

Now reading the pairwise matrix, NVML summary, ptxas summary, and the verifier files.

---

### Assistant Message #27

Now reading the verifier, mutation suite, and oracle source files.

---

### Assistant Message #32

Now the CUDA/script files — probe, run_all.sh, power logger, and SASS parser.

---

### Assistant Message #38

Now the two large CUDA sources — cliff hunter first, in two batches.

---

### Assistant Message #42

Cliff-hunter generator matches the C11 oracle line-for-line. Now the large bench source, in batches.

---

### Assistant Message #48

Now targeted reads of the large receipt files — SASS summary, witnesses, and remaining NVML summary.

---

### Assistant Message #60

All 33 staged files have been read (large receipts via targeted ranges covering every audited kernel/witness). Cross-checks are complete.

## 1. Verdict

**PASS_WITH_NITS**

## 2. Severity Counts

- BLOCKER (B): 0
- MAJOR (M): 0
- MINOR (m): 0
- NIT (N): 2

## 3. Findings Table & Evidence

| # | Severity | Location | Evidence | Recommendation |
|---|---|---|---|---|
| N1 | NIT | `studies/sm120-nvfp4-fwht-sass/README.md:16` | "verified bit-for-bit … with **0 / 16 FP4 mismatches** and 0 FP8 mismatches" — the `/16` denominator is ambiguous: `k_verify_hw_fp4_fp8_codecs` actually tests 4,128 FP4 values (2,064 pairs: 32 grid points + 4,096 random) and 4,096 FP8 values (`cuda/nvfp4_fwht_bench.cu` codec self-check), while the standalone probe (`probe_sm120_fp4_mma.cu`) tests exactly 16 values. Receipts (`bench_results.json`, `accuracy_results.json`) record only `mismatches=0`. | Rephrase to "0 mismatches across all tested FP4/FP8 vectors" to remove the ambiguous `/16`. |
| N2 | NIT | `studies/sm120-nvfp4-fwht-sass/verify/verify_sm120_study.py:232-247` | Verifier checks SASS `SHFL_ops` (3/9/12/9/13) and FP-opcode counts exactly, but quantiser `total_instructions` (128/151/165/156/171 in README) and exact energy-tax values (+0.26/+7.15/+6.03/+4.83%) are checked only as loose bounds (`tax < 1.0`, `fused < pre`, `fw64 < 6.0`). Tampering with e.g. SASS inst counts within bounds would pass. | Optional: pin exact `total_instructions` and `energy_tax_pct` values per kernel. |

No prose-vs-receipt numeric discrepancies were found: every headline figure in `PR_32_BODY.md` and `README.md` matches the receipts exactly (regs 17/17/18/17/18, SMEM 0 B, LDL/STL 0, SASS 128/151/165/156/171, SHFL 3/9/12/9/13, warps 83.50–85.00%, DRAM SOL 92.69–93.39%, L2 31.48–32.32%, power 164.9672–165.0328 W with n=24–25, energy tax 0.2596/7.152/6.0288/4.8327%, all 7 accuracy distributions incl. the `attention_sink_spike` obstruction, all Study B counts (0/12,000, 4,435/659, 1,067→2,760, 766/923/1,805, 637/861/1,725, 194/156, 2,937, 188→687), NVML 553 samples/137.0728 W/7,576.771939 J/2.10465887 Wh, and both verbatim SASS witness tuples).

## 4. Verification Matrix

- **Study A ncu/SASS/energy**: CONFIRMED — `ncu_raw.csv` rows 1–5 match README table cell-for-cell; `sass_summary.json` quant-kernel entries match SASS insts/SHFL; `energy_per_kernel.json` + `nvml_summary.json` phases match power/energy/tax; GEMM times/TFLOPs/power match `bench_results.json`.
- **Study A accuracy & obstruction**: CONFIRMED — all 7 distributions in `accuracy_results.json` match README table; BF16 outside-`T_RMS` flips = 0 in all 7; 1-sparse obstruction (3.967→1.262, 0.0922 vs 0.1134, 734 vs 861, H64 p99 2.827) holds.
- **Study B 12,000-case differential & SASS witnesses**: CONFIRMED — `diff_*.json` + `diff_pairwise_matrix.json` match every table row; verbatim `DMUL/DADD` vs `DMUL/DFMA`, `MUFU.RCP`, `FFMA.FTZ` quotes present in `sass_witnesses.txt`/`sass_summary.json`; FP32/FP64 witness integers and hex bit patterns match.
- **CUDA/C11 source parity**: CONFIRMED — `cpu_exact_oracle.c` generators are formula-identical to `sass_fma_cliff_hunter.cu` (same q-seeds, deltas, swap semantics, antisymmetry check via separate swapped launches); FWHT identity `(H_B x)_0 = √B·μ_B` implemented as post-butterfly DC-zero in `k_nvfp4_quant_fwht16_mc_fused`/`fwht64_mc_fused`; E2M1 RNE boundaries identical between `sw_float_to_e2m1_nibble` and the verifier's exact `Fraction` codec.
- **Verifier/mutants/CI**: CONFIRMED — zero bare `assert`s (uses `check()`/`require()` raising `RuntimeError`); 7 mutations each target a distinct failure path with matching expected error strings; CI pins both action SHAs, `persist-credentials: false`, `permissions: contents: read`, hygiene regex covers `/home/`, `/Users/`, token formats, and internal tag patterns.
- **Hygiene**: CONFIRMED — no secrets, no real filesystem paths (`<remote_gpu_host>`/`<remote_workdir>` are sanitized placeholders in `hardware_toolchain.txt:2`, `ncu_raw.csv:1`, `ncu_details.csv:1`), no TODO/draft markers, no vendor branding.

## 5. Files Read

All 33 staged files: `PR_32_BODY.md`; `.github/workflows/verify-sm120-nvfp4-fwht-sass.yml`; `studies/sm120-nvfp4-fwht-sass/README.md`; `verify/verify_sm120_study.py`; `verify/test_sm120_study_r5.py`; `oracle/cpu_exact_oracle.c`; `cuda/probe_sm120_fp4_mma.cu`; `cuda/run_all.sh`; `cuda/nvml_power_logger.py`; `cuda/parse_ncu_sass.py`; `cuda/sass_fma_cliff_hunter.cu` (full); `cuda/nvfp4_fwht_bench.cu` (full); `receipts/SHA256SUMS`; `receipts/arch_selected.txt`; `receipts/probe_fp4_run.txt`; `receipts/ncu_status.txt`; `receipts/hardware_toolchain.txt`; `receipts/bench_results.json`; `receipts/energy_per_kernel.json`; `receipts/nvml_summary.json` (full); `receipts/nvml_power_10hz.csv` (head); `receipts/accuracy_results.json`; `receipts/diff_strict_nofma.json`; `receipts/diff_default_fma.json`; `receipts/diff_fastmath.json`; `receipts/diff_lowprec.json`; `receipts/diff_pairwise_matrix.json`; `receipts/ncu_raw.csv`; `receipts/ptxas_summary.txt`; `receipts/ncu_details.csv` (head); `receipts/sass_summary.json` (lines 1–700, 2050–2962); `receipts/sass_witnesses.txt` (lines 1–120, 2800–3397); `receipts/ncu_summary.json` (head, structure confirmed).