# Independent Read-Only Technical Audit Request

You are conducting a rigorous, adversarial, read-only technical audit of a staged pull-request snapshot located in the current working directory.

## Tool & Execution Constraints
- You are restricted to `read_file` only. Do **not** invoke shell, bash, or file-write tools.
- Batch multiple `read_file` calls in parallel on every turn so you can inspect the repository efficiently within your time budget.
- Base every claim and finding strictly on text you directly read from the staged files, citing exact relative `path:line` locations. Do not guess or infer unverified values.

## Staged File Manifest (33 files, relative to working directory)
Read all compact files completely in parallel batches. For the three large raw receipt files (`ncu_summary.json`, `sass_summary.json`, `sass_witnesses.txt`), read targeted line ranges covering all audited kernels, opcodes, and witnesses alongside the compact summary files (`ncu_raw.csv`, `ptxas_summary.txt`, `diff_*.json`).

1. `PR_32_BODY.md` (20 lines)
2. `.github/workflows/verify-sm120-nvfp4-fwht-sass.yml` (86 lines)
3. `studies/sm120-nvfp4-fwht-sass/README.md` (150 lines)
4. `studies/sm120-nvfp4-fwht-sass/verify/verify_sm120_study.py` (507 lines)
5. `studies/sm120-nvfp4-fwht-sass/verify/test_sm120_study_r5.py` (136 lines)
6. `studies/sm120-nvfp4-fwht-sass/oracle/cpu_exact_oracle.c` (172 lines)
7. `studies/sm120-nvfp4-fwht-sass/cuda/probe_sm120_fp4_mma.cu` (76 lines)
8. `studies/sm120-nvfp4-fwht-sass/cuda/run_all.sh` (149 lines)
9. `studies/sm120-nvfp4-fwht-sass/cuda/nvml_power_logger.py` (229 lines)
10. `studies/sm120-nvfp4-fwht-sass/cuda/parse_ncu_sass.py` (346 lines)
11. `studies/sm120-nvfp4-fwht-sass/cuda/sass_fma_cliff_hunter.cu` (919 lines)
12. `studies/sm120-nvfp4-fwht-sass/cuda/nvfp4_fwht_bench.cu` (1,618 lines)
13. `studies/sm120-nvfp4-fwht-sass/receipts/SHA256SUMS` (20 lines)
14. `studies/sm120-nvfp4-fwht-sass/receipts/arch_selected.txt` (1 line)
15. `studies/sm120-nvfp4-fwht-sass/receipts/probe_fp4_run.txt` (1 line)
16. `studies/sm120-nvfp4-fwht-sass/receipts/ncu_status.txt` (2 lines)
17. `studies/sm120-nvfp4-fwht-sass/receipts/hardware_toolchain.txt` (49 lines)
18. `studies/sm120-nvfp4-fwht-sass/receipts/bench_results.json` (21 lines)
19. `studies/sm120-nvfp4-fwht-sass/receipts/energy_per_kernel.json` (113 lines)
20. `studies/sm120-nvfp4-fwht-sass/receipts/nvml_summary.json` (393 lines)
21. `studies/sm120-nvfp4-fwht-sass/receipts/nvml_power_10hz.csv` (554 lines)
22. `studies/sm120-nvfp4-fwht-sass/receipts/accuracy_results.json` (178 lines)
23. `studies/sm120-nvfp4-fwht-sass/receipts/diff_strict_nofma.json` (13 lines)
24. `studies/sm120-nvfp4-fwht-sass/receipts/diff_default_fma.json` (13 lines)
25. `studies/sm120-nvfp4-fwht-sass/receipts/diff_fastmath.json` (13 lines)
26. `studies/sm120-nvfp4-fwht-sass/receipts/diff_lowprec.json` (25 lines)
27. `studies/sm120-nvfp4-fwht-sass/receipts/diff_pairwise_matrix.json` (298 lines)
28. `studies/sm120-nvfp4-fwht-sass/receipts/ncu_raw.csv` (16 lines)
29. `studies/sm120-nvfp4-fwht-sass/receipts/ptxas_summary.txt` (214 lines)
30. `studies/sm120-nvfp4-fwht-sass/receipts/ncu_details.csv` (607 lines)
31. `studies/sm120-nvfp4-fwht-sass/receipts/sass_summary.json` (2,962 lines)
32. `studies/sm120-nvfp4-fwht-sass/receipts/sass_witnesses.txt` (3,397 lines)
33. `studies/sm120-nvfp4-fwht-sass/receipts/ncu_summary.json` (16,154 lines)

## Audit Objectives

### 1. Exact Prose-vs-Receipt Consistency (`PR_32_BODY.md` & `README.md` vs `receipts/*`)
Cross-check every headline figure, table cell, percentage, ratio, and SASS quote against the raw JSON/CSV/TXT receipts:
- Hardware & toolchain metadata (`hardware_toolchain.txt`, `arch_selected.txt`, `probe_fp4_run.txt`, `ncu_status.txt`).
- Study A `ncu` & SASS table for all 5 quantiser kernels (plus 5 WMMA GEMM kernels + codec check = 11 kernels): register counts (`17-18`), static SMEM (`0 B`), spills (`LDL=0`, `STL=0`), SASS instruction counts, `SHFL.BFLY` counts (`3/9/12/9/13`), active warps, DRAM SOL (`92.69%-93.39%`), L2 SOL, wall time, effective bandwidth, steady NVML power (`164.97-165.03 W`, `n=24-25`), board energy (uJ/tok), energy tax (`+0.26%`, `+7.15%`, `+6.03%`, `+4.83%`), and WMMA GEMM times/TFLOPs/power.
- Study A accuracy table across all 7 distributions (`multi_outlier_llm_real`, `attention_sink_dc_biased`, `powerlaw_pareto_signed`, `student_t3_heavy`, `laplace_heavy`, `gaussian_null`, `attention_sink_spike`): kurtosis, mean & p99 `Phi_16` (`2.480 -> 1.802`, `1.793`, `p99 3.747 -> 2.279`), recon rel-L2, logit rel-L2 (`0.1323 -> 0.1176`, `-11.1%`), argmax flips (`717 -> 657`, `-8.4%`), inside/outside `T_RMS` flip rates & denominators, BF16 outside-tube flips (`0`), and the honest 1-sparse `attention_sink_spike` obstruction (`Phi_16 3.967 -> 1.262`, recon `0.0922` vs `0.1134`, flips `734` vs `861`, `FWHT_64` aliasing `p99 2.827`).
- Study B 12,000-case differential compiler audit: `0/12,000` CPU strict IEEE vs GPU `strict_nofma_O0`, `4,435` `-O3 -fmad=true` divergences (`659` opposite-sign), `1,067 -> 2,760` exact flips; every table row (`schur_fp32` `766` flips / `923` total / `1,805` `90.25%` antisym; `schur_fp64` `637` flips / `861` total / `1,725` `86.25%` antisym; `kuramoto_fp32`; `orbital_fp32` `99`/`98`/`33` insts & `194` fastmath divergences / `156` opposite-sign; `fwht16_uncentered` vs `fwht16_mc` `0/3,000` across FP32/FP16/BF16/NVFP4 vs `2,937/3,000` NVFP4; `dot_margin_fp32` `188 -> 687` `3.65x`); verbatim `sm_120a` SASS quotes (`DMUL`/`DADD`/`DFMA`, `MUFU.RCP`, `FFMA.FTZ`) and exact FP32/FP64 witness numbers.
- Overall NVML telemetry (`553` samples, `10.000 Hz`, `55.20 s`, `137.07 W`, `min 19.00 W`, `peak 168.76 W`, `2,016.57 MHz`, `63 C`, `7,576.77 J`, `2.10465887 Wh`) and presence of the board-level NVML energy disclaimer (not isolated on-die logic or Landauer energy) across `PR_32_BODY.md`, `README.md`, `nvml_summary.json`, and `energy_per_kernel.json`.

### 2. CUDA, C11 Oracle & Script Correctness
Inspect `nvfp4_fwht_bench.cu`, `sass_fma_cliff_hunter.cu`, `probe_sm120_fp4_mma.cu`, `cpu_exact_oracle.c`, `parse_ncu_sass.py`, `nvml_power_logger.py`, and `run_all.sh` for:
- Exact mathematical equivalence between the C11 oracle test-case generator/formulas and the CUDA cliff-hunter generator/formulas (seeds, bounds, signs, tie/zero semantics, antisymmetry checks).
- Correctness of `FWHT_16` / `FWHT_64`, zero-extra-shuffle mean-centring (`(H_B x)_0 = sqrt(B) * mu_B`), E2M1/UE4M3 hardware vs software codec verification, WMMA GEMM paths, effective bandwidth formulas, and NVML phase-window energy integration.
- Any discrepancy between what the code actually computes and what `README.md` or `PR_32_BODY.md` describes.

### 3. Verifier, Mutation Suite & CI Workflow Integrity
Inspect `verify_sm120_study.py`, `test_sm120_study_r5.py`, and `.github/workflows/verify-sm120-nvfp4-fwht-sass.yml`:
- Confirm zero bare `assert` statements across all Python files (`verify/*.py`, `cuda/*.py`).
- Check compatibility with 3-mode isolated execution (`-I -B`, `-I -O -B`, `-I -B -W error`), fail-closed error handling, and whether all 7 mutations in `test_sm120_study_r5.py` genuinely test distinct failure paths without vacuity.
- Identify any verification blind spots (claims in `README.md` or receipts not checked by `verify_sm120_study.py`, weak bounds, or edge cases).
- Review CI workflow hygiene (pinned action SHAs, `persist-credentials: false`, minimal `permissions`, hygiene regex coverage).

### 4. Public-Repository Hygiene
Scan every file read for:
- Secrets, tokens, or credentials.
- Personal filesystem paths (user home directories or local workstation paths).
- Stray internal tracking IDs or draft/TODO markers.
- Unrelated AI/tool/vendor branding or attribution artifacts.

## Required Report Format
Structure your final response clearly with:
1. **Verdict**: One of `PASS`, `PASS_WITH_NITS`, `PASS_WITH_MINOR`, `PASS_WITH_MAJOR`, or `FAIL`.
2. **Severity Counts**: Exact counts for `BLOCKER (B)`, `MAJOR (M)`, `MINOR (m)`, and `NIT (N)`.
3. **Findings Table & Evidence**: Every finding with severity, exact `file:line`, quoted/numeric evidence, and concrete fix recommendation.
4. **Verification Matrix**: Brief confirmation of each audited domain (Study A `ncu`/SASS/energy, Study A accuracy & obstruction, Study B 12,000-case differential & SASS witnesses, CUDA/C11 source parity, verifier/mutants/CI, hygiene).
5. **Files Read**: Complete list of unique staged files you directly read.
