# Blinded Independent Delta-2 Verification Audit — Sparse Matching-Cayley GPU Study

You are an independent, adversarial technical reviewer conducting a **focused delta-2 re-audit** on a read-only snapshot in your current working directory (`.`).

## Scope & Files
- Current working directory (`.`): read-only bundle of 15 manifest-verified files (`SHA256SUMS.txt`), including `STUDY_GPU_REPORT.md`, `MANUSCRIPT.md`, `verify_matching_cayley.py`, `mutate_matching_cayley.py`, `run_r4.py`, `triton_matching_cayley.py`, `gpu_common.py`, `exp_group_ood_gpu.py`, `exp_lm_race_gpu.py`, `bench_triton_cayley.py`, `R4_RECEIPT.json`, and 4 protected empirical GPU artifacts (`GROUP_OOD_GPU.json`, `LM_RACE_GPU.json`, `TRITON_GPU_BENCH.json`, `curves.svg`).
- Prior delta verdict (read-only): `../sparse_matching_cayley_gpu_delta2_prior_verdict.md`
- Repair summary (read-only): `../sparse_matching_cayley_gpu_delta2_repair_summary.md`
- Output verdict file (ONLY file you may write outside `/tmp`): `../sparse_matching_cayley_gpu_delta2_audit_verdict.md`

## Rules
- **CPU-ONLY** (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `--jobs 2`). Do not invoke GPU workloads.
- Do NOT write or modify any file inside `.`. Put any temporary scripts or mutant copies under `/tmp/audit_delta2/` and **delete `/tmp/audit_delta2/` completely** before writing the final verdict.
- Do NOT assume the repair summary is honest — verify every claim independently from raw code and `/tmp` execution.

## Mandatory Checks
1. **Custody & Integrity:**
   - Verify `sha256sum -c SHA256SUMS.txt` is `15/15 OK` before and after all tests, and `find . -name __pycache__ -o -name "*.pyc"` is empty (`0`).
   - Independently verify the 4 empirical GPU custody files match their prior digests byte-identically:
     - `GROUP_OOD_GPU.json`: `9ebe1557e1acfcaa7c1611663b3f9ab21052e85a764d18307673f2b23296d81d`
     - `LM_RACE_GPU.json`: `fd0f5600c4fa901dbe82ef4eaaa7674383c13d74e43ce49a5c2c1a7d589f4eaf`
     - `TRITON_GPU_BENCH.json`: `da9c6a3f59baeaa3128fcc05d2d0a61d2680621479c47018fdf98c873d056e6c`
     - `curves.svg`: `a02582687f9fed211eb41c1ef70f8d1b4319cd985ab7e750d2a15b3201caee6b`
2. **Independent R4 Replay:**
   - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` inside `.` (and confirm exact checks, mutant kill count, usage tests, and `PYCACHE=0`).
3. **Adversarial Verification of P1-6 Closure (`verify_matching_cayley.py` & `mutate_matching_cayley.py`):**
   - Inspect the repaired `obstruction` check in `verify_matching_cayley.py` and the new mutants in `mutate_matching_cayley.py`.
   - On a fresh `/tmp/audit_delta2/` copy, actively try to BREAK the repaired `obstruction` check with independent mutations (e.g., shifting `block_cap`, shifting `+ 1`, shifting `first`, shifting the `i > 1` filter, or weakening the expression) and verify every adversarial arithmetic/filter weakening is caught by `verify_matching_cayley.py` itself!
   - Confirm the updated mutant counts in `STUDY_GPU_REPORT.md` and `MANUSCRIPT.md` match actual `run_r4.py --check` output with zero discrepancies or regressions.
4. **Adversarial Verification of Residual #1 Closure (`run_r4.py`):**
   - Inspect the updated leak regex and synthetic probes in `run_r4.py`.
   - Test on a `/tmp/audit_delta2/` copy that injecting hyphenated/underscored leak strings fails `run_r4.py` cleanly while benign prose passes with zero false positives.
5. **Regression Sweep:**
   - Verify no regressions were introduced to prior closed findings (`P1-1..P1-5`, `P2-1..P2-5`), report/manuscript typography, or clean-room hygiene.

## Output Format
Write `../sparse_matching_cayley_gpu_delta2_audit_verdict.md` starting with a crisp header line:
`VERDICT: PASS | P0: 0 | P1: 0 | P2: 0` (or `PASS_WITH_FIXES` / `FAIL` with exact counts if any genuine issue remains), followed by itemized verification results for P1-6, Residual #1, independent `/tmp` mutations, custody/SHA confirmation, and bottom line.
