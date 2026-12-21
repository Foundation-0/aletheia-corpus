# Task W16-C: Complete Full 1,245/1,245 Exact-Int MatMul 3x R4 Parity + Ledger Sync (`W16-A` Peel 8 & `math0#298`)

You are running in `$HOME/Projects/expedition`. Do NOT write anything to `/tmp`.

## Part 1: Run Complete 1,245/1,245 Exact-Int MatMul Verification (3x R4 Byte-Identical!)
`scratch/lpi206_ml_campaign/w15b3_work/verify_all_1245_fast_exact.py` (SHA `9f6a99764240...`, 0 bare asserts) is already written and sample-verified!
1. Inspect its CLI options and check why the full run took >100s in `W15-C` (was it the contraction phase or the top-25 `Fraction` reference phase? Optimize ONLY if needed while preserving exact integer / `Fraction` math and `0` bare asserts, e.g. using `multiprocessing` deterministic sorted aggregation or faster sparse `Fraction` check on top 25!).
2. Run ALL `1,245/1,245` schemes (`0` SKIP, `0` network calls!) across all 3 R4 modes (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error`) and confirm **3/3 byte-identical JSON SHA-256**!
3. Extract the TRUE corpus-wide results:
   - Exact PASS / FAIL / SKIP (`1,245/1,245`, `0` SKIP) and breakdown of `pure_int`, `pure_dyadic`, `non_dyadic`.
   - True corpus-wide best `omega_eff` (Top 10).
   - True corpus-wide nondominated ML-eligible dyadic/int Pareto frontier (`max_abs_coeff <= 4`, ranked by product cut %, `G / (m*n*p)` ratio >= 1, and direct addition ratio).
   - Confirm `G >= m*n*p` holds on `1,245/1,245` schemes (`min G/(m*n*p)` across the entire corpus!).

## Part 2: SOP-7 Ledger Sync (`W16-A` Peel 8, `W16-B`/`W16-B2` `math0#298`, `W16-C` Full 1,245)
Update cleanly (maintaining `EXPERIMENTATION_QUEUE.md` `<=25` open WIP cap, `0` secrets, `0` host paths):
1. `cartography/PI_IDEAS_LEDGER.md`: Log Peel 8 (`W16-A` SwiGLU `Gate`-Switch vs `Value`-Brake, `3/3` R4 SHA `017245b2...`), `Foundation-0/math0#298` (`W16-B2`), and full `1,245/1,245` matmul corpus verdict.
2. `cartography/EXPERIMENTATION_QUEUE.md`: Mark `W16-A` DONE (`CERTIFIED_BEDROCK` `3/3` R4) and keep open WIP `<=25`.
3. `verification/AUDIT_LOG.md`: Append compact `W16-A`, `W16-B2` (`Foundation-0/math0#298`), and `W16-C` (`1,245/1,245` full exact Brent) entries with exact SHA-256s and `T4` verdicts.

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W16C_FULL_1245_PARETO_AND_SYNC.md`
2. `scratch/lpi206_ml_campaign/RECEIPT_W16C_FULL_1245_PARETO_AND_SYNC.md` (strictly `<=20` lines: `1,245/1,245` counts, true corpus-wide best `omega_eff`, `min G/(mnp)`, top dyadic Pareto schemes, 3x R4 SHA-256, and ledger sync status).
