# Task W15-C: Fast Full 1,245/1,245 Exact-Int MatMul Corpus Sweep + SOP-7 Ledger Sync + Safe Stale-Stage Cleanup

You are running in `$HOME/Projects/expedition`. Do NOT write anything to `/tmp`.

## Part 1: Finish ALL 1,245/1,245 Local MatMul Schemes Exactly in <30s (Zero Network Calls, Zero SKIP!)
In `W15-B3`, `verify_all_1245_exact.py` only finished 60/1,245 schemes because pure-Python quadruple loops over large tensors were slow.
All 1,245 JSON files are already on disk under `scratch/lpi206_ml_campaign/w15b_portals/matmul-explicit-schemes/r01` .. `r10`.

1. Write a blazing-fast **exact integer** verifier `scratch/lpi206_ml_campaign/w15b3_work/verify_all_1245_fast_exact.py` (0 bare asserts, zero network calls!) that verifies **ALL 1,245/1,245 schemes** with **0 SKIP**:
   - **Why it takes <5 seconds:** Use exact sparse bilinear contraction! For each scheme `(m, n, p, R)`, scale `U, V, W` by exact integer LCMs `D_u, D_v, D_w` so `U_int` is `(m*n) x R`, `V_int` is `(n*p) x R`, `W_int` is `(m*p) x R` of exact Python `int`s.
   - Instead of an `O(m^2 n^2 p^2 R)` nested loop, exploit sparsity directly:
     - For each `(a_idx = i*n + j)` and `(b_idx = k*p + l)`, let `active_r` be the intersection of nonzero `r` indices in `U_int[a_idx]` and `V_int[b_idx]`.
     - Accumulate `acc[c_idx] += U_int[a_idx, r] * V_int[b_idx, r] * W_int[c_idx, r]` ONLY over nonzero `c_idx` in `W_int[:, r]` (or even faster: use `numpy` exact `int64` / `object` matrix multiply `M = (U_row * V_row) @ W^T` when max intermediate product fits strictly in signed `int64` `< 2^62`, checked rigorously via `max_abs_u * max_abs_v * max_abs_w * R < 2**62`, with automatic exact Python `int` fallback whenever `>= 2**62`!).
     - Even better: check `sum_r (u_{a,r} v_{b,r}) W_{c,r}` using `int64` BLAS/numpy matrix-matrix multiplication: for each fixed `a` (`m*n` rows), form `P_a = U[a, :] * V` (`(n*p) x R`), compute `Out_a = P_a @ W.T` (`(n*p) x (m*p)`) in ONE single exact `int64` numpy matmul (when overflow-safe bound `sum_r |u_{a,r} v_{b,r} w_{c,r}| < 2^62` holds, else exact Python `int`!), and compare exact equality against `(D_u * D_v * D_w) * Target_a`!
     - **Zero false positives, 100% mathematically exact integer identity** across all `1,245/1,245` files!
   - Also run independent zero-shared-code `fractions.Fraction` verification on the **Top 25 corpus-wide Pareto schemes** AND **60 deterministic corrupted controls** (`60/60` rejected by BOTH verifiers).
   - Compute exact corpus-wide stats across all `1,245/1,245` schemes:
     - Total PASS / FAIL / SKIP (`0` SKIP!), exact counts of `pure_int`, `pure_dyadic`, `non_dyadic`.
     - True corpus-wide Top 15 by `omega_eff = 3*ln(R)/ln(m*n*p)`.
     - True corpus-wide nondominated Pareto frontier for ML/kernel-eligible dyadic/int schemes (`max_abs_coeff <= 4`, ranked by product cut %, `G/(m*n*p)` ratio where `G = sum_r ||u_r||_1 ||v_r||_1 ||w_r||_1 >= m*n*p`, and direct addition ratio `adds / (m*p*(n-1))`).
     - Run **3x R4 parity** (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error`) and verify byte-identical JSON SHA-256 across all 3 runs + `0` bare asserts via `ast.parse`!

## Part 2: SOP-7 Disk-Backed Ledger Sync (`W14-C`, `W14-ORG`, `W15-A2/A3`, `W15-B2/B3`, `W15-E` V14, `W15-C` Full 1,245)
Update the 4 expedition ledgers cleanly (strictly keeping `EXPERIMENTATION_QUEUE.md` `<=25` open WIP cap, `0` secrets, `0` host `/home/<user>` paths!):
1. `cartography/frontier_portals.md`: Append compact verified entries for all 6 `LPI-216` portals (`Goldbach-Proofs`/`goldbach.tech` + `lsernau/grh-lean`, Zenodo `25445161` `K64`, `pml777/collatz-cycle-bound`, `aviv-stack/matmul-explicit-schemes` full `1,245/1,245` result, `jacobbudnitz.com/mathematics/` 504 catalog + `reduced-graphs-attaining-inertia-equality` Haynsworth PASS / Kron FAIL).
2. `cartography/PI_IDEAS_LEDGER.md`: Update `LPI-206..LPI-216` statuses cleanly (`W14-C`, `transverse-interp#35`, `weft` 331/331, `V14`, `LPI-216` 6 portals + `W15-A3`/`W15-B3`/`W15-C` findings).
3. `cartography/EXPERIMENTATION_QUEUE.md`: Update completed rows and add `W16-A` (Peel 8 `||W_U x perp_W_U` superadditive synergy autopsy), strictly keeping open WIP `<=25` (archive/close completed rows 1-for-1!).
4. `verification/AUDIT_LOG.md`: Append compact `W14-C`, `W14-ORG` (`transverse-interp#35`), `W15-A2/A3`, `W15-B2/B3`, `W15-C` (`1,245/1,245` exact Brent) audit entries with exact SHA-256s and `T4` verdicts. Run `$HOME/.local/bin/aletheia audit-check` on the modified ledgers (passing `--safety-max-file-bytes 33554432` on `AUDIT_LOG.md`, skipping `--include-host-hygiene` on `AUDIT_LOG.md` per SOP-11) and verify PASS!

## Part 3: Safe Cleanup of Obsolete Timed-Out `w14b` Temp Stage Files ONLY
- Delete ONLY the obsolete timed-out `W14-B` (incomplete) stage files:
  `$HOME/w14b-corpus-stage`, `$HOME/w14b-*`, `/tmp/w14b*`
- Do **NOT** touch `$HOME/w14b2-*` or `publish/aletheia-corpus`! Report freed space (`df -h /tmp /home`).

## Deliverables
1. `scratch/lpi206_ml_campaign/w15b3_work/verify_all_1245_fast_exact.py` + `all_1245_exact_results.json`
2. `scratch/lpi206_ml_campaign/REPORT_W15C_FULL_1245_AND_LEDGER_SYNC.md`
3. `scratch/lpi206_ml_campaign/RECEIPT_W15C_FULL_1245_AND_LEDGER_SYNC.md` (strictly `<=20` lines: exact `1,245/1,245` counts, true corpus-wide best `omega_eff` and best dyadic Pareto schemes, 3x R4 SHA-256, ledger `audit-check` status, and disk freed).
