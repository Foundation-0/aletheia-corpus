# Surgical Micro-Fix Brief — `OPUS-69C` (`Foundation-0/math0#523` — Close Final `1 P0 + 3 P2`)

## Status
A blinded independent delta audit (`AUDIT_OPUS69B_DELTA_VERDICT.md`, read it in full in the working directory!) closed 15 of the 19 prior items (`P0.1` $\kappa$ criterion passed **314/314** independent stabilizer trials; `P0.2..P0.4`, `P0.6`, `P1.1..P1.3`, `P2.1..P2.2`, `P2.4..P2.6`, `P2.8..P2.9` all CLOSED; `82/82` checks / `2,669` items / `158/158` mutants reproduced), leaving ONLY **1 P0 (`P0.5`) and 3 P2s (`P2.3`, `P2.7`, `P2.10`)**.

Working directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus69_j3o_f4_reduction_g8_vec`

## Required Exact Micro-Fixes (Independently Verify Each Before Editing)
1. **`P0.5` (`MANUSCRIPT.md` §6 lines 296–302 & `OPUS69_MATH0_523_REPORT.md` line 40):**
   - Qualify the residual kernel dimension `max(0, r - 2)` as the exact count for **arbitrary binary residuals using homogeneity and divisibility alone**, and explicitly state that for restrictions of invariants at a specified pair `(A, B)` and frame it is an **upper bound** (because additional stabilizer symmetry at fixed `(A, B)` can reduce the invariant restriction kernel to `0` — e.g., `F(A,B,C) = disc(C) + Q_8(A,B,C) det(C_0)` has degree `n = 6` and exact global wall multiplicity `m = 1` (`r = 3`), yet at `A = B = 0` only `disc(C)` remains and its invariant restriction has nullity `0`, while determination for `r <= 2` survives unchanged!).
   - Also check `verify_f4_glennie_reduction.py` to make sure the corresponding check description/comment accurately states unrestricted binary residuals vs upper bound on invariant restrictions (and optionally add the `F(A,B,C) = disc(C) + Q_8(A,B,C) det(C_0)` exact witness check if clean!).
2. **`P2.3` (`OPUS69_MATH0_523_REPORT.md` line 15):**
   - Change `"injective only on the open stratum"` to `"injective on the open stratum and potentially redundant elsewhere"` (matching Theorem 6), noting cleanly that the simultaneous diagonal stratum with simple ordered `C` has unique slice representatives (stabilizer dim `28`), whereas `A = 0` exhibits redundant boundary representatives.
3. **`P2.7` (`verify_f4_glennie_reduction.py`, `mutate_f4_glennie_reduction.py`, `run_r4.py`):**
   - Close BOTH fresh mutation survivors found by the delta audit:
     - **Survivor 1 (`d(Re delta)` vs `d(Im delta)` near verifier line 1109):** Add the discriminating assertion that the tangent `iM` maps to nine zeros and `3 Re delta` in the last coordinate (and/or check rank `10` vs `9` at `M = I`) so replacing `Im delta` differentiation with `Re delta` is killed deterministically!
     - **Survivor 2 (`a - c` -> `b - c` in `Delta` near verifier line 1625):** Compare the evaluation multipliers directly against `2^m`, `(-2)^m`, `(-2)^m` in the existing label order (at `(1, 0, -1)` the mutant gives `1` instead of `2` for `m = 1`) so replacing `a - c` by `b - c` is killed deterministically!
   - Add BOTH corresponding regression mutations to `mutate_f4_glennie_reduction.py` (bringing `158` -> `160` mutants, or more if you also cover the `P0.5` invariant-restriction witness), confirm **100% killed, 0 survivors, 0 misattributed, 0 exception-only**, and update `run_r4.py` expected check/item/mutant/inventory constants cleanly!
4. **`P2.10` (`MANUSCRIPT.md` §8 line 391 & `OPUS69_MATH0_523_REPORT.md` line 60):**
   - Fix both references to Fox (`arXiv:2211.01073v3`) from `Theorem 6.1` to **`Theorem 6.3, equation (6.11), p. 18`** (retaining conservative `N1` tag).

## Mandatory Replay & Receipt
1. Re-run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --write --jobs 4` AND `python3 -I -B run_r4.py --check --jobs 4` AND `sha256sum -c SHA256SUMS.txt` (`6/6 OK`).
2. Confirm ZERO embedded 64-hex digests in `MANUSCRIPT.md` or `OPUS69_MATH0_523_REPORT.md`, ZERO bare `assert`s, ZERO `__pycache__`, ZERO `/home/` or model/CLI leaks in any manifest file.
3. Write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus69_j3o_f4_reduction_g8_vec/REPAIR_OPUS69C_RECEIPT.md` documenting each of the 4 closed items (`P0.5`, `P2.3`, `P2.7`, `P2.10`), exact check/item/mutant counts, and `run_r4.py --check` + `sha256sum -c` output.
