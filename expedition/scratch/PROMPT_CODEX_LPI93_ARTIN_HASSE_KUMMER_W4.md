You are executing two high-EV exact-Z/Q frontier math discoveries (`U-LPI93-ARTIN-HASSE-WAVE4` + `U-LPI93-KUMMER-WAVE4`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_artin_hasse_kummer_w4/`.

CONTEXT FILES TO READ FIRST:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_math_convergence_weave/probe_faulhaber_wall_neighbors.py` (especially `N3` Kummer irregular prime `+1` upward antipode & `N5` Orphaned Artin-Hasse Pole Theorem + `Cure 1b` / `Cure 2`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls/verify_faulhaber_walls.py` (exact Wave 4 constant terms `D_K ... D_3` across `(s, m, n)`, genus-0 & genus-1 CM families `s in {1, 2, 3, 4, 6}`, and the `p = 5, K = 23` `p^2` wall!)

OBJECTIVES (EXACT ARITHMETIC ONLY — `int` and `fractions.Fraction`, ZERO floats, ZERO bare `assert`s):
1. **Experiment A — General `(s, m, n)` Artin–Hasse / Rational Cure (`U-LPI93-ARTIN-HASSE-WAVE4`):**
   - For central-binomial (`s = 1`, `C_1 = 4` or `16`) and general algebraic/hypergeometric families `s in {1, 2, 3, 4, 6}` (including `(s, m, n)` from Wave 4 `D_K ... D_3`), identify the exact rational scaling factor `C_s` in `Cure 1b` (`C_s^{-(p-1)a} * T(a)`) and/or the exact Artin–Hasse orphan-removal twist `Cure 2` that removes the orphaned `m = 1` pole at `K = p - 1`.
   - **Mandatory Kill Gate 1:** Test directly on `(p = 5, s = 1, m = -26, n = 1, K = 4, r = 3, 4, 5)` and `(p = 5, s = 2, m = -26, n = 1, K = 4, r = 3, 4, 5)` — does `Cure 1b` / `Cure 2` lift the `-1` drop back to the exact naive floor (`+0` loss) for ALL tested `(m, n)` or does `m != 0` shift the orphaned pole by an explicit function of `(s, m, n)`?
   - **Mandatory Kill Gate 2:** Test across `p in {5, 7, 11}`, `s in {1, 2, 3, 4, 6}` (genus-1 CM families too!) at `K = p - 1`. Does each genus-1 CM family `s in {3, 4, 6}` have its OWN exact rational `C_s` (e.g. from the discriminant / Mahler constant `16, 27, 64, 432` or `j`-invariant / `q`-expansion)? Derive and verify the exact formula for `C_s`!
   - **Mandatory Kill Gate 3 (The `p^2` Wall):** Test `Cure 1b` and `Cure 2` at the `p^2` wall `(p = 5, K = 23, 24, r = 22, 23)` where `U-E6-P11` found `292 vs 293` (`d = 25 -> order 19`)! Does `Cure 1b` / `Cure 2` heal the `p^2` breakdown too (lifting `292 -> 293` or higher), or does a secondary `p^2`-mode survive? Report exact valuations honestly!

2. **Experiment B — General Kummer Irregular-Prime `+1` Upward Antipode Law (`U-LPI93-KUMMER-WAVE4`):**
   - We previously found that at `K = 4, r = 3` (naive floor `12`), `p = 5 -> 11` (`-1` von Staudt–Clausen pole), `p = 7, 11, 13 -> 12` (`0` regular), and `p = 37 -> 13` (`+1` Kummer irregular zero because `37 | num(B_32)`!).
   - Test across ALL primes `5 <= p <= 71` (specifically including the first three irregular primes **`p = 37` (`B_32`), `p = 59` (`B_44`), `p = 67` (`B_58`)** plus matched regular controls `p = 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 61, 71`) for `K in {3, 4, 5, 6}` and multiple `(s, m, n)`!
   - Pin down the EXACT selection rule: for an irregular pair `(p, 2k)` (`p | num(B_{2k})`), at which exact `K` and `r` does the `+1` upward notch occur? Does `p = 37` notch at `K = 4` because `p - 2k = 37 - 32 = 5 = K + 1`? If so, predict & test where `p = 59` (`59 - 44 = 15`) and `p = 67` (`67 - 58 = 9`) notch! Does `p = 67` show an exact `+1` upward notch at `K = 8` (and NOT at `K = 4, 6, 7`), and `p = 59` at `K = 14` (or check the exact index relation!)? Verify directly with exact arithmetic!
   - Also check whether the `+1` upward notch persists or changes for general `(s, m, n)` (e.g., `m = 0` vs `m != 0`, `s = 1, 2, 3, 4, 6`)!

DELIVERABLES in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_artin_hasse_kummer_w4/`:
1. `verify_artin_hasse_kummer_w4.py` — self-contained exact-Z/Q verifier (0 floats, 0 bare `assert`s, fast deterministic execution <= 30s), writing `CERT.json`.
2. Run `3× -I` parity check (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`), confirming identical `CERT.json` SHA-256 across all 3 runs and `all_checks_passed: true`.
3. `FINDINGS.md` (`<=30` lines): exact proved/confirmed laws, exact falsifications if any, verbatim numbers/valuations, exact formula for `C_s` and irregular-prime selection rule `(p, 2k) -> K`, file:line anchors, and SHA-256 hashes.
4. Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan` on all 3 output files (PASS on all).
5. Write a <=10-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_ah_kummer_receipt.txt`.
