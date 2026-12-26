# Finalize All P0/P1/P2 Referee Fixes on `brouwer_k3` (Write & Verify Immediately!)

You already inspected the referee report (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/REFEREE_BROUWER_K3_ASTRA.md`), `REPORT_BROUWER_K3.md`, `verify_brouwer_k3.py`, `BrouwerK3Sharp.lean`, and `PINGPONG_R1_PEER1.md`, and already proved the boundary expansion (`Phi_1 > 9/10`).

**DO NOT spend turns re-reading files from scratch — edit and verify all target deliverables immediately (finish well within 420s!):**

1. **Fix `verify_brouwer_k3.py`:**
   - **P0-1 Counterexample check:** Add exact rational verification of the referee's sharp-hub counterexample (adjacent `u, v` sharing `D-2` independent neighbours each with 1 private pendant + disjoint `K_{D+1}`, checking `kappa=1, Q=2, nu_k=D+1`, second error term `= 2`, and `Phi_{k-1} - gap_k >= Theta(D^{-1})`).
   - **P0-2 Theorem 10 boundary checks:** Add exact rational verification of `a = b = 0, c = 2, Delta = e_v` (`lambda_1 = 4`), `b = 0, c = 1`, zero-leaf cases, and alternative diagonal supports.
   - **P0-3 Standalone execution (`rc=0` in an empty directory!):** Remove the hard crash on missing `work/cert_k3_exact.txt`! Make `verify_brouwer_k3.py` pass cleanly (`rc=0`) when run completely standalone (copying only `verify_brouwer_k3.py` to an empty temp dir!), with optional `--cert-file` validation that strictly checks `checked_pairs`, rejects duplicate keys, and verifies full index coverage! Keep zero floats and zero bare `assert`s.
2. **Fix `REPORT_BROUWER_K3.md` (plain ASCII punctuation, zero em/en dashes, zero model/vendor/CLI names):**
   - **P0-1:** Replace the false "bounded boundary alone implies `O(D^{-2})`" claim everywhere with the exact true condition (**uniform spectral separation** `D + 1 - nu_k >= c > 0`, e.g., bounded `m = e(G - u)` with `D >= m + 2`), and include the referee's counterexample explicitly as a Sharpness Remark!
   - **P0-2:** Make Section 10 (Theorem 10) **100% self-contained** (inline the complete multi-hub peeling inequality and proof with zero reference to `PINGPONG_R1_PEER1.md`!), fix the `lambda_1 < a + c + 2` slip (explicitly handling `a=b=0, c=2, Delta=e_v` where `lambda_1 = 4`), and prove `b=0, c=1`, zero-leaf, and alternative diagonal support cases explicitly!
   - **P0-3 & P1/P2:** Clarify standalone vs optional external `cert_k3_exact.txt` verification for `n <= 10`; state `k <= n - 1` (or zero-padded convention) in Theorem 13; clearly label `N = 11..16` as floating-point numerical evidence only; simplify Theorem 11b via HMT's stronger tree bound `gap_k >= (k-1)(k-2)/2` (`k >= 3`); replace potentially nonexistent finite minima in Sections 7 & 10 with an exact attainment dichotomy; accurately state the exact algebraic scope of `BrouwerK3Sharp.lean` and enclosure checks in `verify_brouwer_k3.py`.
3. **Append Round 2 SOP-27 Why-Peel to `SOP27_WHY_PEEL_BROUWER_K3.md`:**
   - Add a concise Round 2 T1-T4 false-bedrock sieve analyzing why `c_3 > 0` stayed open despite Theorem 12 + Theorem 13 AND what the spectral-collision counterexample (`nu_k = D + 1`, T2 spectral-separation barrier vs T1 boundary-degree proxy) reveals structurally.
4. **Verify EVERYTHING:**
   - Lean 4.36.0 AND Lean 4.37.1 on `BrouwerK3Sharp.lean` (`TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-tmp`).
   - `verify_brouwer_k3.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) BOTH in-place AND copied alone to `/tmp/test_bk3_standalone_$$` (clean up temp dir afterward!).
