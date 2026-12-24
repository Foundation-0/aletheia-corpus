# Fix Blinded Referee P0/P1/P2 Findings on `brouwer_k3` (Self-Contained Repair + SOP-27 Round 2 Peel)

An independent mathematical referee audited `REPORT_BROUWER_K3.md`, `BrouwerK3Sharp.lean`, and `verify_brouwer_k3.py` and returned `FAIL` on 3 concrete P0 issues (while confirming Theorem 12, Corollary 12a for `e(R) <= m, D >= m+2`, Theorem 13 averaging, Sections 1-7, SOS floor `-k^(3/2)`, `D_3 < 39`, regular bound `>= 3 - sqrt 5`, and all 41 Lean theorems PASS!).

Read the full referee report at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/REFEREE_BROUWER_K3_ASTRA.md` (and your existing `PINGPONG_R1_PEER1.md` and `SOP27_WHY_PEEL_BROUWER_K3.md` in the current directory) and fix **EVERY P0, P1, and P2 issue** rigorously and completely:

## Mandatory Fixes
1. **P0-1 (Fix false `O(D^{-2})` bounded-boundary rate claim):**
   - The referee gave an exact counterexample: adjacent `u, v` sharing `D-2` independent neighbours each with 1 private pendant, plus a disjoint `K_{D+1}` (`kappa=1, Q=2, nu_k=D+1`, so `a - nu_k = 1/(D(D+1))`, second error term = `2`, and `Phi_{k-1} - gap_k >= Theta(D^{-1})`).
   - Verify this counterexample explicitly in `verify_brouwer_k3.py` (exact `Fraction`/rational arithmetic, zero floats!), include it as a **Sharpness Remark / Counterexample** in `REPORT_BROUWER_K3.md`, and tighten every statement in `REPORT_BROUWER_K3.md` so the `O(D^{-2})` rate requires **uniform spectral separation** (`D + 1 - nu_k >= c > 0`, e.g. bounded `m = e(G - u)` with `D >= m + 2`), NOT merely bounded boundary `Q`!
2. **P0-2 (Make Theorem 10 100% self-contained & close EVERY boundary case!):**
   - Inline the complete multi-hub peeling proof (no external dependency on `PINGPONG_R1_PEER1.md`!) inside Section 10 of `REPORT_BROUWER_K3.md`.
   - Fix the strict `lambda_1 < a + c + 2` slip (which fails at `a = b = 0, c = 2, Delta = e_v` where `lambda_1 = 4`!) and prove EVERY remaining edge case explicitly: `b = 0, c = 1`, `a = b = 0, c = 2, Delta = e_v`, alternative diagonal supports, and zero-leaf cases — verifying any finite remaining boxes in exact rational arithmetic in `verify_brouwer_k3.py`!
3. **P0-3 (Standalone `verify_brouwer_k3.py` & `n <= 10` auditability):**
   - Fix line 267 so `verify_brouwer_k3.py` runs cleanly (`rc = 0`) even when invoked in a standalone directory WITHOUT `work/cert_k3_exact.txt` (or cleanly separates standalone self-contained checks from optional `--cert-file` verification, while strictly validating `checked_pairs`, duplicate keys, and index coverage whenever a cert log is checked, AND clearly stating in `REPORT_BROUWER_K3.md` what is checked inline vs via optional external cert log!).
4. **P1 & P2 Cleanup:**
   - Theorem 13: explicitly state `k <= n - 1` (or zero-padded convention). Clearly label `N = 11..16` as floating-point numerical evidence only (never proved).
   - Theorem 11b: simplify via HMT's stronger tree bound `gap_k >= (k-1)(k-2)/2` for `k >= 3` (and cite HMT cleanly for `k = 2`).
   - Sections 7 & 10: replace potentially nonexistent finite minima with an exact attainment dichotomy.
   - Section 8 / Lean Scope: clearly state the exact scope of `BrouwerK3Sharp.lean` (algebraic/spectral identities and rational inequalities, NOT full graph-Laplacian formalization), and clarify exact enclosure vs equality in `verify_brouwer_k3.py`.
5. **SOP-27 Round 2 Peel (`SOP27_WHY_PEEL_BROUWER_K3.md`):**
   - Append a crisp **Round 2 Why-Peel & T1-T4 False-Bedrock Sieve** section to `SOP27_WHY_PEEL_BROUWER_K3.md` documenting why `c_3 > 0` stayed open despite Theorem 12 + Theorem 13, AND analyzing the referee's spectral-collision counterexample (`nu_k = D + 1`, T2 basis/spectral-separation wall vs T1 boundary-degree proxy)!
6. **Zero Model/Vendor Names & Verification:**
   - Keep ZERO model/vendor/CLI/internal names in `REPORT_BROUWER_K3.md`, `BrouwerK3Sharp.lean`, `verify_brouwer_k3.py` (plain ASCII punctuation, zero em/en dashes!).
   - Verify BOTH Lean 4.36.0 and Lean 4.37.1 (`TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-tmp`, 0 errors/warnings/sorry), AND verify `verify_brouwer_k3.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) BOTH inside the repo directory AND copied alone into an empty temp directory!
