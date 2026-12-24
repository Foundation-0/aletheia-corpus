# Strike 17 Round 2 (Adversarial Verifier & Sharpener — Astra 6.3): Hall-Operator Equivalence, Signed Acceleration & Rank-r Grassmannian Cut Wall

## Mission (Pure Mathematics — CPU-Only, NO GPU, NO Lean Build Yet!)
Independently audit, adversarially stress-test, try to BREAK, and strengthen every single claim in Round 1's treatise and script:
- Treatise: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/STRIKE17_HALL_COMPLETION_EXPLORATION.md`
- Round 1 Script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/verify_strike17_hall_completion.py`
- Summary: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/SUMMARY_STRIKE17_ROUND1.md`

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/round2_astra/`.
Write ZERO-SHARED-CODE exact rational (`fractions.Fraction` / `int`) verification & adversarial counterexample search scripts.

## Mandatory Adversarial Audits (Try to BREAK Every Claim — Report Any Bug or Tightening Honestly!)

1. **Audit `HO-1` (Universal Connected Weak-Hall Uniqueness & Primal Hellinger Quadratic):**
   - Independently re-derive the exact formula `||M + t Delta||_*^2 = 1 - 2t(a(1-b) - sqrt(a(1-a)b(1-b))) + t^2 a(1-b)` for `Delta = -u|_S v|_{T^c}^T` (prove it via exact singular values of the `2 x 2` reduced matrix in the orthonormal bases `{u|_S/sqrt(a), u|_{S^c}/sqrt(1-a)}` and `{v|_T/sqrt(b), v|_{T^c}/sqrt(1-b)}`!).
   - **ADVERSARIAL ATTACK ON `HO-1`:** Round 1 claims **"Every connected Weak-Hall mask uniquely recovers `u v^T` in ALL dimensions (0 connected non-unique minimizers)"**!
     **TRY HARD TO BREAK THIS CLAIM!**
     Wait: if `a = b` (tight cut `(S, T)`), the primal perturbation `Delta = -u|_S v|_{T^c}^T` only perturbs the SINGLE block `S x T^c` (giving positive `+t^2 a(1-a)` curvature)! What about a **GENERAL** unobserved perturbation `H` supported on `\Omega^c` that perturbs **BOTH** `S x T^c` AND `S^c x T` AND `S x T` simultaneously?!
     - Test ALL `27,068` tight-cut connected `4x4` masks AND general unbalanced rational `(u, v)` AND `5x5` / `6x6` tight-cut masks (e.g., two blocks joined by a SINGLE bridge edge in `S^c x T`!): is `M = u v^T` REALLY the unique nuclear-norm minimizer for EVERY connected Weak-Hall mask in ALL dimensions, OR does a higher-order / multi-block perturbation create a connected Weak-Hall non-unique minimizer (or does block-triangular / face-structure analysis prove it universally for ALL `m, n` and ALL `u, v > 0`?)!
     - Give either an **airtight elementary proof for ALL `(m, n)` and ALL `u, v > 0`** (suitable for Zero-Mathlib Lean 4!) OR an **explicit rational counterexample**!

2. **Audit `HO-2` (Tight-Cut Distributive Lattice & Signed Crossing Threshold `min(|S^c|, |T|) >= 2`):**
   - Independently verify the `4x4` `eps = 1/2` nonzero crossing witness (`Y` signed with `||Y - u v^T||_{op} <= 1`, `Y v = u`, `Y^T u = v`, `Y_{S^c, T} != 0`!) and prove WHY `min(|S^c|, |T|) = 1` forces `Y_{S^c, T} = 0` whereas `min(|S^c|, |T|) >= 2` allows `Y_{S^c, T} != 0`!

3. **Audit `HO-3` (KKT Orthant-Boundary Theorem & Signed Acceleration):**
   - Independently verify:
     - `3x3` star critical threshold `p_c = 1/3`, `p = 1/9` exact `sigma_2^* = 4/5 = rho_odds < 7/8 = sigma_2^+`;
     - Non-symmetric `3x3` `(3,3,3)/(1,4,4)` exact `Q(sqrt(3))` triple separation `sqrt(2/5) < (6*sqrt(3) - 2)/13 < 5/(4*sqrt(3))` (check whether `sigma_2^*` really equals `(6*sqrt(3)-2)/13` and `sigma_2^+` really equals `5/(4*sqrt(3))` — check BOTH upper and lower dual KKT certificates so neither is merely a heuristic upper bound!);
     - Uniform `K_{1,d}^+` (`d >= 3`) exact `sigma_2^* = d/(d+2) < (d-1)/d = sigma_2^+` and the even/odd `d` parity dichotomy (`d=3`: `1/sqrt(3) < 3/5 < 2/3`; `d=4`: `2/3 = rho_odds < 3/4`? Verify for `d = 3, 4, 5, 6` and prove for ALL `d >= 3`!).

4. **Audit `HO-4` (Symmetric `(v, k, lam)`-BIBD Saturation vs `C_{2m}` Cheeger-Square Gap):**
   - Independently prove that EVERY symmetric `(v, k, lam)`-BIBD (`A A^T = (k - lam) I + lam J`) achieves `sigma_2(A/k) = sqrt(k - lam)/k` AND compare it against the exact single-vertex (`|S| = 1`, `a = 1/v`, `b = k/v`) Odds-Ratio Wall `sqrt((1/v)(1 - k/v) / ((1 - 1/v)(k/v))) = sqrt((v - k) / ((v - 1) k))` — **CHECK THAT IDENTITY:** since `k(k-1) = lam(v-1)`, `(v-k)/(v-1) = (v-1 - (k-1))/(v-1) = 1 - lam/k = (k - lam)/k`, so `sqrt((v-k)/((v-1)k)) = sqrt(k-lam)/k` **EXACTLY!!** What a jaw-dropping algebraic identity! Check if the converse holds (are symmetric BIBDs the ONLY `k`-regular bipartite graphs saturating the single-vertex Odds-Ratio Wall?! Test and prove or give counterexample!).

5. **Audit `HO-5` & `HO-6` (THE `N2` CROWN JEWELS — Universal Rank-`r` Grassmannian Odds-Ratio Wall & Exact Pure-`Q` Kill of Strict Loewner Matrix Hall at Rank 2!):**
   - **Check `HO-5` with EXTREME rigor:**
     - Does `||P_{T^perp}(Y)||_{op}^2 >= lambda_max(Odds(A_S) Odds(B_T)^{-1})` hold for **EVERY** rank-`r` matrix `M = U V^T`, **EVERY** cut `(S, T = N_Omega(S))`, and **EVERY** real/complex `Y` supported on `Omega` with `P_T(Y) = U V^T` (assuming `A_S < I_r` and `0 < B_T < I_r` so inverses exist; handle boundary eigenvalues `0` or `1` cleanly too!)?
     - Check the EXACT algebra of `x_perp = (I - U U^T) P_S U c` and `y_perp = (I - V V^T) P_T V d`:
       - `||x_perp||^2 = c^T (A_S - A_S^2) c = c^T A_S(I - A_S) c`
       - `||y_perp||^2 = d^T (B_T - B_T^2) d = d^T B_T(I - B_T) d`
       - Wait: what is `x_perp^T W y_perp`?!
         Compute it from scratch with ZERO trust in Round 1!!
         `P_T(Y) = U V^T` means `U^T Y = V^T`? NO!! `P_T(Y) = U U^T Y + Y V V^T - U U^T Y V V^T = U V^T`, which means:
         `U^T Y V = I_r`, `U^T Y (I - V V^T) = 0`, AND `(I - U U^T) Y V = 0`, i.e., `Y V = U` AND `U^T Y = V^T`!!
         Verify BOTH `Y V = U` and `U^T Y = V^T`! Then:
         `x_perp^T (Y - U V^T) y_perp = (P_S U c - U A_S c)^T Y (P_T V d - V B_T d)`
         Since `Y_{S, T^c} = 0`, `(P_S U c)^T Y (P_T V d) = (P_S U c)^T Y (V d) = (P_S U c)^T (U d) = c^T A_S d`!
         And `(P_S U c)^T Y (V B_T d) = c^T A_S B_T d`, `(U A_S c)^T Y (P_T V d) = c^T A_S B_T d`, `(U A_S c)^T Y (V B_T d) = c^T A_S B_T d`!
         So `x_perp^T W y_perp = c^T A_S (I_r - B_T) d`!!
         Now substitute `c = (A_S(I-A_S))^{-1/2} p`, `d = (B_T(I-B_T))^{-1/2} q` -> the operator norm of the `r x r` compressed matrix `M_{S,T} = (A_S(I-A_S))^{-1/2} A_S(I-B_T) (B_T(I-B_T))^{-1/2}` has squared singular values = eigenvalues of:
         `M_{S,T}^T M_{S,T}` = eigenvalues of `Odds(A_S) Odds(B_T)^{-1}` (Wait: **CHECK NON-COMMUTING `A_S` AND `B_T`!!** Does `M_{S,T}^T M_{S,T}` REALLY have eigenvalues equal to `Odds(A_S) Odds(B_T)^{-1}`, OR is `(I - B_T)` in the middle giving a **DIFFERENT** matrix `B_T^{-1/2}(I-B_T)^{1/2} A_S(I-A_S)^{-1} (I-B_T)^{1/2} B_T^{-1/2}` — WAIT A SECOND!!
         CHECK THAT!!
         `M_{S,T} M_{S,T}^T = (A_S(I-A_S))^{-1/2} A_S (I - B_T) B_T^{-1}(I - B_T)^{-1} (I - B_T) A_S (A_S(I-A_S))^{-1/2}`
         `= A_S^{1/2}(I-A_S)^{-1/2} (I - B_T) B_T^{-1} A_S^{1/2}(I-A_S)^{-1/2}`!!
         And `(I - B_T) B_T^{-1} = Odds(B_T)^{-1}` and `A_S^{1/2}(I-A_S)^{-1/2} * A_S^{1/2}(I-A_S)^{-1/2} = A_S(I-A_S)^{-1} = Odds(A_S)`!!
         Since `X Y X` has the EXACT SAME nonzero eigenvalues as `X^2 Y` = `Odds(A_S) Odds(B_T)^{-1}` EVEN WHEN `A_S` AND `B_T` DO NOT COMMUTE!!
         **YES!! CHECK EVERY MATRIX MULTIPLICATION FACTOR CAREFULLY — ESPECIALLY THE SIGN/SYMMETRY AND WHETHER `||W||_{op} < 1` REALLY EQUALS `A_S < B_T` IN LOEWNER ORDER!!**
         Check: `lambda_max(Odds(A_S) Odds(B_T)^{-1}) < 1` iff `Odds(A_S) < Odds(B_T)` iff `(I-B_T)^{-1}(B_T - A_S)(I-A_S)^{-1} > 0` — WAIT: IS `(I-B)^{-1}(B-A)(I-A)^{-1}` EVEN SYMMETRIC WHEN `A` AND `B` DON'T COMMUTE?!
         **CRITICAL ADVERSARIAL CHECK!!** Look at `Odds(B) - Odds(A) = B(I-B)^{-1} - A(I-A)^{-1} = ((I-B)^{-1} - I) - ((I-A)^{-1} - I) = (I-B)^{-1} - (I-A)^{-1} = (I-B)^{-1} ((I-A) - (I-B)) (I-A)^{-1} = (I-B)^{-1}(B-A)(I-A)^{-1}`!!
         That IS symmetric because `Odds(B) - Odds(A)` is a difference of two symmetric matrices! AND by operator monotonicity of `x -> x / (1-x) = (1-x)^{-1} - 1` on `[0, I)`, `A < B` DOES imply `Odds(A) < Odds(B)` — **WAIT: DOES `Odds(A) < Odds(B)` IMPLY `A < B`?!**
         YES!! Because `x -> x/(1+x) = 1 - (1+x)^{-1}` is ALSO operator monotone on `[0, \infty)` (Loewner's theorem for `t -> -1/t`!!)!
         So **`Odds(A) < Odds(B) \iff A < B` EVEN FOR NON-COMMUTING `r \times r` MATRICES!!**
         Verify this ENTIRE operator-monotone equivalence completely from scratch using ONLY elementary Schur/congruence algebra (no Loewner theorem needed: just `(I-A)^{-1} - (I-B)^{-1} > 0 \iff (I-B) < (I-A) \iff A < B` via `X > Y > 0 \iff Y^{-1} > X^{-1}`!!), AND verify the **rank-1 primal descent perturbation** when `A_S \not\preceq B_T`!
   - **Check `HO-6` (`6x2` `(U_6, V_6)` on `Circ6(0,1,2,3)`):**
     - Independently verify from scratch in exact `Fraction`:
       1. `U_6^T U_6 = I_2` and `V_6^T V_6 = I_2` (exact rational/scaled orthonormal!).
       2. ALL `112/112` proper non-empty cuts `(S, T = N_Omega(S))` satisfy `A_S < B_T` strictly (check determinant + trace of `B_T - A_S` in exact `Fraction`!).
       3. `P_T(Y) = U_6 V_6^T` IS feasible for some `Y` supported on `Circ6(0,1,2,3)`!
       4. The pure-`Q` variational dual lower-bound certificate `(Dq, Lq, Rq)` REALLY proves `||P_{T^perp}(Y)||_{op} > 5/4 > 1` for **EVERY** matrix `Y` supported on `Circ6(0,1,2,3)` with `P_T(Y) = U_6 V_6^T`! Check that `P_Omega(Dq) = 0`, `P_T(Dq) = 0` (or exact duality pairing `<Y, Dq> = <U V^T, Dq>`!), and `||Dq||_* <= ...`! **TRY TO FIND ANY BUG IN `(Dq, Lq, Rq)`!**
       5. Check if there is an EVEN SMALLER counterexample (`4x4` or `5x5` rank-2!) or if `6x6` is minimal!
       6. Independently verify the Perron-Frobenius mandatory-negativity theorem at `r >= 2` (exact elementary proof!).

## Deliverable (for Immediate Round 3 Zero-Mathlib Lean 4 Handoff to Opus 5.6!)
Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/round2_astra/`:
1. `verify_strike17_round2_astra.py` (0-shared-code, exact `Fraction`, 0 bare `assert`s, R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`, `>= 8` planted faults caught).
2. `ASTRA63_STRIKE17_ADVERSARIAL_REPORT.md`: honest PASS/FAIL/TIGHTENED verdict on EVERY claim `HO-1..HO-6`, exact elementary proofs (100% calculus-free, zero-Mathlib Lean 4 blueprint!), and final clean theorem specification list ready for Round 3 Lean 4 formalization.
3. Compact `SUMMARY_STRIKE17_ROUND2.md` (`<= 30L`).
