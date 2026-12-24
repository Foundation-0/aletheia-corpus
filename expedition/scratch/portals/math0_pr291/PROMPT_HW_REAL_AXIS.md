# Frontier Hasse–Weil Strike #3: Real-Axis Reflection, Exact Special-Value Derivative `L'(E, 0)`, Root-Number Sign Law, 4-Fold Zero Symmetry & Bounded-Height Zero Finiteness over `ℚ`

## Environment & Strict Cache Discipline
- Read-only warm build caches (NEVER modify in place!):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/pr291_repo/studies/bsd-further-transfers/hasse-weil/.lake`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/.hw-zeros/`
- Verified peer drafts you may import or mirror (check `.hw-zeros/` and `scratch/portals/math0_pr291/`):
  - `HasseWeilZerosDraft.lean`, `HasseWeilFE.lean` (in `pr291_repo` or `#294`), `HasseWeilParityDraft.lean`.
- Work ONLY in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/HasseWeilRealAxisDraft.lean` and scratch build dir `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/.hw-realaxis/`.
- Use Lean 4.34.1 from the `#291` toolchain with `-DautoImplicit=false -DwarningAsError=true`.
- Stay strictly on the same 1,378 OAI modules from `HasseWeilRat` (NO Weak BSD needed; ellipticity `[E.IsElliptic]` is the ONLY curve hypothesis!).

## Mathematical Targets (All Proved Without `sorry` / `admit` / Custom Axioms)
Building cleanly on `Math0.HasseWeilFE` and `Math0.HasseWeilZeros`, prove in `namespace Math0.HasseWeilRealAxis` for every elliptic curve `E : WeierstrassCurve ℚ` with `[E.IsElliptic]`:

1. **Exact Schwarz Reflection (Conjugate Symmetry) on all of `ℂ`:**
   - `L_conj (s : ℂ) : L E (starRingEnd ℂ s) = starRingEnd ℂ (L E s)`
     *(Hint: on `Re(s) > 3/2`, `E.LSeries` has real Dirichlet coefficients `E.LFunction n : ℝ`, so `E.LSeries (conj s) = conj (E.LSeries s)`; both sides are entire / analytic on connected `ℂ`, so the identity theorem extends conjugate symmetry globally!)*
   - `lambda_conj (s : ℂ) : Lambda (level E) (L E) (starRingEnd ℂ s) = starRingEnd ℂ (Lambda (level E) (L E) s)`
   - **Real-valuedness on `ℝ`:** `L_real_im (t : ℝ) : (L E t).im = 0` and `lambda_real_im (t : ℝ) : (Lambda (level E) (L E) t).im = 0`.
2. **Strict Positivity on `(3/2, ∞)` & Exact Sign Law on `(-∞, 1/2)`:**
   - `L_pos_of_three_halves_lt {t : ℝ} (ht : 3 / 2 < t) : 0 < (L E t).re`
     *(Hint: `L E t` is continuous and real-valued and never zero on `(3/2, ∞)` by `LSeries_ne_zero_of_three_halves_lt`, and as `t → +∞`, `E.LSeries t → 1` (or at `t = 4`, `1/3 ≤ ‖L 4‖` / Euler tail `< 1`, giving `(L E t).re > 0` for large `t`, hence everywhere on connected `(3/2, ∞)` by IVT!).)*
   - `lambda_pos_of_three_halves_lt {t : ℝ} (ht : 3 / 2 < t) : 0 < (Lambda (level E) (L E) t).re`
   - `lambda_real_sign_of_lt_half {t : ℝ} (ht : t < 1 / 2) : 0 < (sign E * Lambda (level E) (L E) t).re`
     *(Immediate from functional equation `Λ(t) = w * Λ(2 - t)` since `2 - t > 3/2` and `w² = 1`!)*
3. **Exact Special-Value Formula at `s = 0` & Analytic Characterization of the Global Root Number `w`:**
   - `deriv_L_zero_eq_LSeries_two : deriv (L E) 0 = sign E * ((level E : ℂ) / (4 * Real.pi ^ 2)) * E.LSeries 2`
     *(From `trivial_zero_deriv E 0`, `Lambda N (L E) 0 = sign E * Lambda N (L E) 2`, `arch N 0 = 1`, `arch N 2 = N / (2π)^2`, `Γ(2) = 1`, and `L E 2 = E.LSeries 2`! Double-check exact normalization of `arch` in `HasseWeilFE` and write the exact identity — zero hand-waving!)*
   - `deriv_L_zero_real_im : (deriv (L E) 0).im = 0`
   - `sign_eq_one_iff_deriv_L_zero_pos : sign E = 1 ↔ 0 < (deriv (L E) 0).re`
   - `sign_eq_neg_one_iff_deriv_L_zero_neg : sign E = -1 ↔ (deriv (L E) 0).re < 0`
   - **Exact Alternating Sign Law at Every Trivial Zero `s = -k`:**
     `trivial_zero_deriv_sign (k : ℕ) : (deriv (L E) (-k)).im = 0 ∧ 0 < (sign E * (-1 : ℂ) ^ k * deriv (L E) (-k)).re`
4. **Exact 4-Fold Zero-Multiplicity Symmetry & Bounded-Height Zero Finiteness:**
   - `analyticOrderAt_lambda_conj (s : ℂ) : analyticOrderAt (Lambda (level E) (L E)) (starRingEnd ℂ s) = analyticOrderAt (Lambda (level E) (L E)) s`
   - `analyticOrderAt_lambda_reflect_conj (s : ℂ) : analyticOrderAt (Lambda (level E) (L E)) (2 - starRingEnd ℂ s) = analyticOrderAt (Lambda (level E) (L E)) s`
   - `finite_zeros_of_abs_im_le (T : ℝ) : Set.Finite {s : ℂ | Lambda (level E) (L E) s = 0 ∧ |s.im| ≤ T}`
     *(From `lambda_zero_mem_critical_strip` confining zeros to compact rectangle `[1/2, 3/2] × [-T, T]` + isolated zeros of non-identically-zero entire `Lambda`!)*
   - `finite_L_zeros_in_strip_of_abs_im_le (T : ℝ) : Set.Finite {s : ℂ | L E s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im| ≤ T}`

## Verification Requirements
1. Compile `HasseWeilRealAxisDraft.lean` with Lean 4.34.1 `-DautoImplicit=false -DwarningAsError=true` (0 warnings, 0 sorries, 0 custom axioms).
2. Run `$HOME/.local/bin/leanchecker -v HasseWeilRealAxisDraft` (RC=0).
3. Run `#print axioms` on ALL headline theorems confirming ONLY `[propext, Classical.choice, Quot.sound]`.
4. Run import audit confirming ONLY the same 1,378 OAI modules from `HasseWeilRat`.

Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_HW_REAL_AXIS.md` listing the exact Lean-checked signatures, `leanchecker -v` status, `#print axioms` result, and import count.
