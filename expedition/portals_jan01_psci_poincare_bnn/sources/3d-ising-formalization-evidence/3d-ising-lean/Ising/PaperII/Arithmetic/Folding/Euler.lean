import Ising.PaperII.MagneticField.Transforms.Main
import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment
import Ising.PaperII.Arithmetic.FoldedAlgebra.Euler
import Ising.PaperII.Pressure.LeeYang.Torus
import Ising.PaperII.Arithmetic.CyclotomicNorms.Definitions

/-!
# Stage P2S, part 4: (eq:euler-degree) in the form of the paper

Paper II, `sections/04-coefficient-reconstruction.tex`, lines 462-500; the exception recorded at the
end of section 3 of the audit of the main text. The library has the equivalent statement that
`(1 - y)ⁿ` divides the coefficient of `sⁿ` in `Q_V/(1 + t)^V` (`exAI_finite_unit`, `exAI_bridge`).
Here the expansion in powers of `y - 1` is written out:

`Q_V(t, y)/(1 + t)^V = 1 + Σ_{r ≥ 1} P_{V,r}(s) (y - 1)^r`, `P_{V,r} ∈ ℚ[s]`, `deg P_{V,r} ≤ r`,

with `s = p (1 - p) = t/(1 + t)²`, `p = t/(1 + t)`, a finite sum, and `P_{V,r}(0) = 0` for `r ≥ 1`.

* `p2S_PV L r ∈ ℤ[s]`: the polynomial `P_{V,r}`; its coefficients are in fact integers.
* `p2S_euler_degree`: (eq:euler-degree) with the degree bound, finiteness and the value at `s = 0`;
  the identity holds at all elements `t`, `y`, `1 + t ≠ 0`, of every field; the instance
  `p2S_euler_degree_ratFunc` is the identity in the field of rational functions `ℚ(y)(t)`.
* `p2S_euler_unique`: the polynomials are determined by the identity.
* `p2S_euler_log`: the consequences for the logarithm (`04`, lines 484-500): the coefficient of
  `(y - 1)^r s^n` in `log(Q_V/(1 + t)^V)` vanishes for `0 ≤ r < n`, and (eq:euler-Cn).

The torus has side `L ≥ 3`, as in the paper.
-/

open Polynomial

open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The polynomial `P_{V,r}(s)` of (eq:euler-degree): the coefficient of `(y - 1)^r` in the Taylor
expansion at `y = 1` of `W_V(s, y)`, where `Q_V(t, y) = (1 + t)^V W_V(t/(1 + t)², y)`
(`W_V = exAH_W L ∈ ℤ[y][s]`). It has integer coefficients. -/
def p2S_PV (L : ℕ) [NeZero L] (r : ℕ) : ℤ[X] :=
  ∑ n ∈ Finset.range (L ^ 3 / 2 + 1), monomial n ((taylor 1 ((exAH_W L).coeff n)).coeff r)

/-- The coefficient of `s^n` in `P_{V,r}` is the coefficient of `(y - 1)^r` in that of `s^n` in
`W_V(s, y)`. -/
theorem p2S_PV_coeff (L : ℕ) [NeZero L] (r n : ℕ) :
    (p2S_PV L r).coeff n = (taylor 1 ((exAH_W L).coeff n)).coeff r := by
  rw [p2S_PV, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt ((exAH_W_spec L).1.trans_lt (by
      rw [Finset.mem_range] at h
      omega)), map_zero, coeff_zero]

/-- If `(1 - y)ⁿ` divides a polynomial in `y`, its coefficient of `(y - 1)^r` vanishes for
`r < n`. -/
theorem p2S_taylor_coeff_of_dvd {R : Type*} [CommRing R] {n : ℕ} {q : R[X]}
    (h : (1 - X : R[X]) ^ n ∣ q) {r : ℕ} (hr : r < n) : (taylor 1 q).coeff r = 0 := by
  obtain ⟨q', rfl⟩ := h
  have h1 : taylor 1 (1 - X : R[X]) = -X := by
    rw [map_sub, taylor_one, taylor_X]
    simp
  rw [taylor_mul, taylor_pow, h1, neg_pow, mul_assoc, mul_comm (X ^ n), ← mul_assoc,
    coeff_mul_X_pow']
  simp [hr.not_ge]

/-- `deg P_{V,r} ≤ r`, for the integer polynomials. -/
theorem p2S_PV_natDegree_le (L : ℕ) [NeZero L] (hL : 3 ≤ L) (r : ℕ) :
    (p2S_PV L r).natDegree ≤ r := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
  have h := (exAI_finite_unit L hL).1 n
  rw [exAI_G_coeff] at h
  rw [p2S_PV_coeff]
  exact p2S_taylor_coeff_of_dvd h hn

/-- `P_{V,0} = 1`. -/
theorem p2S_PV_zero (L : ℕ) [NeZero L] (hL : 3 ≤ L) : p2S_PV L 0 = 1 := by
  have h := eq_C_of_natDegree_le_zero (p2S_PV_natDegree_le L hL 0)
  rw [h, p2S_PV_coeff, (exAH_W_spec L).2.1, taylor_one]
  simp

/-- The expansion of `W_V(s, y)` in powers of `y - 1`, at elements of a field of characteristic
zero. -/
theorem p2S_WF_eval (L : ℕ) [NeZero L] (hL : 3 ≤ L) {F : Type*} [Field F] [CharZero F] (s y : F) :
    (p2E_WF L y).eval s = 1 + ∑ r ∈ Finset.Icc 1 ((Finset.range (L ^ 3 / 2 + 1)).sup
        fun n ↦ ((exAH_W L).coeff n).natDegree),
      aeval s ((p2S_PV L r).map (Int.castRingHom ℚ)) * (y - 1) ^ r := by
  set R := (Finset.range (L ^ 3 / 2 + 1)).sup fun n ↦ ((exAH_W L).coeff n).natDegree with hR
  have hPV : ∀ r : ℕ, aeval s ((p2S_PV L r).map (Int.castRingHom ℚ)) =
      ∑ n ∈ Finset.range (L ^ 3 / 2 + 1),
        (((taylor 1 ((exAH_W L).coeff n)).coeff r : ℤ) : F) * s ^ n := by
    intro r
    rw [p2S_PV, Polynomial.map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_monomial, aeval_monomial]
    simp
  have hy : ∀ n ∈ Finset.range (L ^ 3 / 2 + 1),
      eval₂RingHom (Int.castRingHom F) y ((exAH_W L).coeff n) =
        ∑ r ∈ Finset.range (R + 1),
          (((taylor 1 ((exAH_W L).coeff n)).coeff r : ℤ) : F) * (y - 1) ^ r := by
    intro n hn
    have hd : (taylor 1 ((exAH_W L).coeff n)).natDegree < R + 1 := by
      rw [natDegree_taylor]
      exact Nat.lt_succ_of_le
        (Finset.le_sup (f := fun n ↦ ((exAH_W L).coeff n).natDegree) hn)
    have h1 : (exAH_W L).coeff n = taylor (-1) (taylor 1 ((exAH_W L).coeff n)) := by
      rw [taylor_taylor]
      simp
    conv_lhs => rw [h1]
    rw [coe_eval₂RingHom, taylor_apply, eval₂_comp, eval₂_eq_sum_range' _ hd]
    simp [sub_eq_add_neg]
  have h0 : ∑ r ∈ Finset.range (R + 1),
      aeval s ((p2S_PV L r).map (Int.castRingHom ℚ)) * (y - 1) ^ r =
      1 + ∑ r ∈ Finset.Icc 1 R,
        aeval s ((p2S_PV L r).map (Int.castRingHom ℚ)) * (y - 1) ^ r := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos R), p2S_PV_zero L hL]
    simp [Finset.Ico_add_one_right_eq_Icc]
  rw [← h0, p2E_WF, eval_map, eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le (exAH_W_spec L).1)]
  simp only [hPV, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hy n hn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- **(eq:euler-degree)** (`04`, lines 474-482). Let `L ≥ 3`, `V = L³`. There are polynomials
`P_{V,r} ∈ ℚ[s]`, `r ≥ 1`, with `deg P_{V,r} ≤ r` and `P_{V,r}(0) = 0`, only finitely many of them
nonzero (`P_{V,r} = 0` for `r > R`), such that
`Q_V(t, y)/(1 + t)^V = 1 + Σ_{r ≥ 1} P_{V,r}(s) (y - 1)^r`, where `s = p (1 - p)` with
`p = t/(1 + t)`. The identity is stated at all elements `t`, `y` of every field `F` of
characteristic zero with `1 + t ≠ 0`; in particular it holds for indeterminates `t`, `y`
(`p2S_euler_degree_ratFunc`). `P_{V,r}` is the image of `p2S_PV L r ∈ ℤ[s]`. -/
theorem p2S_euler_degree (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (∀ r : ℕ, ((p2S_PV L r).map (Int.castRingHom ℚ)).natDegree ≤ r) ∧
    (∀ r : ℕ, 1 ≤ r → ((p2S_PV L r).map (Int.castRingHom ℚ)).eval 0 = 0) ∧
    ∃ R : ℕ, (∀ r : ℕ, R < r → p2S_PV L r = 0) ∧
      ∀ (F : Type*) [Field F] [CharZero F] (t y p s : F), 1 + t ≠ 0 →
        p = t / (1 + t) → s = p * (1 - p) →
        (p2E_QF L y).eval t / (1 + t) ^ (L ^ 3) =
          1 + ∑ r ∈ Finset.Icc 1 R,
            aeval s ((p2S_PV L r).map (Int.castRingHom ℚ)) * (y - 1) ^ r := by
  refine ⟨fun r ↦ ?_, fun r hr ↦ ?_, (Finset.range (L ^ 3 / 2 + 1)).sup
    fun n ↦ ((exAH_W L).coeff n).natDegree, fun r hr ↦ ?_, ?_⟩
  · exact natDegree_map_le.trans (p2S_PV_natDegree_le L hL r)
  · have hr0 : r ≠ 0 := by omega
    rw [← coeff_zero_eq_eval_zero, coeff_map, p2S_PV_coeff, (exAH_W_spec L).2.1, taylor_one,
      coeff_C]
    simp [hr0]
  · ext n
    rw [p2S_PV_coeff, coeff_zero]
    rcases lt_or_ge (L ^ 3 / 2) n with hn | hn
    · rw [coeff_eq_zero_of_natDegree_lt ((exAH_W_spec L).1.trans_lt hn), map_zero, coeff_zero]
    · refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_taylor]
      exact (Finset.le_sup (f := fun n ↦ ((exAH_W L).coeff n).natDegree)
        (Finset.mem_range.2 (by omega))).trans_lt hr
  · intro F _ _ t y p s ht hp hs
    have hs' : s = t / (1 + t) ^ 2 := by
      rw [hs, hp]
      field_simp
      ring
    rw [p2E_QF_eq_W L y t ht, mul_div_cancel_left₀ _ (pow_ne_zero _ ht), ← hs', p2S_WF_eval L hL]

/-- (eq:euler-degree) in the field `ℚ(y)(t)` of rational functions in the two indeterminates `t`,
`y`, with `s = t/(1 + t)²`. -/
theorem p2S_euler_degree_ratFunc (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    ∃ R : ℕ, (∀ r : ℕ, R < r → p2S_PV L r = 0) ∧
      algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2C_QE L) / (1 + RatFunc.X) ^ (L ^ 3) =
        1 + ∑ r ∈ Finset.Icc 1 R,
          aeval (RatFunc.X / (1 + RatFunc.X) ^ 2 : RatFunc (RatFunc ℚ))
            ((p2S_PV L r).map (Int.castRingHom ℚ)) *
            (RatFunc.C (RatFunc.X : RatFunc ℚ) - 1) ^ r := by
  obtain ⟨-, -, R, hR, h⟩ := p2S_euler_degree L hL
  refine ⟨R, hR, ?_⟩
  have h1 := p2B_one_add_X_ne_zero (RatFunc ℚ)
  have h2 := h (RatFunc (RatFunc ℚ)) RatFunc.X (RatFunc.C (RatFunc.X : RatFunc ℚ)) _ _ h1 rfl rfl
  have h3 : (RatFunc.X / (1 + RatFunc.X) * (1 - RatFunc.X / (1 + RatFunc.X)) :
      RatFunc (RatFunc ℚ)) = RatFunc.X / (1 + RatFunc.X) ^ 2 := by
    field_simp
    ring
  rw [h3] at h2
  rw [← h2]
  congr 1
  rw [p2E_QF, p2C_QE, ← RatFunc.aeval_X_left_eq_algebraMap, aeval_def, eval₂_map, eval_map]
  congr 1
  refine Polynomial.ringHom_ext (fun n ↦ ?_) ?_
  · simp
  · rw [RingHom.comp_apply, p2C_iota_eq, Polynomial.map_X, p2C_iotaQ_X, RatFunc.algebraMap_eq_C]
    simp

/-- The polynomials `P_{V,r}` are determined by (eq:euler-degree): any finite expansion in powers
of `y - 1` with coefficients in `ℚ[s]`, valid for all real `t > 0` and all real `y`, has the
coefficients `P_{V,r}`. -/
theorem p2S_euler_unique (L : ℕ) [NeZero L] (hL : 3 ≤ L) (R : ℕ) (P : ℕ → ℚ[X])
    (hP : ∀ t y : ℝ, 0 < t → (p2E_QF L y).eval t / (1 + t) ^ (L ^ 3) =
      1 + ∑ r ∈ Finset.Icc 1 R, aeval (t / (1 + t) ^ 2) (P r) * (y - 1) ^ r) (r : ℕ)
    (hr : 1 ≤ r) (hrR : r ≤ R) : P r = (p2S_PV L r).map (Int.castRingHom ℚ) := by
  obtain ⟨-, -, R', hR', h⟩ := p2S_euler_degree L hL
  have hval : ∀ t : ℝ, 0 < t → aeval (t / (1 + t) ^ 2) (P r) =
      aeval (t / (1 + t) ^ 2) ((p2S_PV L r).map (Int.castRingHom ℚ)) := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by positivity
    have hs : t / (1 + t) * (1 - t / (1 + t)) = t / (1 + t) ^ 2 := by
      field_simp
      ring
    have e1 : (1 + ∑ r ∈ Finset.Icc 1 R, C (aeval (t / (1 + t) ^ 2) (P r)) * X ^ r : ℝ[X]) =
        1 + ∑ r ∈ Finset.Icc 1 R', C (aeval (t / (1 + t) ^ 2)
          ((p2S_PV L r).map (Int.castRingHom ℚ))) * X ^ r := by
      refine Polynomial.funext fun x ↦ ?_
      have h1 := hP t (x + 1) ht
      have h2 := h ℝ t (x + 1) _ _ ht1 rfl rfl
      rw [hs] at h2
      rw [h2, add_sub_cancel_right] at h1
      simp only [eval_add, eval_one, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact h1.symm
    have e2 := congrArg (fun q : ℝ[X] ↦ q.coeff r) e1
    simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
      mul_zero] at e2
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq] at e2
    simp only [Finset.mem_Icc, hr, hrR, and_self, true_and, ↓reduceIte] at e2
    rw [add_left_cancel e2]
    split_ifs with h3
    · rfl
    · rw [hR' r (not_le.1 h3), Polynomial.map_zero, map_zero]
  have hinj : Function.Injective (algebraMap ℚ ℝ) := (algebraMap ℚ ℝ).injective
  refine map_injective _ hinj (eq_of_infinite_eval_eq _ _
    ((Set.Ioo_infinite (show (0 : ℝ) < 1 / 4 by norm_num)).mono fun s hs ↦ ?_))
  have hu : 0 < Real.sqrt (1 - 4 * s) := Real.sqrt_pos.2 (by linarith [hs.2])
  have hu1 : Real.sqrt (1 - 4 * s) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith [hs.1]
  have hsq := Real.sq_sqrt (show 0 ≤ 1 - 4 * s by linarith [hs.2])
  set u := Real.sqrt (1 - 4 * s) with hudef
  have ht : 0 < (1 - u) / (1 + u) := div_pos (by linarith) (by linarith)
  have hst : (1 - u) / (1 + u) / (1 + (1 - u) / (1 + u)) ^ 2 = s := by
    have h4 : 1 + u ≠ 0 := by positivity
    field_simp
    linear_combination (-1 : ℝ) * hsq
  have h5 := hval _ ht
  rw [hst] at h5
  simpa only [Set.mem_ofPred_eq, eval_map_algebraMap] using h5

/-- The formal logarithm commutes with the substitution `s ↦ a s` of a multiple of the variable. -/
theorem p2S_logOf_rescale {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) {f : A⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.logOf (PowerSeries.rescale a f) =
      PowerSeries.rescale a (PowerSeries.logOf f) := by
  have hd : ∀ g : A⟦X⟧, d⁄dX (PowerSeries.rescale a g) =
      PowerSeries.C a * PowerSeries.rescale a (d⁄dX g) := by
    intro g
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_derivative]
    ring
  have hc : ∀ g : A⟦X⟧, PowerSeries.constantCoeff (PowerSeries.rescale a g) =
      PowerSeries.constantCoeff g := by
    intro g
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  symm
  refine p2C_logOf_unique (by rw [hc, hf]) (by rw [hc, PowerSeries.constantCoeff_logOf hf]) ?_
  rw [hd, hd, mul_assoc, ← map_mul, p2C_logOf_deriv hf]

/-- **`04`, lines 484-500.** In the formal logarithm of (eq:euler-degree), a power series in `s`
with coefficients in `ℚ[y]`:
1. the coefficient of `(y - 1)^r s^n` vanishes for `0 ≤ r < n`;
2. equivalently `(1 - y)ⁿ` divides the coefficient of `sⁿ` in `ℚ[y]`;
3. (eq:euler-Cn) for `n ≥ 1` and `L > 2n` (already `L ≥ 2n`),
   `-(n/V) [sⁿ] log(Q_V(t, y)/(1 + t)^V) = (1 - y)ⁿ B_{V,n}(y) = C_n(y)`.
The series `Q_V/(1 + t)^V` in `s` is the library's `exAI_Gser L` (`exAI_Gser_mul`). -/
theorem p2S_euler_log (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (∀ n r : ℕ, r < n →
      (taylor 1 (PowerSeries.coeff n (PowerSeries.logOf (exAI_Gser L)))).coeff r = 0) ∧
    (∀ n : ℕ, (1 - X : ℚ[X]) ^ n ∣ PowerSeries.coeff n (PowerSeries.logOf (exAI_Gser L))) ∧
    ∀ n : ℕ, 1 ≤ n → 2 * n ≤ L →
      -(((n : ℚ) / (L : ℚ) ^ 3) • PowerSeries.coeff n (PowerSeries.logOf (exAI_Gser L))) =
          (exAE_C n).map (Int.castRingHom ℚ) ∧
        (1 - RatFunc.X : RatFunc ℚ) ^ n * p2C_BV L n = p2C_iota (exAE_C n) := by
  have hdvd : ∀ n : ℕ,
      (1 - X : ℚ[X]) ^ n ∣ PowerSeries.coeff n (PowerSeries.logOf (exAI_Gser L)) := by
    intro n
    have h1 := (exAI_finite_unit L hL).2.1
    set Gh : (ℚ[X])⟦X⟧ := (exAI_Ghat L).map (mapRingHom (Int.castRingHom ℚ)) with hGh
    have hc : PowerSeries.constantCoeff Gh = 1 := by
      rw [hGh, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h1.1, map_one]
    have h2 : exAI_Gser L = PowerSeries.rescale (1 - X : ℚ[X]) Gh := by
      ext1 k
      rw [exAI_Gser, h1.2, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
        PowerSeries.coeff_rescale, hGh, PowerSeries.coeff_map, map_mul, map_pow]
      simp
    rw [h2, p2S_logOf_rescale _ hc, PowerSeries.coeff_rescale]
    exact dvd_mul_right _ _
  refine ⟨fun n r hr ↦ ?_, hdvd, fun n hn hnL ↦ ⟨?_, ?_⟩⟩
  · exact p2S_taylor_coeff_of_dvd (hdvd n) hr
  · rw [← exAI_DL_coeff_stable L n hn hnL, exAI_DL]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [map_neg, PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, ← PowerSeries.logOf_eq, div_eq_inv_mul, mul_smul]
    congr 2
    rw [Algebra.smul_def, mul_comm]
    congr 1
    simp
  · rw [p2C_BV_stable L n hn hnL, (exAE_height_divisibility n hn).1, map_mul, map_pow, map_sub,
      map_one, p2C_iota_eq X, Polynomial.map_X, p2C_iotaQ_X]

end

end Ising3D
