import Ising.PaperII.Pressure.Uniqueness.Torus
import Ising.PaperII.Arithmetic.Folding.Clauses
import Ising.PaperII.Arithmetic.Folding.Euler
import Ising.PaperII.Arithmetic.Folding.Fold
import Ising.PaperII.Arithmetic.Folding.Kummer
import Ising.PaperII.Supplements.Appendices.FurtherIdentities
import Ising.PaperII.Supplements.Sections.ClausesA
import Ising.PaperII.Supplements.Sections.ClausesC
import Ising.PaperII.Supplements.Sections.ClausesD

set_option autoImplicit false

/-!
# Paper II: clauses of section 4 found by reading every sentence

Statements and proofs by the independent auditor of 2026-12-16, who compared every clause of the
paper with the library. Each docstring names the passage.
-/

open Filter Topology Polynomial
open scoped PowerSeries

namespace Ising3D

/-- (Section 4, l.63-64, S4.06) "The value of `ξ₀` varies with the temperature" -/
theorem p2Y_endpoint_varies : StrictMono exAE_d ∧ ∀ y y' :
    ℝ, (1 - y) / 4 = (1 - y') / 4 ↔ y = y' := by
  refine ⟨fun a b hab ↦ ?_, fun y y' ↦ by constructor <;> intro h <;> linarith⟩
  have : Real.exp (-4 * b) < Real.exp (-4 * a) := Real.exp_lt_exp.2 (by linarith)
  simp only [exAE_d, exAE_y]
  linarith

/-- (Section 4, l.126-128, S4.13) "By (eq:magnetic-derivation), `∂_ξ` is a nonzero rational multiple
of `∂_t`" -/
theorem p2Y_dxi_multiple {K : Type*} [Field K] (c : K) (hc : c ≠ 0) :
    ∃ r : RatFunc K, r ≠ 0 ∧ ∀ f : RatFunc K, p2B_dxi c f = r * p2B_dt K f := by
  refine ⟨(1 + RatFunc.X) ^ 3 / (RatFunc.C c * (1 - RatFunc.X)), div_ne_zero
    (pow_ne_zero _ (p2B_one_add_X_ne_zero K)) (mul_ne_zero ?_ (p2B_one_sub_X_ne_zero K)),
    fun f ↦ rfl⟩
  simpa using hc

/-- (Section 4, l.144-146, S4.14) "To expand it at `ξ = 0` we choose the branch with `u(0) = 1`,
which corresponds to `t = 0`": there is exactly one power series `U` with `U(0) = 1` and `U² = 1
- 4ξ/(1-y)`; it is `(1-t)/(1+t)` at the solution `t(ξ)`, `t(0) = 0`, of `ξ = (1-y)t/(1+t)²`; the
only other branch is `-U` ("The other branch gives the same quotient" is `p2E_ratio_invariant`).
-/
theorem p2Y_branch_unique {F : Type*} [Field F] [CharZero F] (y : F) (hy : 1 - y ≠ 0) :
    (∃! U : F⟦X⟧, PowerSeries.constantCoeff U = 1 ∧
      U ^ 2 = 1 - PowerSeries.C (4 / (1 - y)) * PowerSeries.X) ∧
    (∀ T : F⟦X⟧, PowerSeries.constantCoeff T = 0 →
      PowerSeries.C (1 - y) * T = PowerSeries.X * (1 + T) ^ 2 →
      PowerSeries.constantCoeff ((1 - T) * PowerSeries.invOfUnit (1 + T) 1) = 1 ∧
        ((1 - T) * PowerSeries.invOfUnit (1 + T) 1) ^ 2 =
          1 - PowerSeries.C (4 / (1 - y)) * PowerSeries.X) ∧
    ∀ U U' : F⟦X⟧, U ^ 2 = 1 - PowerSeries.C (4 / (1 - y)) * PowerSeries.X →
      U' ^ 2 = 1 - PowerSeries.C (4 / (1 - y)) * PowerSeries.X → U' = U ∨ U' = -U := by
  have h2 : ∀ T : F⟦X⟧, PowerSeries.constantCoeff T = 0 →
      PowerSeries.C (1 - y) * T = PowerSeries.X * (1 + T) ^ 2 →
      PowerSeries.constantCoeff ((1 - T) * PowerSeries.invOfUnit (1 + T) 1) = 1 ∧
        ((1 - T) * PowerSeries.invOfUnit (1 + T) 1) ^ 2 =
          1 - PowerSeries.C (4 / (1 - y)) * PowerSeries.X := by
    intro T hT h
    have hinv : (1 + T) * PowerSeries.invOfUnit (1 + T) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ _ (by simp [hT])
    refine ⟨by rw [map_mul, PowerSeries.constantCoeff_invOfUnit]; simp [hT], ?_⟩
    have hc : PowerSeries.C (4 / (1 - y)) * PowerSeries.C (1 - y) = (4 : F⟦X⟧) := by
      rw [← map_mul, div_mul_cancel₀ _ hy]
      rfl
    set I := PowerSeries.invOfUnit (1 + T) 1
    have h3 : (1 - T) ^ 2 = (1 + T) ^ 2 * (1 - PowerSeries.C (4 / (1 - y)) * PowerSeries.X) := by
      linear_combination T * hc - PowerSeries.C (4 / (1 - y)) * h
    have h4 : (1 + T) ^ 2 * I ^ 2 = 1 := by rw [← mul_pow, hinv, one_pow]
    rw [mul_pow, h3]
    linear_combination (1 - PowerSeries.C (4 / (1 - y)) * PowerSeries.X) * h4
  have h3 : ∀ U U' : F⟦X⟧, U ^ 2 = 1 - PowerSeries.C (4 / (1 - y)) * PowerSeries.X →
      U' ^ 2 = 1 - PowerSeries.C (4 / (1 - y)) * PowerSeries.X → U' = U ∨ U' = -U :=
    fun U U' h h' ↦ sq_eq_sq_iff_eq_or_eq_neg.1 (h'.trans h.symm)
  refine ⟨?_, h2, h3⟩
  obtain ⟨h4, h5⟩ := h2 (p2D_tinv (1 - y)) (p2D_tinv_constantCoeff _) (p2D_tinv_eq _ hy)
  refine ⟨_, ⟨h4, h5⟩, fun U ⟨hU0, hU⟩ ↦ ?_⟩
  rcases h3 _ U h5 hU with h | h
  · exact h
  · exfalso
    rw [h, map_neg, h4] at hU0
    norm_num at hU0

/-- (Section 4, l.294-297, S4.29) "All three series have zero constant term": the series in `t` of
`-2V 𝓕_V(ξ, y) = 2 log Q_V(t, y) - 2V log(1 + t)`. -/
theorem p2Y_zero_constant_terms (L : ℕ) [NeZero L] :
    PowerSeries.constantCoeff ((p2C_FV L).subst p2C_xiE : (RatFunc ℚ)⟦X⟧) = 0 ∧
      PowerSeries.constantCoeff
        (PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) = 0 ∧
      PowerSeries.constantCoeff (PowerSeries.log (RatFunc ℚ)) = 0 := by
  have h1 : PowerSeries.constantCoeff
      (PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) = 0 := by
    rw [p2B_log_eq _ (p2C_QE_coeff_zero L), ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk]
    simp
  have h2 : PowerSeries.constantCoeff (PowerSeries.log (RatFunc ℚ)) = 0 := by
    simp
  refine ⟨?_, h1, h2⟩
  have h3 := congrArg PowerSeries.constantCoeff (p2C_fold_log L)
  rw [map_sub, h2, PowerSeries.constantCoeff_smul, h1, smul_zero, zero_sub, eq_comm,
    neg_eq_zero] at h3
  exact h3

/-- (Section 4, l.346-353, S4.36) the chain in `A_V`: `(1-y)^n α^n = Z^{-n}(1+Z)^{2n} = Σ_{m=-n}^{n}
binom(2n, n+m) Z^m` `= binom(2n, n) + Σ_{m=1}^n binom(2n, n+m)(Z^m + Z^{-m})`. -/
theorem p2Y_alpha_power_chain (L : ℕ) [NeZero L] (n : ℕ) :
    (1 - RatFunc.X : RatFunc ℚ) ^ n • p2C_alpha L ^ n = p2C_Zinv L ^ n * (1 + p2C_Z L) ^ (2 * n) ∧
    p2C_Zinv L ^ n * (1 + p2C_Z L) ^ (2 * n) = ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      ((2 * n).choose (n + m).toNat : p2C_A L) *
        (((p2C_Z_invertible L).2.1.unit ^ m : (p2C_A L)ˣ) : p2C_A L) ∧
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n, ((2 * n).choose (n + m).toNat : p2C_A L) *
        (((p2C_Z_invertible L).2.1.unit ^ m : (p2C_A L)ˣ) : p2C_A L) =
      ((2 * n).choose n : p2C_A L) + ∑ m ∈ Finset.Icc 1 n,
        ((2 * n).choose (n + m) : p2C_A L) * (p2C_Z L ^ m + p2C_Zinv L ^ m) := by
  have hZ : p2C_Z L * p2C_Zinv L = 1 := (p2C_Z_invertible L).2.2.1
  have hZ' : p2C_Zinv L * p2C_Z L = 1 := by rw [mul_comm]; exact hZ
  have h1 : (1 - RatFunc.X : RatFunc ℚ) ^ n • p2C_alpha L ^ n =
      p2C_Zinv L ^ n * (1 + p2C_Z L) ^ (2 * n) := by
    rw [← _root_.smul_pow, (p2C_alpha_spec L).2, mul_pow, pow_mul]
  set u : (p2C_A L)ˣ := (p2C_Z_invertible L).2.1.unit with hu
  have hu1 : (u : p2C_A L) = p2C_Z L := rfl
  have hu2 : ((u⁻¹ : (p2C_A L)ˣ) : p2C_A L) = p2C_Zinv L :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hu1, hZ])
  have h2 : p2C_Zinv L ^ n * (1 + p2C_Z L) ^ (2 * n) = ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      ((2 * n).choose (n + m).toNat : p2C_A L) * ((u ^ m : (p2C_A L)ˣ) : p2C_A L) := by
    rw [add_comm, add_pow, Finset.mul_sum]
    refine Finset.sum_bij' (fun k _ ↦ (k : ℤ) - n) (fun m _ ↦ (n + m).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro k _
      simp
    · intro m hm
      rw [Finset.mem_Icc] at hm
      omega
    · intro k _
      rw [show (n : ℤ) + ((k : ℤ) - n) = k by ring, Int.toNat_natCast, one_pow, mul_one,
        zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, hu1,
        ← inv_pow, Units.val_pow_eq_pow_val, hu2]
      ring
  refine ⟨h1, h2, ?_⟩
  rw [← h2, ← h1, ← _root_.smul_pow, (p2C_alpha_spec L).1, p2C_binomial_fold _ _ hZ,
    Nat.centralBinom_eq_two_mul_choose]

/-- (Section 4, l.358-362, S4.36) the middle member of (eq:trace-to-torus): `(1-y)^n/(2V)
Tr_{A_V/E}(α^n) = (1/2V) Σ_j r_j^{-n}(1+r_j)^{2n}` over a splitting field. -/
theorem p2Y_trace_roots_middle (L : ℕ) [NeZero L] {F : Type*} [Field F] [Algebra (RatFunc ℚ) F]
    (hF : ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits) (n : ℕ) :
    algebraMap (RatFunc ℚ) F ((1 - RatFunc.X : RatFunc ℚ) ^ n / (2 * (L : RatFunc ℚ) ^ 3) *
        Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ n)) =
      1 / (2 * (L : F) ^ 3) *
        ((p2C_roots L F).map fun r ↦ r⁻¹ ^ n * (1 + r) ^ (2 * n)).sum := by
  have hc : algebraMap (RatFunc ℚ) F (1 - RatFunc.X) ≠ 0 :=
    (_root_.map_ne_zero _).2 p2C_one_sub_y_ne_zero
  rw [map_mul, (p2C_BV_roots L F hF n).1, map_div₀, map_mul, map_pow, map_pow, map_natCast,
    map_ofNat, div_mul_eq_mul_div, ← Multiset.sum_map_mul_left, div_mul_eq_mul_div, one_mul]
  congr 2
  refine Multiset.map_congr rfl fun r hr ↦ ?_
  have hr0 : r ≠ 0 := p2C_roots_ne_zero L F r hr
  rw [p2C_alphaRoot, pow_mul, ← mul_pow, ← mul_pow]
  congr 1
  field_simp
  ring

/-- (Section 4, l.412-414, 502-503, S4.40, S4.50) "the leading coefficient of the divisor is `1` or
`-1`"; "The leading coefficient of `(1-y)^n` is `(-1)^n`" -/
theorem p2Y_leading_coefficient (n : ℕ) : ((1 - X : ℤ[X]) ^ n).leadingCoeff = (-1) ^ n ∧
    ((1 - X : ℤ[X]) ^ n).natDegree = n ∧ (((-1 : ℤ) ^ n = 1) ∨ (-1 : ℤ) ^ n = -1) := by
  have h1 : (1 - X : ℤ[X]) = -(X - C 1) := by simp
  refine ⟨?_, ?_, neg_one_pow_eq_or ℤ n⟩
  · rw [leadingCoeff_pow, h1, leadingCoeff_neg, leadingCoeff_X_sub_C]
  · rw [natDegree_pow, h1, natDegree_neg, natDegree_X_sub_C, mul_one]

/-- The Taylor coefficient of order `r` at `y = 1` of `Q_V(t, y)` is
`(1 + t)^V P_{V,r}(t/(1 + t)²)`. -/
theorem p2Y_aux_taylor (L : ℕ) [NeZero L] (r : ℕ) :
    p2C_taylorY r (exAH_Q L) = exAH_recSum (L ^ 3) (p2S_PV L r) := by
  ext k
  rw [p2C_taylorY_coeff]
  conv_lhs => rw [(exAH_main_J100 L).1.2.2]
  rw [exAH_recSum, finsetSum_coeff, map_sum, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ((X : (ℤ[X])[X]) ^ j * (1 + X) ^ (L ^ 3 - 2 * j)).coeff k =
      C ((X ^ j * (1 + X) ^ (L ^ 3 - 2 * j) : ℤ[X]).coeff k) := by
    rw [← coeff_map]
    simp
  rw [mul_assoc, coeff_C_mul, h1, mul_assoc, coeff_C_mul, p2S_PV_coeff, taylor_mul, taylor_C,
    coeff_mul_C]

/-- (Section 4, l.465-476, S4.46-47) "after division by `(1+t)^V`, the derivative ... is a
polynomial in `p` of degree at most `2r`. ... Spin reversal replaces `p` by `1-p` and leaves the
quotient unchanged. Each Taylor coefficient is therefore even in `1-2p`. Since `(1-2p)² = 1-4s`,
where `s = p(1-p)`" -/
theorem p2Y_taylor_even (L : ℕ) [NeZero L] (hL : 3 ≤ L) (r : ℕ) :
    (∀ {F : Type*} [Field F] (t : F), t ≠ 0 → 1 + t ≠ 0 →
      t⁻¹ / (1 + t⁻¹) = 1 - t / (1 + t) ∧
        (1 - 2 * (t / (1 + t))) ^ 2 = 1 - 4 * (t / (1 + t) * (1 - t / (1 + t)))) ∧
    ∃ P E : ℚ[X], P.natDegree ≤ 2 * r ∧ P.comp (1 - X) = P ∧ P = E.comp ((1 - 2 * X) ^ 2) ∧
      ∀ {F : Type*} [Field F] [CharZero F] (t : F), 1 + t ≠ 0 →
        aeval t (p2C_taylorY r (exAH_Q L)) / (1 + t) ^ (L ^ 3) = aeval (t / (1 + t)) P := by
  constructor
  · intro F _ t ht ht1
    have h2 : 1 + t⁻¹ ≠ 0 := by
      intro h
      apply ht1
      have := congrArg (t * ·) h
      simp only [mul_add, mul_one, mul_inv_cancel₀ ht, mul_zero] at this
      rw [add_comm]
      exact this
    have h3 : t + 1 ≠ 0 := by rwa [add_comm]
    constructor
    · field_simp
      ring
    · ring
  set R : ℚ[X] := (p2S_PV L r).map (Int.castRingHom ℚ) with hR
  have hRdeg : R.natDegree ≤ r := natDegree_map_le.trans (p2S_PV_natDegree_le L hL r)
  refine ⟨R.comp (X * (1 - X)), R.comp (C (1 / 4) * (1 - X)), ?_, ?_, ?_, ?_⟩
  · refine natDegree_comp_le.trans ?_
    have h1 : (X * (1 - X) : ℚ[X]).natDegree ≤ 2 := by compute_degree
    calc R.natDegree * (X * (1 - X) : ℚ[X]).natDegree ≤ r * 2 := Nat.mul_le_mul hRdeg h1
      _ = 2 * r := mul_comm _ _
  · rw [comp_assoc]
    congr 1
    simp only [mul_comp, sub_comp, one_comp, X_comp]
    ring
  · rw [comp_assoc]
    congr 1
    simp only [mul_comp, sub_comp, one_comp, X_comp, C_comp]
    have h4 : (C (1 / 4) : ℚ[X]) * 4 = 1 := by
      rw [show (4 : ℚ[X]) = C 4 from rfl, ← C_mul]
      norm_num
    linear_combination (-(X - X ^ 2) : ℚ[X]) * h4
  · intro F _ _ t ht1
    have hdeg : (p2S_PV L r).natDegree ≤ L ^ 3 / 2 := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
      rw [p2S_PV_coeff, coeff_eq_zero_of_natDegree_lt ((exAH_main_J100 L).1.1.trans_lt hn)]
      simp
    have h1 : aeval t (p2C_taylorY r (exAH_Q L)) =
        (1 + t) ^ (L ^ 3) * aeval (t / (1 + t) ^ 2) (p2S_PV L r) := by
      have h2 := p2E_recSum_eval (L ^ 3) ((p2S_PV L r).map (Int.castRingHom F))
        (natDegree_map_le.trans hdeg) t ht1
      have h3 : ∀ (x : F) (W : ℤ[X]), aeval x W = (W.map (Int.castRingHom F)).eval x :=
        fun x W ↦ by rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]
      rw [h3, h3, ← h2, p2Y_aux_taylor]
      congr 1
      simp [exAH_recSum, Polynomial.map_sum]
    rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero _ ht1), aeval_comp]
    simp only [map_mul, map_sub, map_one, aeval_X]
    have h4 : t / (1 + t) ^ 2 = t / (1 + t) * (1 - t / (1 + t)) := by
      field_simp
      ring
    rw [h4]
    exact (aeval_map_algebraMap ℚ _ (p2S_PV L r)).symm

end Ising3D
