import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument

open Polynomial IntermediateField

noncomputable section

namespace HeightsAndIsogenyEstimateStep

theorem boundLog_aux : BoundLog := by
  intro N hN
  have hx : (0 : ℝ) < 6 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

theorem absLogHeight_nonneg₂ {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ hgt x := by
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_rfl

theorem exists_leg {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (E : WeierstrassCurve F)
    [E.IsElliptic] : ∃ (l : F) (Cv : WeierstrassCurve.VariableChange F), Cv • E = Leg l := by
  have hd3 : (X ^ 3 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4) * X ^ 2 +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2) * X +
      Polynomial.C ((E.a₃ ^ 2 + 4 * E.a₆) / 4) : F[X]).degree = 3 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root _ (by rw [hd3]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he1
  have hd2 : (X ^ 2 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4 + e1) * X +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2 + (E.a₁ ^ 2 + 4 * E.a₂) / 4 * e1 + e1 ^ 2) :
      F[X]).degree = 2 := by compute_degree!
  obtain ⟨e2, he2⟩ := IsAlgClosed.exists_root _ (by rw [hd2]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he2
  obtain ⟨e3, he3⟩ : ∃ e3 : F, e3 = -((E.a₁ ^ 2 + 4 * E.a₂) / 4) - e1 - e2 := ⟨_, rfl⟩
  have ha2 : E.a₂ = -(e1 + e2 + e3) - E.a₁ ^ 2 / 4 := by rw [he3]; ring
  have ha4 : E.a₄ = (e1 * e2 + e1 * e3 + e2 * e3) - E.a₁ * E.a₃ / 2 := by
    rw [he3]; linear_combination he2
  have ha6 : E.a₆ = -(e1 * e2 * e3) - E.a₃ ^ 2 / 4 := by
    rw [he3]; linear_combination he1 - e1 * he2
  have hΔ : E.Δ = 16 * ((e1 - e2) * (e1 - e3) * (e2 - e3)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha2, ha4, ha6]
    ring
  have hΔ0 : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have h12 : e2 - e1 ≠ 0 := by
    intro h
    apply hΔ0
    rw [hΔ, show e1 - e2 = -(e2 - e1) by ring, h]
    ring
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e2 - e1) (by norm_num : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h12
    rw [← hu]
    ring
  have he2' : e2 = u ^ 2 + e1 := by rw [hu]; ring
  subst he2'
  refine ⟨(e3 - e1) / u ^ 2, ⟨Units.mk0 u hu0, e1, -E.a₁ / 2, -(E.a₃ + e1 * E.a₁) / 2⟩, ?_⟩
  ext
  · simp only [WeierstrassCurve.variableChange_a₁, Leg]
    ring
  · simp only [WeierstrassCurve.variableChange_a₂, Leg, a2, Units.val_inv_eq_inv_val,
      Units.val_mk0, ha2]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₃, Leg]
    ring
  · simp only [WeierstrassCurve.variableChange_a₄, Leg, Units.val_inv_eq_inv_val,
      Units.val_mk0, ha2, ha4]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₆, Leg, Units.val_inv_eq_inv_val,
      Units.val_mk0, ha2, ha4, ha6]
    field_simp
    ring

theorem step_arith (d N : ℕ) (hl hj : ℝ) (hd : 1 ≤ d) (hj0 : 0 ≤ hj) (h1 : hl ≤ hj + 10)
    (hN : N ≤ isogenyEstimateParam d hl N ^ 90) :
    (N : ℝ) ≤ 10 ^ 1800 * ((d : ℝ) * (1 + hj)) ^ (180 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set X : ℝ := (d : ℝ) * (1 + hj) with hXdef
  have hdX : (d : ℝ) ≤ X := by rw [hXdef]; nlinarith
  have hX : 1 ≤ X := le_trans hd' hdX
  rw [show (180 : ℝ) = ((180 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp; positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 180) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hN1 (by norm_num)
  have hpow180 : u ^ 180 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hlog : Real.log (6 * (N : ℝ)) ≤ 1080 * u := by
    have hx : (0 : ℝ) < 6 * (N : ℝ) := by linarith
    have a1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
    rw [Real.log_rpow hx, Real.mul_rpow (by norm_num) (by linarith)] at a1
    have a2 : (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ 6 := by
      calc (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ (6 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have a3 : (6 : ℝ) ^ ((1 : ℝ) / 180) * u ≤ 6 * u := by nlinarith
    linarith
  set A : ℝ := 36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ))) with hA
  have hXu : 1 ≤ X * u := by nlinarith
  have hAle : A ≤ 1011960000 * (X * u) := by
    have b1 : 3 * hl + 26 * Real.log (6 * (N : ℝ)) ≤ 30 * (1 + hj) + 28080 * u := by linarith
    have b2 : A ≤ 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) := by
      rw [hA]; exact mul_le_mul_of_nonneg_left b1 (by positivity)
    have b3 : (d : ℝ) * u ≤ X * u := by nlinarith
    have b4 : X ≤ X * u := by nlinarith
    have b5 : 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) = 1080000 * X + 1010880000 * ((d : ℝ) * u) := by
      rw [hXdef]; ring
    linarith
  have hell : ((isogenyEstimateParam d hl N : ℕ) : ℝ) ≤ 10 ^ 10 * (X * u) := by
    have : ((isogenyEstimateParam d hl N : ℕ) : ℝ) ≤ max A 0 + 1 := by
      unfold isogenyEstimateParam
      rcases le_total 0 A with h0 | h0
      · rw [max_eq_left h0]; exact (Nat.ceil_lt_add_one h0).le
      · rw [max_eq_right h0, Nat.ceil_eq_zero.mpr h0]; simp
    have c1 : max A 0 ≤ 1011960000 * (X * u) := max_le hAle (by positivity)
    nlinarith
  have hNr : (N : ℝ) ≤ ((isogenyEstimateParam d hl N : ℕ) : ℝ) ^ 90 := by exact_mod_cast hN
  have h2 : u ^ 180 ≤ (10 ^ 10 * (X * u)) ^ 90 := by
    rw [hpow180]; exact le_trans hNr (pow_le_pow_left₀ (by positivity) hell 90)
  have h3 : u ^ 90 ≤ (10 ^ 10 * X) ^ 90 := by
    have e1 : u ^ 180 = u ^ 90 * u ^ 90 := by ring
    have e2 : (10 ^ 10 * (X * u)) ^ 90 = (10 ^ 10 * X) ^ 90 * u ^ 90 := by ring
    rw [e1, e2] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h4 : u ≤ 10 ^ 10 * X := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  calc (N : ℝ) = u ^ 180 := hpow180.symm
    _ ≤ (10 ^ 10 * X) ^ 180 := pow_le_pow_left₀ (by positivity) h4 180
    _ = 10 ^ 1800 * X ^ 180 := by rw [mul_pow, ← pow_mul]


theorem exists_isLeg {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ l : AlgebraicClosure K, IsLeg W l := by
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  obtain ⟨l, Cv, h⟩ := exists_leg (W.baseChange (AlgebraicClosure K))
  exact ⟨l, Cv, h⟩

end HeightsAndIsogenyEstimateStep

theorem boundLog_holds : BoundLog := HeightsAndIsogenyEstimateStep.boundLog_aux

theorem step_holds : Step := by
  intro hIE hBL _ K _ _ W _ N hcm hsc
  obtain ⟨l, hleg⟩ := HeightsAndIsogenyEstimateStep.exists_isLeg W
  exact HeightsAndIsogenyEstimateStep.step_arith _ _ _ _ Module.finrank_pos (HeightsAndIsogenyEstimateStep.absLogHeight_nonneg₂ _)
    (hBL K W l hleg) (hIE K W N l hleg hcm hsc)

end

end IsogenyEstimate.TranscendenceArgument
