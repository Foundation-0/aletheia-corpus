/- Reading edition
Bounds the sum of the top orders and estimates the box, degree and logarithmic house errors
using the lift parameters. These estimates give the error budget for combining lifts.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable)

private theorem top_order_sum_le {σ B : Type} [Fintype σ] [Fintype B]
    {top : B → σ} (htop : Function.Injective top) (o : σ → ℕ) :
    activeTopCount top o ≤ ∑ α, o α := by
  classical
  unfold activeTopCount
  calc (Finset.univ.filter fun β => o (top β) ≠ 0).card
      ≤ ∑ β ∈ Finset.univ.filter (fun β => o (top β) ≠ 0), o (top β) := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun β hβ =>
          Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hβ).2
    _ ≤ ∑ β, o (top β) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ α ∈ Finset.univ.image top, o α :=
        (Finset.sum_image fun _ _ _ _ h => htop h).symm
    _ ≤ ∑ α, o α := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

section Units
variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}

private theorem hundred_le_scale (hN : L.ParameterConditions) : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.sizes2.1

private theorem one_le_lam (hN : L.ParameterConditions) : (1 : ℝ) ≤ L.S.lam :=
  (one_le_pow₀ (by linarith [hundred_le_scale hN])).trans hN.lam.1

private theorem rho_le_scale_lam (hN : L.ParameterConditions) : (L.ρ : ℝ) ≤ 2 * (L.U : ℝ) ^ 9 * L.S.lam := by
  have hu := hundred_le_scale hN
  have h₁ : 1 ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_lam hN)
  have h₂ : (L.ρ : ℝ) < (L.U : ℝ) ^ 9 * L.S.lam + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

private theorem scale_pow_rho_le_cubic_residual (hN : L.ParameterConditions) : (L.U : ℝ) ^ 15 * L.ρ ≤ L.S.depth5 := by
  exact_mod_cast hN.low.1

private theorem cubic_residual_eta_le_one (hN : L.ParameterConditions) : 8 * (L.S.depth5 : ℝ) * L.S.η ≤ 1 := by
  have h := hN.low.2.2.1
  have hη := L.S.inv_sq_pos
  have h₀ : 0 ≤ 8 * (L.S.depth5 : ℝ) * L.S.η := by positivity
  have h₁ := Real.sq_sqrt h₀
  unfold IntervalDimensionModel.translateWitt at h
  nlinarith [Real.sqrt_nonneg (8 * (L.S.depth5 : ℝ) * L.S.η)]

private theorem ten_le_J (hN : L.ParameterConditions) : (L.U : ℝ) ^ 36 * (1 + L.U) ≤ L.J :=
  le_trans (mul_le_mul_of_nonneg_left (by linarith [hN.size.2.2.1, hN.size.2.2.2])
    (pow_nonneg (by linarith [hundred_le_scale hN]) 36)) hN.size.1

private theorem one_le_J (hN : L.ParameterConditions) : 1 ≤ L.J := by
  have hu := hundred_le_scale hN
  have h₁ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  nlinarith [ten_le_J hN]

private theorem top_nonneg (hN : L.ParameterConditions) : 0 ≤ L.top := by
  have := one_le_J hN
  unfold LiftParameters.top
  positivity

end Units

section Bounds
variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}

private theorem sqrt_sum_le_scale_eps (hN : L.ParameterConditions) {μ : ℝ}
    (hμ : μ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) :
    √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) + √(2 * (L.U : ℝ) ^ 13 * μ) ≤
      (L.U : ℝ) ^ 13 * (L.ε / 2) := by
  have hu := hundred_le_scale hN
  have hl := one_le_lam hN
  have hη := L.S.inv_sq_pos
  have hrm := cubic_residual_eta_le_one hN
  have hρ := scale_pow_rho_le_cubic_residual hN
  have e₁ : √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) ≤ 1 := by
    have h₁ : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.depth5 :=
      le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (by norm_num : 13 ≤ 15)) (Nat.cast_nonneg _)) hρ
    have h₂ : 4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ hη.le]
    exact (Real.sqrt_le_sqrt h₂).trans_eq Real.sqrt_one
  have e₂ : √(2 * (L.U : ℝ) ^ 13 * μ) ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have h₂ : 2 * (L.U : ℝ) ^ 13 * μ ≤ ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by
      calc 2 * (L.U : ℝ) ^ 13 * μ ≤ 2 * (L.U : ℝ) ^ 13 * (L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) := by
            gcongr
        _ = 4 / 5 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by ring
        _ ≤ (L.U : ℝ) ^ 2 / 16 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by
          have h : (4 / 5 : ℝ) ≤ (L.U : ℝ) ^ 2 / 16 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
            (by positivity)
        _ = ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq (by positivity))
  have e₃ : 1 ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have : (100 : ℝ) ≤ (L.U : ℝ) ^ 8 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have e₄ : (L.U : ℝ) ^ 13 * (L.ε / 2) = (L.U : ℝ) ^ 8 * L.S.lam / 2 := by
    have : (L.U : ℝ) ≠ 0 := by positivity
    unfold LiftParameters.ε
    field_simp
  rw [e₄]
  linarith

private theorem error_le_pow_mul_h_div_three (hN : L.ParameterConditions) :
    boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 13 * L.h / 3 := by
  have hu := hundred_le_scale hN
  have hl := one_le_lam hN
  have hρ := scale_pow_rho_le_cubic_residual hN
  have hc := L.S.additionLawsExistIff.nonneg
  have hNumericBound := hN.exponent_le_vanishing_bound
  unfold boxErrorTerm LiftParameters.h
  push_cast
  set u : ℝ := (L.U : ℝ) with huDef
  set ρ : ℝ := (L.ρ : ℝ) with hRhoDef2
  set lam : ℝ := (L.S.lam : ℝ) with hLamDef2
  set R : ℝ := (L.S.depth5 : ℝ) with hRDef2
  have hUPos : 0 < u := by linarith
  have hLogLeArgument : Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤ 2 * u ^ 13 * (u ^ 13 * ρ) :=
    Real.log_le_self (by positivity)
  have h₁ : L.S.c₀ * (u ^ 13 * ρ) ^ 2 * Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤
      2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by
    calc _ ≤ L.S.c₀ * (u ^ 13 * ρ) ^ 2 * (2 * u ^ 13 * (u ^ 13 * ρ)) := by gcongr
      _ = _ := by ring
  have h₂ : u ^ 45 * ρ ^ 3 ≤ R ^ 3 := by
    calc u ^ 45 * ρ ^ 3 = (u ^ 15 * ρ) ^ 3 := by ring
      _ ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) hρ 3
  have h₃ : L.S.c₀ * u ^ 105 * ρ ^ 3 ≤ L.J := by
    calc L.S.c₀ * u ^ 105 * ρ ^ 3 = u ^ 60 * (L.S.c₀ * (u ^ 45 * ρ ^ 3)) := by ring
      _ ≤ u ^ 60 * (L.S.c₀ * R ^ 3) := by gcongr
      _ ≤ L.J := hNumericBound
  have h₄ : 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ L.S.c₀ * u ^ 105 * ρ ^ 3 := by
    have : (2 : ℝ) ≤ u ^ 53 :=
      le_trans (by norm_num) (hu.trans (le_self_pow₀ (by linarith) (by norm_num)))
    calc 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ u ^ 53 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by gcongr
      _ = _ := by ring
  have hJ₁ := one_le_J hN
  have h₅ : L.J ≤ u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 := by
    have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * lam ^ 2 / 3 * L.J := by
      field_simp
    have : 1 ≤ u ^ 10 * lam ^ 2 / 3 := by
      have h₆ : (100 : ℝ) ≤ u ^ 10 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
      have h₇ : 1 ≤ lam ^ 2 := one_le_pow₀ hl
      nlinarith
    rw [e]
    nlinarith
  linarith

private theorem scaled_top_add_error_le_pow_mul_top (hN : L.ParameterConditions) :
    (L.U : ℝ) ^ 13 * L.top + boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
  have hu := hundred_le_scale hN
  have hl := one_le_lam hN
  have hIndexJ := one_le_J hN
  have hm := error_le_pow_mul_h_div_three hN
  unfold LiftParameters.h at hm
  unfold LiftParameters.top
  set u : ℝ := (L.U : ℝ) with huDef
  set lam : ℝ := (L.S.lam : ℝ) with hLamDef2
  have hUPos : 0 < u := by linarith
  have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * (lam ^ 2 * L.J) / 3 := by
    field_simp
  rw [e] at hm
  have hp : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : u ^ 10 * (lam ^ 2 * L.J) / 3 ≤ u ^ 14 * (lam ^ 2 * L.J) := by
    have h₃ : u ^ 10 ≤ u ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₄ := mul_le_mul_of_nonneg_right h₃ hp
    have h₅ : 0 ≤ u ^ 10 * (lam ^ 2 * L.J) := by positivity
    linarith
  have h₂ : u ^ 13 * (u * lam ^ 2 * L.J) + u ^ 14 * (lam ^ 2 * L.J) ≤
      u ^ 14 * (u * lam ^ 2 * L.J) := by
    have e₁ : u ^ 13 * (u * lam ^ 2 * L.J) = u ^ 14 * (lam ^ 2 * L.J) := by ring
    have e₂ : u ^ 14 * (u * lam ^ 2 * L.J) = u * (u ^ 14 * (lam ^ 2 * L.J)) := by ring
    rw [e₁, e₂]
    nlinarith [mul_nonneg (pow_nonneg hUPos.le 14) hp]
  linarith

private theorem top_add_house_errors_le_pow_mul_top (hN : L.ParameterConditions) {s : A.CoordPolynomial} (hs : logHouse s ≤ 2 * L.J) :
    (L.U : ℝ) ^ 13 * L.top + 4 * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * logHouse s +
        2 * ((L.U : ℝ) ^ 13 * L.ρ) * degreeErrorConstant A.F +
        boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 45 * L.top := by
  have hu := hundred_le_scale hN
  have hl := one_le_lam hN
  have hIndexJ := one_le_J hN
  have hρ := rho_le_scale_lam hN
  have hfl := hN.size.2.1
  have hm := scaled_top_add_error_le_pow_mul_top hN
  unfold LiftParameters.top at hm ⊢
  set u : ℝ := (L.U : ℝ) with huDef
  set ρ : ℝ := (L.ρ : ℝ) with hRhoDef2
  set lam : ℝ := (L.S.lam : ℝ) with hLamDef2
  have hUPos : 0 < u := by linarith
  have hRhoNonneg : 0 ≤ ρ := Nat.cast_nonneg _
  have hq : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : (u ^ 13 * ρ) ^ 2 ≤ 4 * u ^ 44 * lam ^ 2 := by
    calc (u ^ 13 * ρ) ^ 2 ≤ (u ^ 13 * (2 * u ^ 9 * lam)) ^ 2 := by gcongr
      _ = 4 * u ^ 44 * lam ^ 2 := by ring
  have h₂ : 4 * (u ^ 13 * ρ) ^ 2 * logHouse s ≤ 32 * u ^ 44 * (lam ^ 2 * L.J) := by
    calc 4 * (u ^ 13 * ρ) ^ 2 * logHouse s ≤ 4 * (u ^ 13 * ρ) ^ 2 * (2 * L.J) := by gcongr
      _ ≤ 4 * (4 * u ^ 44 * lam ^ 2) * (2 * L.J) := by gcongr
      _ = 32 * u ^ 44 * (lam ^ 2 * L.J) := by ring
  have h₃ : 2 * (u ^ 13 * ρ) * degreeErrorConstant A.F ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by
    have h₄ : u ^ 22 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₅ : lam ≤ lam ^ 2 := by nlinarith
    calc 2 * (u ^ 13 * ρ) * degreeErrorConstant A.F ≤ 2 * (u ^ 13 * ρ) * L.J := by gcongr
      _ ≤ 2 * (u ^ 13 * (2 * u ^ 9 * lam)) * L.J := by gcongr
      _ = 4 * u ^ 22 * (lam * L.J) := by ring
      _ ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₆ : u ^ 14 * (u * lam ^ 2 * L.J) ≤ u ^ 44 * (lam ^ 2 * L.J) := by
    have : u ^ 15 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc u ^ 14 * (u * lam ^ 2 * L.J) = u ^ 15 * (lam ^ 2 * L.J) := by ring
      _ ≤ u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₇ : 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 45 * (u * lam ^ 2 * L.J) := by
    have : (37 : ℝ) ≤ u ^ 2 := by nlinarith
    calc 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 2 * (u ^ 44 * (lam ^ 2 * L.J)) := by gcongr
      _ = u ^ 45 * (u * lam ^ 2 * L.J) := by ring
  have h₈ : 0 ≤ u ^ 13 * (u * lam ^ 2 * L.J) := by positivity
  linarith

private theorem log_house_add_pow_add_one_le_three_mul_J (hN : L.ParameterConditions) {s : A.CoordPolynomial} (hs : logHouse s ≤ 2 * L.J) :
    logHouse s + (L.U : ℝ) ^ 13 + 1 ≤ 3 * L.J := by
  have hu := hundred_le_scale hN
  have hIndexJ := ten_le_J hN
  have h₁ : (L.U : ℝ) ^ 13 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have h₃ : 0 ≤ (L.U : ℝ) ^ 36 * L.U := by positivity
  nlinarith

private theorem transfer_sum_le_half_mu (hN : L.ParameterConditions) :
    4 * ((L.U : ℝ) ^ 13 * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
      2 * (L.U : ℝ) ^ 13 * (3 * L.J) ≤ L.μ₁ / 2 := by
  have hu := hundred_le_scale hN
  have hρ := scale_pow_rho_le_cubic_residual hN
  have hIndexJ := one_le_J hN
  have hη := L.S.inv_sq_pos
  have htop := top_nonneg hN
  obtain ⟨-, hμ, hμ', -⟩ := hN.levelBounds3
  set u : ℝ := (L.U : ℝ) with huDef
  set ρ : ℝ := (L.ρ : ℝ) with hRhoDef2
  have hUPos : 0 < u := by linarith
  have h₁ : 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η ≤ L.μ₁ / 4 := by
    have h₂ : 4 * (u ^ 27 * ρ) ≤ 10 * (u ^ 14 * L.S.depth5) := by
      have h₃ : u ^ 27 * ρ ≤ u ^ 12 * L.S.depth5 := by
        calc u ^ 27 * ρ = u ^ 12 * (u ^ 15 * ρ) := by ring
          _ ≤ u ^ 12 * L.S.depth5 := by gcongr
      have h₄ : u ^ 12 * (L.S.depth5 : ℝ) ≤ u ^ 14 * L.S.depth5 := by
        gcongr
        · linarith
        · norm_num
      have h₅ : 0 ≤ u ^ 14 * (L.S.depth5 : ℝ) := by positivity
      linarith
    calc 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η = 4 * (u ^ 27 * ρ) * (L.top / L.S.η) := by
          ring
      _ ≤ 10 * (u ^ 14 * L.S.depth5) * (L.top / L.S.η) := by gcongr
      _ = 40 * L.S.depth5 * (u ^ 14 * L.top) / L.S.η / 4 := by ring
      _ ≤ L.μ₁ / 4 := by gcongr
  have h₅ : 2 * u ^ 13 * (3 * L.J) ≤ L.μ₁ / 4 := by
    have h₆ : (24 : ℝ) ≤ u ^ 2 := by nlinarith
    have h₇ : 0 ≤ u ^ 13 * L.J := by positivity
    calc 2 * u ^ 13 * (3 * L.J) = 6 * (u ^ 13 * L.J) := by ring
      _ ≤ u ^ 2 / 4 * (u ^ 13 * L.J) := by gcongr; linarith
      _ = u ^ 15 * L.J / 4 := by ring
      _ ≤ u ^ 15 * L.J ^ 2 / 4 := by gcongr; nlinarith
      _ ≤ L.μ₁ / 4 := by gcongr
  linarith

end Bounds

theorem lift_combine_step : liftCombineStep := by
  intro hBaseInput hBaseIntermediate bounded_exponent_order_properties A n L hN 𝒜 σ _ _ _ _ B _ Z w o top bot y g c m hle hsum hLabelBound hy
    hMost
  have hM := hBaseInput L.S
  have hU₀ : 0 < L.U := by have := hN.sizes2.1; omega
  obtain ⟨-, -, -, -, hLabelProperties⟩ := bounded_exponent_order_properties L.S o hle
  obtain ⟨hint, hLabelCondition⟩ := hLabelProperties top bot hLabelBound
  have hAbsNegSuccLe : ∀ v : Fin (L.U ^ 13), |(-(((v : ℕ) : ℤ) + 1))| ≤ ((L.U ^ 13 : ℕ) : ℤ) :=
    fun v => by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt v.2
  have hex : Nonempty (A.SaturatedFiltration (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1))
      fun v => g v • y) :=
    L.S.additionLawsExistIff.saturated_of_lift_base.exists_of_lt_card (L.U ^ 13) L.ρ (L.U ^ 13) _ _ (fun v v' h => Fin.ext (by simpa using h))
      hAbsNegSuccLe (Nat.one_le_pow _ _ hU₀) fun v => ⟨hy.1.modularAction (g v), FiltrationApproximation.isIntegerStep_actOn hy.2.1 (g v)⟩
  obtain ⟨C⟩ := hex
  refine ⟨C, fun s hs hsN => ?_⟩
  have hSNeNegSucc : ∀ v : Fin (L.U ^ 13), s ≠ ((-(((v : ℕ) : ℤ) + 1) : ℤ) : A.CoordPolynomial) := fun v => hsN v v.2
  have hSumDLe : ∑ v : Fin (L.U ^ 13), A.D (g v • y) ≤ (L.U : ℝ) ^ 13 * L.top := by
    have hDInvariant : ∀ v, A.D (g v • y) = A.D y := fun v => A.D_modularAction (g v) hy.1
    rw [Finset.sum_congr rfl fun v _ => hDInvariant v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left hy.2.2 (by positivity)
  have hX : ∑ v : Fin (L.U ^ 13), A.D (g v • y) + boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤
      (L.U : ℝ) ^ 14 * L.top := by
    have := scaled_top_add_error_le_pow_mul_top hN
    linarith
  have hT : logHouse s + ((L.U ^ 13 : ℕ) : ℝ) + 1 ≤ 3 * L.J := by
    push_cast
    exact log_house_add_pow_add_one_le_three_mul_J hN hs
  have hμ : (activeTopCount top o : ℝ) * L.S.κ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2) := by
    have h₁ : (activeTopCount top o : ℝ) ≤ L.U := by
      exact_mod_cast (top_order_sum_le (hLabelBound.1.comp Sum.inl_injective) o).trans hsum
    exact mul_le_mul h₁ hN.lam.2.2 L.S.kappa_nonneg3 (Nat.cast_nonneg _)
  have hBaseEstimate := hBaseIntermediate L.S Z w (orderIndicator o) top bot C s (c * L.ε) (95 * L.π) m
    ((L.U : ℝ) ^ 14 * L.top) (3 * L.J) (activeTopCount top o * L.S.κ) hLabelBound.1 hint hLabelCondition.le hSNeNegSucc
    hN.low.2.2.2 hX hT hMost
  have hH := L.S.additionLawsExistIff.saturated_of_lift_base.height C s hSNeNegSucc
  refine ⟨⟨hH.1, hH.2.1, hH.2.2.trans ?_⟩, ?_⟩
  · have := top_add_house_errors_le_pow_mul_top hN hs
    push_cast at this ⊢
    linarith
  · have hCombinedEstimate : ((L.U ^ 13 : ℕ) : ℝ) * (c * L.ε) + √(4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * L.S.η) +
        √(2 * ((L.U ^ 13 : ℕ) : ℝ) * (activeTopCount top o * L.S.κ)) ≤
        (L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2) := by
      have := sqrt_sum_le_scale_eps hN hμ
      push_cast
      linarith
    have hwt : m + (4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η +
        2 * ((L.U ^ 13 : ℕ) : ℝ) * (3 * L.J)) ≤ m + L.μ₁ / 2 := by
      have := transfer_sum_le_half_mu hN
      push_cast
      linarith
    exact hM.mono hBaseEstimate hwt fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hCombinedEstimate⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
