/- Reading edition
Derives lower bounds on ρ and ε and controls the error 2G/(ρ − 1) to establish the lift
transport reduction.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart4

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

namespace WittRepresentationTransfer
variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}

private theorem two_le_rho (h : L.ParameterConditions) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.sizes2.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have hTenPowNineLe : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast hTenPowNineLe.trans hρ

private theorem two_le_epsilon_div_ten (h : L.ParameterConditions) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.sizes2.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have hTwentyLeUPow : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [LiftParameters.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem twice_G_div_rho_sub_one_le (h : L.ParameterConditions) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.sizes2.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.sizes2.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have hLamPos : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := two_le_rho h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have hTenPowNineLe : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have hHalfProductLeRhoSubOne : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have hUFifthPos : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.kappa_nonneg3
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [LiftParameters.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [LiftParameters.ε]; positivity
        gcongr
end WittRepresentationTransfer

open WittRepresentationTransfer in
theorem lift_transfer_of_inputs : representationTransferReduction := by
  intro hMost hInitial hAssume hDistBound A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk hMCond hD
    rep weightedColumnBlocks loc off spread4 card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with hCDef8
  have two := two_le_rho h
  have cpos : 0 < c := by rw [hCDef8]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.isFiniteBasic (k⁻¹ • y) := hMCond.smul k⁻¹
  obtain ⟨y₃, f₃, hYThreeAux, D₃, d₃⟩ :=
    A.exists_scaled_step_approx (f1.truncate2 c) (Filtration2.truncate_supportedIn (k⁻¹ • y) c) 1
  have hYThreeRho : LocalModels.IsIntegerStep y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, hCDef8, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at hYThreeAux
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.D_smul_translate k⁻¹ 0 y
    rw [Filtration2.translate_zero] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.modularAction g, FiltrationApproximation.isIntegerStep_modularAction hYThreeRho g, ?_⟩, ?_⟩
  · change A.D (A.toEquivariantModel.modularAction g y₃) ≤ D
    rw [A.D_modularAction g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).truncate2 c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.D_truncate_le f1 c
      _ ≤ D := hD1
  refine (hMost L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.piBound2.1
  have hπ' : L.π ≤ 1 / 1000 := h.piBound2.2.1
  have m1 := (hDistBound L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have hInvKMulKE : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [hInvKMulKE] at m1
  have hYThreeEstimate : L.S.IsFrameApproximationAtPrime P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := hAssume L.S P w E hP m1.1 hE.1
    have hWeightNonneg : 0 ≤ hRelation3 L.S a 0 := Real.sqrt_nonneg _
    have hWeightSqLe : hRelation3 L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have hNMulKappaNonneg : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.kappa_nonneg3
      calc hRelation3 L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hWeightNonneg (hInitial L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hNMulKappaNonneg]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have hDistLeEpsDiv : dist ((L.S.point2 w a P E).truncate2 c) (L.S.point2 w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := twice_G_div_rho_sub_one_le h hWeightSqLe
      rwa [hCDef8, NNReal.coe_natCast]
    have d1 : dist (A.restrictValue P y₃) (A.restrictValue P ((k⁻¹ • y).truncate2 c)) ≤ 2 := by
      refine ((A.lipschitz_reduce P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.restrictValue P ((k⁻¹ • y).truncate2 c)) ((L.S.point2 w a P E).truncate2 c) ≤ e := by
      rw [A.reduce_truncate]
      refine ((Filtration2.lipschitz_truncate c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.restrictValue P y₃) (A.restrictValue P ((k⁻¹ • y).truncate2 c)) (L.S.point2 w a P E),
      dist_triangle (A.restrictValue P ((k⁻¹ • y).truncate2 c)) ((L.S.point2 w a P E).truncate2 c) (L.S.point2 w a P E)]
  have hDistAtYThree := (hDistBound L.S P Z w a y₃ _ _ hP hYThreeEstimate).controlled_approx_of_same_point y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := weightedColumnBlocks P hP
  have hResetDist := (hDistBound L.S P Z w a y₃ _ _ hP hDistAtYThree).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    spread4 (by linarith)
  have hRadiusValueNonneg : 0 ≤ L.S.entropyErrorBound (L.π + L.π + 100 * L.π) := by
    unfold IntervalDimensionModel.entropyErrorBound; positivity
  have hRadiusEstimate := h.piBound2.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have hCardAPrimeLeN : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.entropyErrorBound (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.entropyErrorBound (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := two_le_epsilon_div_ten h
  refine (hDistBound L.S P Z' w' a (g • y₃) _ _ hP hResetDist).controlled_approx_of_same_point (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
