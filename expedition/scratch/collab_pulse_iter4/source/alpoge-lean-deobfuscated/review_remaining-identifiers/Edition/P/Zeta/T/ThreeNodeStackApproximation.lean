/- Reading edition
Combines controlled approximation rules, three-node transfer stability, and modulus
estimates to approximate a transformed stack by a scaled stack with error proportional to
Θ^(−A).
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.N.NodeCombinationScalingLemmas
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.W.WeightedVanishingWeightsComparison
public import P.Zeta.N.NestedStackFlattening
public import P.Zeta.S.SingleWeightNodeApproximationPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.ThreeNodeApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter

open Classical

open ZetaTheory.ProjectiveLineShells (IntegralProjectivePoint)

theorem controlled_approx_trans2 {Γ : Type} [Fintype Γ] {w : Setup2} {y y' y'' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e)
    (h' : ControlledApprox y' y'' e') : ControlledApprox y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem controlled_approx_mono2 {Γ : Type} [Fintype Γ] {w : Setup2} {y y' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e)
    (he : e ≤ e') : ControlledApprox y y' e' := fun X hX => (h X hX).trans he

theorem three_point_admissible : admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩

theorem three_node_approx_of_zero_approx {Γ : Type} [Fintype Γ] {w : Setup2} {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ)
    {z z' : IntegralProjectivePoint → StructuralData w Γ} (h : ∀ v, ControlledApprox (z v) (z' v) 0) :
    ControlledApprox (combineNodes ϖ R z) (combineNodes ϖ R z') (6 * (ϖ : ℝ)⁻¹) := by
  have h1 := ControlledApprox.averagedStructuralData three_injective three_point_admissible (by norm_num) hϖ R
    (z := fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (z (nodeChoices i)))
    (z' := fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (z' (nodeChoices i))) (e := 0)
    (fun i => by
      have := ControlledApprox.smul (nodeWeight (nodeChoices i)) (h (nodeChoices i))
      rw [mul_zero] at this
      exact this)
  intro X hX
  have h2 := ControlledApprox.smul 3 h1 X hX
  unfold combineNodes
  refine h2.trans (le_of_eq ?_)
  push_cast
  ring

theorem approx_smul_of_inv_smul_approx {Γ : Type} [Fintype Γ] {w : Setup2} {c : ℝ≥0} (hc : c ≠ 0) {Z P : StructuralData w Γ}
    (h : ControlledApprox (StructuralData.smul c⁻¹ Z) P 0) : ControlledApprox Z (StructuralData.smul c P) 0 := by
  intro X hX
  have e0 : c⁻¹ • Z.Y X = P.Y X := dist_le_zero.1 (h X hX)
  show dist (Z.Y X) (c • P.Y X) ≤ 0
  rw [← e0, smul_smul, mul_inv_cancel₀ hc, one_smul, dist_self]

theorem ten_mul_y_pow_mul_t_le_tau_mul_q {Y T τ h Q : ℝ} {n c : ℕ} (hOneLeY4 : 1 ≤ Y) (hHundredLeT : 100 ≤ T) (hHLe2 : 100 * T ≤ h) (hc : 2 ≤ c)
    (hτ : T * h⁻¹ ≤ τ) (hQ : Y ^ (3 * n) * (h * T) ^ c ≤ Q) : 10 * Y ^ n * T ≤ τ * Q := by
  have hTPos4 : 0 < T := by linarith
  have hHPos2 : 0 < h := by linarith
  have hTauNonneg : 0 ≤ τ := le_trans (by positivity) hτ
  have e1 : Y ^ n ≤ Y ^ (3 * n) := pow_le_pow_right₀ hOneLeY4 (by omega)
  have hOneLeHT : (1 : ℝ) ≤ h * T := by nlinarith
  have e2 : (h * T) ^ 2 ≤ (h * T) ^ c := pow_le_pow_right₀ hOneLeHT hc
  have hTenHLe : 10 * h ≤ (h * T) ^ 2 := by nlinarith
  have hYPowPos : 0 < Y ^ n := by positivity
  have key : 10 * h * Y ^ n ≤ Y ^ (3 * n) * (h * T) ^ c := by
    calc 10 * h * Y ^ n ≤ (h * T) ^ c * Y ^ (3 * n) := mul_le_mul (hTenHLe.trans e2) e1 hYPowPos.le (by positivity)
      _ = _ := by ring
  calc 10 * Y ^ n * T = (T * h⁻¹) * (10 * h * Y ^ n) := by
        rw [show (T * h⁻¹) * (10 * h * Y ^ n) = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ hHPos2.ne',
          mul_one]
    _ ≤ τ * (Y ^ (3 * n) * (h * T) ^ c) := mul_le_mul hτ key (by positivity) hTauNonneg
    _ ≤ τ * Q := mul_le_mul_of_nonneg_left hQ hTauNonneg

set_option maxHeartbeats 800000 in
theorem exists_three_node_stack_approx (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → PrimePowerApproximation.isAdmissible2 sc → Nonempty σ₀ →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : ∀ a : σ₀, w.VanishingWeights sc Q₁ ((WeightSystem.indicatorBelow (g a)).toBoundedStep h η))
      (J₀ : ∀ α : σ₀ × Fin (r + 1), w.VanishingWeights sc Q₀ ((weightedBandProfile r (g α.1) α.2).toBoundedStep h η)),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      ControlledApprox (combineNodes (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (descendingWeightedStack r (StructuralData.stack fun a => (J a).toRationalApproximantFamily.toStructuralData)))
        (StructuralData.smul (10 * r : ℝ≥0) (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨baseConst, hN⟩ := SingleWeightNodeApproximation.single_weight_node_family_approx hH hT
  refine ⟨baseConst, fun ce hce A => ?_⟩
  obtain ⟨c1, hN⟩ := hN ce hce (A + 1)
  refine ⟨max c1 (⌈729 * (|A| + 3)⌉₊ + 2000), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have hCLower : ⌈729 * (|A| + 3)⌉₊ + 2000 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η m r σ₀ _ _ g hProdCompat hThetaSpec h1r hrm hmn hSize hScaleOk hPowNeZero Q₁ Q₀ _ _ hQ hLogLt hQDef J J₀ R' hOneLeScale hRBound
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hThetaSpec.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hCLower2 : 2000 ≤ c := by omega
  have hThetaPowLeT : Θ ^ c ≤ sc.T := hThetaSpec.pow_le
  have hThetaLeT2 : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneLeTheta (by omega)) hThetaPowLeT
  have hTSqLeH : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hProdCompat.hPowLeH
  have hHLe2 : 100 * sc.T ≤ h := by nlinarith
  have hHPos2 : 0 < h := by linarith
  have hHLeG : h ≤ sc.G := by
    have hOneLeHT2 : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right hHPos2.le hOneLeT
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ hOneLeHT2 (by omega)
      _ ≤ sc.G := hProdCompat.scaleCondition
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with hUniformizerDef
  have hVarpiEq : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have hVarpiPos : 0 < ϖ := by rw [← NNReal.coe_pos, hVarpiEq]; positivity
  have hTLeVarpi : sc.T ≤ ϖ := by rw [hVarpiEq]; nlinarith
  have hVarpiLeG : (ϖ : ℝ) ≤ sc.G := by rw [hVarpiEq]; nlinarith
  have hCardProd : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hCardPos : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [hCardProd]; nlinarith
  have hCardLeProd : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [hCardProd]; nlinarith
  have hCardProdLe : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hThetaSpec.names
  have hCardLeTheta : (Fintype.card σ₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast hCardLeProd) hCardProdLe
  have hRSuccLeTheta : (r : ℝ) + 1 ≤ Θ := le_trans (by exact_mod_cast hrM) hCardProdLe
  have hThetaSqLe : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaPowLeT
    have e : ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    calc Θ ^ 2 = ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := e.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hThetaAddLe : Θ + 3 ≤ Θ ^ 2 := by nlinarith
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hRAddLe : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_zero, add_zero]; linarith
  have hSNonempty : sc.ω.S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun hS => by
    have h1 := sc.ω.weightSum3
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := hSNonempty
  have hSevenLeY : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.primeGe P hP) (sc.bounded2 P hP).2
  have hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ :=
    ten_mul_y_pow_mul_t_le_tau_mul_q (by linarith) hHundredLeT hHLe2 (by omega) hProdCompat.tauLower hQDef
  have hQ' : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 ≤ Q₁ := by
    have : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 = (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
    rw [this]; exact hQ
  have hRBound6 : (ϖ : ℝ) * sc.G ^ 2 ≤ R' := by rw [hVarpiEq]; exact hOneLeScale
  have hB := Full2.combineNodes_controlled_approx hScaleOk (fun a => (J a).toBoundedStep) (fun a => (J a).le_one) J hRAddLe hnm hQ'
    hLogLt hq' hTLeVarpi hVarpiLeG hRBound6 (le_refl (Fintype.card σ₀ * R'))
  have hρ : ∀ v, Full2.rootNodeWeight 0 v = 0 := by intro v; cases v <;> simp [Full2.rootNodeWeight]
  have hA := three_node_approx_of_zero_approx hVarpiPos (Fintype.card σ₀ * R')
    (z := fun v => GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
      (descendingWeightedStack r (StructuralData.stack fun a => (J a).toRationalApproximantFamily.toStructuralData)))
    (z' := fun v => GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => Q₀) v (Full2.rootNodeWeight 0 v)
      (GradedFlag.weightedStackFamily (Q := fun _ : σ₀ × Fin (r + 1) => Q₁) (Full2.rootNodeWeight 0 v) fun α => J α.1))
    (fun v => by
      dsimp only
      rw [hρ v]
      exact GradedFlag.controlledApprox_pushed v 0 (ShiftedGridComparison.weightedStack_weights_controlledApprox w r J))
  have hAllGood : ∀ a, ControlledApprox (Full2.singleWeightNodeFamily r 0 (J a) Q₀ ϖ R')
      (StructuralData.smul (10 * r : ℝ≥0) (StructuralData.stack fun β : Unit × Fin (r + 1) => (J₀ (a, β.2)).toRationalApproximantFamily.toStructuralData))
      (Θ ^ (-(A + 1))) := fun a =>
    hN c hc1 Θ B x w sc h η m r (Fintype.card (σ₀ × Fin (r + 1))) (g a) hProdCompat hThetaSpec hrM h1r hrm hmn
      ⟨fun _ k => hSize.1 a k, fun _ k => hSize.2 a k⟩ hScaleOk Q₁ Q₀ hQ hLogLt hQDef (J a) (fun l => J₀ (a, l)) R'
      hOneLeScale hRBound
  have hTenRNe : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have hE := approx_smul_of_inv_smul_approx hTenRNe
    (ShiftedGridComparison.controlledApprox_flatten_scaled_stack w r h1r (q' := Q₀) fun a l => (J₀ (a, l)).toRationalApproximantFamily.toStructuralData)
  set ε : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ 6)) with hDeltaDef4
  have hEpsDef2 : PrimePowerApproximation.lowDigitSum sc 6 = ε := rfl
  have hu : (ϖ : ℝ)⁻¹ ≤ ε := by
    have h1 : (ϖ : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hTPos4 hTLeVarpi
    have h2 : sc.T⁻¹ ≤ ε := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    linarith
  have hEpsBound : ε * 10 ^ 6 ≤ Θ ^ (-A) := by
    have h1 : ε ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hThetaPowLeT (by norm_num)
    have h2 : (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) = Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaPos.le]; ring_nf
    have hCReal : (729 * (|A| + 3) : ℝ) ≤ c :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈729 * (|A| + 3)⌉₊ ≤ c by omega))
    have h3 : Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) ≤ Θ ^ (-(A + 3)) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeTheta (by have := le_abs_self A; nlinarith)
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 3)) * Θ ^ ((3 : ℕ) : ℝ) := by
      rw [← Real.rpow_add hThetaPos]; congr 1; push_cast; ring
    rw [Real.rpow_natCast] at hsplit
    have hTenPowLe : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
      calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
        _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hHundredLeTheta 3
    have hp : 0 ≤ Θ ^ (-(A + 3)) := (Real.rpow_pos_of_pos hThetaPos _).le
    rw [h2] at h1
    nlinarith
  have hxA : Θ ^ (-(A + 1)) * 100 ≤ Θ ^ (-A) := by
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 1)) * Θ ^ ((1 : ℕ) : ℝ) := by
      rw [← Real.rpow_add hThetaPos]; congr 1; push_cast; ring
    rw [Real.rpow_natCast, pow_one] at hsplit
    have hp : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos hThetaPos _).le
    nlinarith
  have hsq : Real.sqrt (∑ _a : σ₀, (Θ ^ (-(A + 1))) ^ 2) = Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (Real.rpow_pos_of_pos hThetaPos _).le]
  have hD := ControlledApprox.comap2 (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : σ₀ × Fin (r + 1) => Q₀))
    (controlled_approx_mono2 (ControlledApprox.stack hAllGood) (le_of_eq hsq))
  have hSqrtMono : Real.sqrt (Fintype.card σ₀) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hCardLeProd)
  have hOneLeSqrt : 1 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.2 (by exact_mod_cast (le_trans (by omega) hrM))
  have hx0 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos hThetaPos _).le
  have hThetaPowNonneg : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos hThetaPos _).le
  have hε0 : 0 ≤ ε := (Real.rpow_pos_of_pos hTPos4 _).le
  have hSqrtBound : Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (Θ ^ (-A) / 100) :=
    mul_le_mul hSqrtMono (by linarith) hx0 (by positivity)
  have hPowLeMul : Θ ^ (-A) ≤ Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    le_mul_of_one_le_right hThetaPowNonneg hOneLeSqrt
  have hCombined := controlled_approx_trans2 (controlled_approx_trans2 (controlled_approx_trans2 hA hB.1) hD) hE
  intro X hX
  refine (hCombined X hX).trans ?_
  linarith

end ZetaTheory.DefectVanishesOn.ThreeNodeApproximation
