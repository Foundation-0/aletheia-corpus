/- Reading edition
Proves norm bounds for stacked scaled families and level-vector families, a square-norm
bound by cross energy, and assembles them into an estimate for window-indicator families
at a rescaled parameter.
-/

module

public import P.Zeta.W.WindowLiftAndScaleCoarsening
public import P.Zeta.W.WindowFamilySmallness
public import P.Zeta.G.GridFamilyNormAndBandEnergyBounds
public import P.ZeroEstimates.W.WeightPairingNormEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowStackBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2}

private theorem scaleWindow_eq2 (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) :
    WindowFamilyDefs.scaleWindow g i₀ kl logTwoSteps = ZetaTheory.Filter.scaleWindow g i₀ kl logTwoSteps := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.etaPos.le)) g.betaPos.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + logTwoSteps)
  unfold WindowFamilyDefs.scaleWindow ZetaTheory.Filter.scaleWindow
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, ExtendedGridPoint.schemeTensor, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

private theorem stack_smul_norm_le {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {F M : ℝ} (Y : ∀ α, StructuralData w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hY : ∀ α (Z : SampleDomain → Γ α), Uniform2 Z → norm2 ((Y α).Y Z) ≤ F) (X : SampleDomain → ∀ α, Γ α) (hX : Uniform2 X) :
    norm2 ((StructuralData.stack fun α => StructuralData.smul (c α) (Y α)).Y X) ≤ Fintype.card σ * (M * F) := by
  show norm2 (coneSum Finset.univ fun α => (c α) • (Y α).Y fun o => X o α) ≤ _
  refine (ZetaTheory.GridFamilyBounds.norm_finsetBoxSum_le_sum _ _).trans ?_
  have hNondegComponents := ((nondegenerate_family_iff (E := fun α o => X o α)).mp hX).1
  calc ∑ α, norm2 (c α • (Y α).Y fun o => X o α) ≤ ∑ _α : σ, M * F := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [normOf_smul]
        exact mul_le_mul (hc α) (hY α _ (hNondegComponents α)) (normOf_nonneg _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * F) := by simp

private theorem coe_nnreal_tsub_le (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private theorem level_stack_norm_le {sc : InfiniteDepthScaling} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.VanishingWeights sc (Q i) a) {F : ℝ}
    (hIndexJ : ∀ i (Z : SampleDomain → ZMod (Q i)), Uniform2 Z → norm2 ((J i).Y Z) ≤ F) (v : IntegralProjectivePoint)
    (X : SampleDomain → ResidueBox (κ := κ) Q) (hX : Uniform2 X) :
    norm2 ((placeModFamily (κ := κ) J v).Y X) ≤ (Fintype.card (CoordIndex2 κ m) : ℝ) * (m * F) := by
  cases v with
  | some b =>
    exact stack_smul_norm_le (fun α : CoordIndex2 κ m => (J α.2).toRationalApproximantFamily.toStructuralData) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => coe_nnreal_tsub_le m α.2) (fun α Z hDataZ => hIndexJ α.2 Z hDataZ) (fun o => binomialShift b (X o))
      (TransferCertificate.nondegenerate_comp_balanced (is_balanced_map_of_bijective (binomial_shear_bijective b)) X hX)
  | none =>
    exact stack_smul_norm_le (fun α : CoordIndex2 κ m => (J (Fin.rev α.2)).toRationalApproximantFamily.toStructuralData)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => coe_nnreal_tsub_le m α.2)
      (fun α Z hDataZ => hIndexJ (Fin.rev α.2) Z hDataZ) (fun o => revModVector (X o))
      (TransferCertificate.nondegenerate_comp_balanced (is_balanced_map_of_bijective revModVector_bijective) X hX)

private theorem norm_sq_le_crossEnergy {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : PrimePowerApproximation.isAdmissible2 sc)
    (J : w.VanishingWeights sc q a) {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    norm2 (J.Y X) ^ 2 ≤ crossEnergy sc.n a a + 100 := by
  have h := Setup2.VanishingWeights.normSq_sub_crossEnergy_le w J hX
  obtain ⟨hPowLeT, -, he⟩ := hT
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hPowLeT
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hPowLeT
  have he1 : sc.e ≤ sc.T⁻¹ := by
    refine he.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hETLeOne : sc.e * sc.T ≤ 1 := by
    calc sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right he1 hTPos.le
      _ = 1 := inv_mul_cancel₀ hTPos.ne'
  have h2 := (abs_le.mp h).2
  nlinarith

theorem window_family_stack_bound {w : ZeroEstimates.Setup2} {sc sc' : InfiniteDepthScaling} {g : ExtendedGridPoint} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl logTwoSteps : ℕ} (hS : FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps) (hT' : PrimePowerApproximation.isAdmissible2 sc') (hn : sc'.n = m)
    (hϖ : (40 : ℝ) ≤ ϖ) (R' : ℕ) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.VanishingWeights sc' (Q' i) (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))))
    (B : SampleDomain → ResidueBox (κ := κ) Q') (hB : Uniform2 B) :
    norm2 ((windowFamily (κ := κ) ϖ R' K).Y B) ≤ Θ ^ 6 := by
  have hΘ := hS.theta_ge_hundred
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hVarpiPos : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappaLe
  have hIndicatorCone : crossEnergy sc'.n (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0)))
      (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))) ≤ Θ * Θ := by
    have h := ZetaTheory.GridFamilyBounds.log_inner_indicator_self_le_mul_inv (g := g) (m := sc'.n) (n := sc'.n) (i₀ := i₀) le_rfl hS.kl_le_start
      hS.ε_pos hS.epsBound hS.hKTwoEq hS.kl_eq
    rw [scaleWindow_eq2] at h
    refine h.trans ?_
    rw [hn]
    exact mul_le_mul hm hS.epsInvLe (inv_nonneg.mpr hS.ε_pos.le) hThetaNonneg
  have hK : ∀ i (Z : SampleDomain → ZMod (Q' i)), Uniform2 Z → norm2 ((K i).Y Z) ≤ 2 * Θ := by
    intro i Z hDataZ
    have h := norm_sq_le_crossEnergy hT' (K i) hDataZ
    have h0 := normOf_nonneg ((K i).Y Z)
    nlinarith
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    simp only [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have hH : ∀ v (X : SampleDomain → ResidueBox (κ := κ) Q'), Uniform2 X → norm2 ((placeModFamily (κ := κ) K v).Y X) ≤ 4 * Θ ^ 4 := by
    intro v X hX
    refine (level_stack_norm_le K hK v X hX).trans ?_
    have h1 : (m : ℝ) * (2 * Θ) ≤ Θ * (2 * Θ) := mul_le_mul_of_nonneg_right hm (by linarith)
    calc (Fintype.card (CoordIndex2 κ m) : ℝ) * (m * (2 * Θ)) ≤ (2 * Θ ^ 2) * (Θ * (2 * Θ)) :=
          mul_le_mul hcard h1 (by positivity) (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hC := ZetaTheory.GridFamilyBounds.three_node_family_norm_le hVarpiPos R' (fun v => placeModFamily (κ := κ) K v) hH B hB
  have hNormFromZeroLe : norm2 ((windowFamily (κ := κ) ϖ R' K).Y B) ≤ norm2 ((combineNodes ϖ R' fun v => placeModFamily (κ := κ) K v).Y B) :=
    ZetaTheory.GridFamilyBounds.norm_cutOut_le_of_local_fixed _ hB.1 ((combineNodes ϖ R' fun v => placeModFamily (κ := κ) K v).fix B hB)
  have hFractionSumLeOne : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
    rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
    linarith
  have hOneLeThetaFourth : 1 ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
  have hThetaSixFactor : Θ ^ 6 = Θ ^ 2 * Θ ^ 4 := by ring
  have hThetaSqLower : 10000 ≤ Θ ^ 2 := by nlinarith
  have h7 : 10000 * Θ ^ 4 ≤ Θ ^ 2 * Θ ^ 4 := mul_le_mul_of_nonneg_right hThetaSqLower (by linarith)
  linarith

end ZetaTheory.Filter.WindowStackBounds
