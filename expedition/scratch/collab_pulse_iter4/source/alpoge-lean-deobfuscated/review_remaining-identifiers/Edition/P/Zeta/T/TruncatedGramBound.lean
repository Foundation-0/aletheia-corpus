/- Reading edition
Bounds normalized truncations near scaled bounded elements and grid lift sizes, then
proves constants C and c giving a Gram estimate for filtered families at truncation radii
between ϖΘ^C and ϖT.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
import P.Zeta.F.FoldAndEncodingBoundedApproximation
import P.Zeta.E.EntropyBoundForEncodings
import P.Zeta.S.SignedExpansionNormAndReduction
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.TruncatedGramBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem truncate_smul_of_bounded {w : ZeroEstimates.Setup2} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : IsBoundedBy u (R / t)) : (t • u).truncate2 (R : ℝ≥0) = t • u := by
  have hTPos : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply Filtration2.ext
  funext a
  rw [Filtration2.step_truncate, Filtration2.smul_step_of_ne_zero (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ hTPos, neg_mul, div_mul_cancel₀ _ hTPos.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) hTPos

private theorem dist_normalizeTrunc_le {w : ZeroEstimates.Setup2} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : IsBoundedBy u (R / t)) (hud : dist u x ≤ o) :
    dist (LocalModels.normalizeTrunc R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have hDistLeOne : dist ((t • x).truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R (t • x)) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • x).truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).truncate2 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [truncate_smul_of_bounded ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem simplex_lift_injective {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) :
    Function.Injective (gridLiftInt 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

private theorem abs_gridLift_le {κ m N : ℕ} [NeZero N] {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {b : ℝ}
    (hEntryBound17 : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ b) (x : weightedSimplex (uncurryFinset E) N) (α : CoordIndex2 κ m) :
    |((gridLiftInt (uncurryFinset E) N x α : ℤ) : ℝ)| ≤ N * (b + 1) := by
  have hz : |((x.1.1 α : ℤ) : ℝ)| ≤ b := by
    have hx := x.1.2
    simp only [uncurryFinset, Finset.mem_map] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    rw [← hxa]
    exact hEntryBound17 a ha α.1 α.2
  have hValNonneg2 : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := Nat.cast_nonneg _
  have hWitness : ((x.2 α).val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt (x.2 α)).le
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold gridLiftInt
  push_cast
  calc |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ) + ((x.2 α).val : ℝ)|
      ≤ |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
    _ = N * |((x.1.1 α : ℤ) : ℝ)| + (x.2 α).val := by rw [abs_mul, abs_of_nonneg hNNonneg, abs_of_nonneg hValNonneg2]
    _ ≤ N * b + N := add_le_add (mul_le_mul_of_nonneg_left hz hNNonneg) hWitness
    _ = N * (b + 1) := by ring

private theorem weighted_log_bound_le_R_div_varpi {Θ m c ϖ R : ℝ} (hΘ : 100 ≤ Θ) (hm0 : 0 ≤ m) (hmLeTheta : m ≤ Θ) (hc : c ≤ 4)
    (hϖ : 0 < ϖ) (hR : ϖ * Θ ^ 10 ≤ R) :
    c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log ((2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)))))) ≤ R / ϖ := by
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hRatioEq : (2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)) = 64 * Θ ^ 4 := by field_simp; ring
  rw [hRatioEq]
  have hOneLeSixtyFour : (1 : ℝ) ≤ 64 * Θ ^ 4 := by
    have : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hOneAddLogLe : 1 + Real.log (64 * Θ ^ 4) ≤ 64 * Θ ^ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 * Θ ^ 4 by positivity)
    linarith
  have hOneAddLogNonneg : 0 ≤ 1 + Real.log (64 * Θ ^ 4) := by
    have := Real.log_nonneg hOneLeSixtyFour
    linarith
  have hMulLogLe : 20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)) ≤ 20 * (2 * Θ ^ 2) * (64 * Θ ^ 4) :=
    mul_le_mul_of_nonneg_left hOneAddLogLe (by positivity)
  have hMMulLogLe : m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4))) ≤ Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4)) :=
    mul_le_mul hmLeTheta hMulLogLe (by positivity) (by positivity)
  have hCMulLogLe : c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)))) ≤
      4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) :=
    mul_le_mul hc hMMulLogLe (by positivity) (by norm_num)
  have hFourMulEq : 4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) = 10240 * Θ ^ 7 := by ring
  have h3 : (10240 : ℝ) ≤ Θ ^ 3 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 100 by norm_num) hΘ 3
    norm_num at h
    linarith
  have hPowSevenLe : 10240 * Θ ^ 7 ≤ Θ ^ 10 := by
    have h7 : (0 : ℝ) ≤ Θ ^ 7 := by positivity
    calc 10240 * Θ ^ 7 ≤ Θ ^ 3 * Θ ^ 7 := mul_le_mul_of_nonneg_right h3 h7
      _ = Θ ^ 10 := by ring
  have hPowTenLe : Θ ^ 10 ≤ R / ϖ := by
    rw [le_div_iff₀ hϖ, mul_comm]
    exact hR
  linarith

private theorem mul_le_varpi_mul_of_bounds {Θ m ϖ n d : ℝ} (hΘ : 100 ≤ Θ) (hm : 1 ≤ m) (hϖ : 40 * Θ ^ 2 ≤ ϖ)
    (hn : n ≤ 2 * Θ ^ 2) (hPowDvdPow : 0 ≤ d) (hd : d ≤ ϖ * m / (4 * Θ ^ 2) + 1) : n * d ≤ ϖ * m := by
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have s1 : n * d ≤ 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) := mul_le_mul hn hd hPowDvdPow (by positivity)
  have s2 : 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) = ϖ * m / 2 + 2 * Θ ^ 2 := by field_simp; ring
  have hTwoSqLe : 2 * Θ ^ 2 ≤ ϖ * m / 2 := by
    have : ϖ ≤ ϖ * m := le_mul_of_one_le_right (by nlinarith [sq_nonneg Θ]) hm
    nlinarith [sq_nonneg Θ]
  linarith

set_option maxHeartbeats 800000 in
theorem exists_truncated_gram_bound : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : SampleDomain → weightedSimplex (uncurryFinset E) N, Uniform2 X → ∀ B : SignedDigitExpansion, B.Is X → ∀ i : Fin 3,
      (ϖ : ℝ) * pairing2 ((StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt (uncurryFinset E) N))).Y X)
          (SignedDigitExpansion.neg2 w.A.toEquivariantModel B) - ϖ * (m + PrimePowerApproximation.lowDigitSum sc 5 / 3) ≤
        pairing2 (LocalModels.normalizeTrunc R (ϖ • (StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i)
          (gridLiftInt (uncurryFinset E) N))).Y X)) (SignedDigitExpansion.neg2 w.A.toEquivariantModel B) := by
  refine ⟨10, 3, ?_⟩
  intro w sc g hg ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS E hE R hR₁ _ X hX B hB i
  set v : IntegralProjectivePoint := nodeChoices i with hWitness
  set Y : w.A.M.F := (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt (uncurryFinset E) N))).Y X with hYDef
  set modelB : w.A.M.F := SignedDigitExpansion.neg2 w.A.toEquivariantModel B with hnB
  have hΘ : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.one_le_m3
  have hmLeTheta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
  have hKappaLe : (κ : ℝ) ≤ Θ := hS.kappaLe
  have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hLogNLe : Real.log N ≤ Θ := hS.logNLe
  set scale : ℝ := N * (Real.exp (Θ ^ 2) + 1) with hScaleEq8
  have hOneLeExp : (1 : ℝ) ≤ Real.exp (Θ ^ 2) := Real.one_le_exp (by positivity)
  have h1 : 1 ≤ scale := by rw [hScaleEq8]; nlinarith
  have hAbsBound : ∀ x α, |(gridLiftInt (uncurryFinset E) N x α : ℝ)| ≤ scale := fun x α => abs_gridLift_le hE x α
  have hinj : Function.Injective (gridLiftInt (uncurryFinset E) N) := simplex_lift_injective _
  have hLogScaleLe : Real.log (3 * scale) ≤ Θ ^ 2 + Θ + 3 := by
    have hpos : (0 : ℝ) < Real.exp (Θ ^ 2) + 1 := by positivity
    rw [hScaleEq8, ← mul_assoc, Real.log_mul (by positivity) hpos.ne',
      Real.log_mul (by norm_num) (by linarith)]
    have hProdLe17 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hExpAddLe : Real.exp (Θ ^ 2) + 1 ≤ Real.exp (Θ ^ 2 + 1) := by
      rw [Real.exp_add]
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have hStep48 : Real.log (Real.exp (Θ ^ 2) + 1) ≤ Θ ^ 2 + 1 := by
      calc Real.log (Real.exp (Θ ^ 2) + 1) ≤ Real.log (Real.exp (Θ ^ 2 + 1)) := Real.log_le_log hpos hExpAddLe
        _ = Θ ^ 2 + 1 := Real.log_exp _
    linarith
  set σ : ℝ := 2 * Θ ^ 2 with hSigmaEq6
  have hσ : 1 ≤ σ := by nlinarith
  have hKappaLogLeSigmaSq : (κ : ℝ) * (m + 1) * Real.log (3 * scale) ≤ σ ^ 2 := by
    have hLogThreeRNonneg : 0 ≤ Real.log (3 * scale) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hKappaLe (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * scale) ≤ Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) :=
      mul_le_mul e1 hLogScaleLe hLogThreeRNonneg (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + Θ + 3 ≤ 2 * Θ ^ 2 := by nlinarith
    have hProdLe17 : Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have hStep48 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [hSigmaEq6]; ring
    linarith
  have hHLeSq : H X ≤ σ ^ 2 := (ZetaTheory.Filter.EntropyEstimate.entropy_le_log_three_bound hinj h1 hAbsBound X hX).trans hKappaLogLeSigmaSq
  have hNormEq : norm2 modelB = norm2 (partitionValue w.A.toEquivariantModel X) := by
    have hB' : Setoid.ker X = B.coord3 := hB
    rw [hnB, ZetaTheory.IsAdmissibleZeta.FiberNormUpperBound.normFromZero_neg_eq_top]
    simp only [SignedDigitExpansion.top, partitionValue, hB']
  have hNormNonneg : 0 ≤ norm2 modelB := normOf_nonneg _
  have hn : norm2 modelB ≤ σ := by
    have hsq : norm2 modelB ^ 2 ≤ σ ^ 2 := by rw [hNormEq, normFromZero_partitionElement_sq hX.1]; exact hHLeSq
    nlinarith
  have hThetaCubeLeT : Θ ^ 3 ≤ sc.T := hS.baseLe2
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by linarith)) hThetaCubeLeT
  have hTCubeLeBeta : sc.T ^ 3 ≤ g.β := hg.width_params_exist.2.2.2.1
  have hTLeCube : sc.T ≤ sc.T ^ 3 := le_self_pow₀ hOneLeT (by norm_num)
  have hOneLeExp2 : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.etaPos.le; positivity)
  have hBetaLeVarpi : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hS.varpiEq]
    have := g.betaPos
    nlinarith
  have hHundredSqLe : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    calc 100 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right hΘ this
      _ = Θ ^ 3 := by ring
  have hTwentySigmaLeVarpi : 20 * σ ≤ (ϖ : ℝ) := by rw [hSigmaEq6]; linarith
  have hVarpiPosReal : (0 : ℝ) < ϖ := by nlinarith
  have hVarpiPos : 0 < ϖ := by exact_mod_cast hVarpiPosReal
  set δ : ℝ := 1 / (32 * Θ ^ 2) with hDeltaDef
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hDeltaDef, div_le_one (by positivity)]; nlinarith
  have hFactorLeFour : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [nodeWeight]
  have hFactorNonneg : (0 : ℝ) ≤ ((nodeWeight v : ℝ≥0) : ℝ) := (nodeWeight v).2
  have hKey := ZetaTheory.ImportedBelow.approx_bounded_of_encoding_bound (w := w) hinj h1 hAbsBound v (nodeWeight v) hσ hKappaLogLeSigmaSq hδ hδ₁ X hX
  obtain ⟨u, hu, hud⟩ := hKey
  have hrange : ((nodeWeight v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ :=
    weighted_log_bound_le_R_div_varpi hΘ (by positivity) hmLeTheta hFactorLeFour hVarpiPosReal (by exact_mod_cast hR₁)
  have hu' : IsBoundedBy u ((R : ℝ) / ϖ) := IsBoundedBy.mono hu hrange
  have hdist := dist_normalizeTrunc_le hVarpiPos hu' hud
  have hWeightMulDeltaLe : ((nodeWeight v : ℝ≥0) : ℝ) * (m * δ) ≤ m / (8 * Θ ^ 2) := by
    have : (m : ℝ) * δ = m / (32 * Θ ^ 2) := by rw [hDeltaDef]; ring
    rw [this]
    have e : (m : ℝ) / (8 * Θ ^ 2) = 4 * (m / (32 * Θ ^ 2)) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hFactorLeFour (by positivity)
  have hD : dist (LocalModels.normalizeTrunc R (ϖ • Y)) (ϖ • Y) ≤ ϖ * m / (4 * Θ ^ 2) + 1 := by
    have : 2 * ((ϖ : ℝ) * (((nodeWeight v : ℝ≥0) : ℝ) * (m * δ))) ≤ 2 * (ϖ * (m / (8 * Θ ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWeightMulDeltaLe hVarpiPosReal.le) (by norm_num)
    have e : 2 * ((ϖ : ℝ) * (m / (8 * Θ ^ 2))) = ϖ * m / (4 * Θ ^ 2) := by field_simp; ring
    linarith
  have hD0 : 0 ≤ dist (LocalModels.normalizeTrunc R (ϖ • Y)) (ϖ • Y) := dist_nonneg
  have hNormDistLe : norm2 modelB * dist (ϖ • Y) (LocalModels.normalizeTrunc R (ϖ • Y)) ≤ ϖ * m := by
    rw [dist_comm]
    exact mul_le_varpi_mul_of_bounds hΘ hm1 (by rw [hSigmaEq6] at hTwentySigmaLeVarpi; linarith) hn hD0 hD
  have key := inner_sub_le_norm_mul_dist modelB (ϖ • Y) (LocalModels.normalizeTrunc R (ϖ • Y))
  rw [inner_smul_right2, inner_comm modelB Y, inner_comm modelB] at key
  have hLowDigitSumFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  nlinarith

end ZetaTheory.Filter.TruncatedGramBound
