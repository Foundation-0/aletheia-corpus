/- Reading edition
Bounds the pairing of even parts after adding a disjointly supported small element,
controlled by the original pairing plus a constant and a strip-width term.
-/

module

public import P.Zeta.L.LocalIndependenceSetupData
public import P.Zeta.C.CenteredIndicatorsUnderGroupAction
public import P.Zeta.R.ReducedGramComparisonByStepIntegration
public import P.Zeta.N.NearestBoundedFiltrationTruncation
public import P.Zeta.D.DisjointCopyAveragingConstruction

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace LocalApproximationData

theorem gram_box_le_gram_add_error (U : LocalApproximationData h p ℓ A ρ o) (hρ : 1 ≤ ρ) {γ : ℝ}
    (hγ : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ centeredPairOrbitNeighborhood h.toExt ℓ o → ∀ z w : h.W.M.F, Small2 h.toExt ρ z →
      Small2 h.toExt ρ w → IsSeparatedSupport h.toExt {y} {z, w} → ∀ o' : ℝ, 0 ≤ o' → NearBoundedPoint h.toExt ρ o' w →
        pairing2 (U.s.toReductionData7.reduce2 (y ⊞₂ z)) (U.s.toReductionData7.reduce2 w) ≤ pairing2 (U.s.toReductionData7.reduce2 z) (U.s.toReductionData7.reduce2 w) + γ + 3 * ρ * o' := by
  intro y u hY z w hz hw hap o' ho' hWApprox
  have hYCopy := hY
  obtain ⟨hyFirstZero, -, i, g, hgCond, -⟩ := hYCopy
  have hy0 : y.mean2 = 0 := hyFirstZero
  have hyg : dist y (g • (ℓ i).1) ≤ o := hgCond
  have hθ : 0 < U.θ := U.hThetaPos2
  have hmM : mass2 (h.W.M.Sub Unit) = 1 := U.s.toReductionData7.stageFactor.mass_eq_one
  have hΛ : U.s.point2 ∈ (IntegralModelData.rayGeometry (h.matrixBlock p)).reachableWithin (admissibleLocalDirections h.toExt U.r') U.s.point2 2 := by
    simp [BusemannSystem.reachableWithin]
  have he : 0 ≤ U.e := by
    have := U.bounded_images_form_sublattice.extensionBound _ hΛ _ (U.mem i).1
    simpa only [BusemannSystem.busemannDifference, sub_self] using this
  have hε : 0 ≤ U.ε := (abs_nonneg _).trans (U.bounded_images_form_sublattice.hVariationBound _ hΛ _ (U.mem i).2.2.2)
  have hr : 0 ≤ U.r := (normOf_nonneg _).trans (U.covers3.1 _ (U.mem i).1).2
  have hκ := U.kappa_nonneg2
  have ht : (0 : ℝ) < U.t := by exact_mod_cast U.t_pos
  have hpos : 0 < ρ + U.θ := by linarith
  have hRhoThetaNeZero : ρ + U.θ ≠ 0 := hpos.ne'
  set B : ℝ := (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) with hB
  have hB0 : 0 ≤ B := by
    have t1 : 0 ≤ (ρ + U.θ + U.r) ^ 2 / (2 * U.t) := by positivity
    have hRRootTermNonneg : 0 ≤ 5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by linarith) _)
    have hRhoSqrtNonneg : 0 ≤ (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [hB]; linarith
  have hThetaTermNonneg : 0 ≤ 9 * U.θ * (ρ + U.θ + 1) := mul_nonneg (mul_nonneg (by norm_num) hθ.le) (by linarith)
  set c : ℝ := B + 9 * U.θ * (ρ + U.θ + 1) with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  try rw [← hB] at hγ
  clear_value c B
  have hny : norm2 y ≤ ρ + U.θ := by
    have h1 : norm2 y ≤ dist y (g • (ℓ i).1) + norm2 (g • (ℓ i).1) := by unfold norm2; exact dist_triangle _ _ _
    have h2 : norm2 (g • (ℓ i).1) = norm2 (ℓ i).1 := ZetaTheory.ImportedHeightTransferSite.DisjointCopyAveraging.norm_from_zero_smul_renaming3 (h := h.toExt) g _
    have h3 : norm2 (ℓ i).1 ≤ dist (ℓ i).1 (U.pointPairs i).1 + norm2 (U.pointPairs i).1 := by
      unfold norm2; exact dist_triangle _ _ _
    have h4 := (U.controlled_approx_of_same_point i).1
    have h5 := (U.norm_le i).1
    rw [dist_comm] at h4
    linarith
  set t : ℝ≥0 := ⟨ρ / (ρ + U.θ), div_nonneg (by linarith) hpos.le⟩ with htDef2
  set s : ℝ≥0 := ⟨U.θ / (ρ + U.θ), div_nonneg hθ.le hpos.le⟩ with hsDef
  have htAddSEqOne : t + s = 1 := by
    apply NNReal.eq
    show ρ / (ρ + U.θ) + U.θ / (ρ + U.θ) = (1 : ℝ)
    rw [← add_div, div_self hRhoThetaNeZero]
  set y' : h.W.M.F := t • y with hy'
  have hCombEqY : y' ⊞₂ s • y = y := by rw [hy', smul_box_smul_same, htAddSEqOne, one_smul]
  have hdy : dist y y' ≤ U.θ := by
    have e := dist_self_box y' (s • y)
    rw [hCombEqY, normOf_smul] at e
    rw [dist_comm, e]
    show U.θ / (ρ + U.θ) * norm2 y ≤ U.θ
    calc U.θ / (ρ + U.θ) * norm2 y ≤ U.θ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg hθ.le hpos.le)
      _ = U.θ := by field_simp
  have hNormYPrimeLe : norm2 y' ≤ ρ := by
    rw [hy', normOf_smul]
    show ρ / (ρ + U.θ) * norm2 y ≤ ρ
    calc ρ / (ρ + U.θ) * norm2 y ≤ ρ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg (by linarith) hpos.le)
      _ = ρ := by field_simp
  set A' : ℝ≥0 := ρ.toNNReal with hA'
  have hA : (A' : ℝ) = ρ := Real.coe_toNNReal _ (by linarith)
  set wTrunc : h.W.M.F := w.truncate2 A' with hTruncDef
  have hwb : Filtration2.SupportedIn wTrunc ρ := by have := Filtration2.truncate_supportedIn w A'; rwa [hA] at this
  obtain ⟨z', hzPrimeCond, hDistZPrimeLe⟩ := hWApprox
  have hDistWTruncLe : dist w wTrunc ≤ o' := (dist_truncate_le_dist_of_bounded A' w z' (by rwa [hA])).trans hDistZPrimeLe
  have hNormTrunc : norm2 wTrunc ≤ ρ := hwb.norm_le_of_boundedBy (by linarith) hmM.le
  have hFirstMomentAdd : (y ⊞₂ z).mean2 = z.mean2 := by rw [Filtration2.degree_box, hy0, hz.1, zero_add]
  have hBaseBound := IndicatorFacts.hIntegral13 U.s.toReductionData7 (x := y ⊞₂ z) (z := z) (w := wTrunc) (by linarith) hwb hFirstMomentAdd hc0
    (fun a => by
      have e : wTrunc.step a = if a ≤ -(A' : ℝ) then ⊤ else if a ≤ (A' : ℝ) then w.step a else ⊥ := rfl
      rw [e]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (IndicatorFacts.step_indicator_shift_le_add U hρ (le_of_eq (by rw [hc, hB])) y u hY z w hz hap a))
      · exact Or.inr (Or.inl rfl))
  have hNormDecomp : ∀ x, norm2 (U.s.toReductionData7.reduce2 x) = norm2 x := fun x => (U.s.toReductionData7.res.degree_reduce x).2
  have hDistDecomp : ∀ x x', dist (U.s.toReductionData7.reduce2 x) (U.s.toReductionData7.reduce2 x') ≤ dist x x' :=
    fun x x' => U.s.toReductionData7.res.reduceFiltration_dist_le x x'
  have hDistYShiftLe : dist (U.s.toReductionData7.reduce2 (y ⊞₂ z)) (U.s.toReductionData7.reduce2 (y' ⊞₂ z)) ≤ U.θ := by
    refine (hDistDecomp _ _).trans ((dist_box_eq_of_compatible _ _ _ _).trans ?_)
    rw [dist_self, add_zero]; exact hdy
  have hDistMapWTruncLe : dist (U.s.toReductionData7.reduce2 w) (U.s.toReductionData7.reduce2 wTrunc) ≤ o' := (hDistDecomp _ _).trans hDistWTruncLe
  have hNormYPrimeAddZLe : norm2 (y' ⊞₂ z) ≤ 2 * ρ := by
    have hb : norm2 (y' ⊞₂ z) ≤ norm2 y' + norm2 z := by
      have := dist_box_eq_of_compatible y' z 0 0
      rwa [box_zero] at this
    linarith [hz.2]
  have l1 := ZeroEstimates.inner_sub_le_norm_mul_dist (U.s.toReductionData7.reduce2 (y ⊞₂ z)) (U.s.toReductionData7.reduce2 (y' ⊞₂ z)) (U.s.toReductionData7.reduce2 w)
  have hInnerWTruncYPrime := ZeroEstimates.inner_sub_le_norm_mul_dist (U.s.toReductionData7.reduce2 w) (U.s.toReductionData7.reduce2 wTrunc) (U.s.toReductionData7.reduce2 (y' ⊞₂ z))
  have hInnerYShiftWTrunc := ZeroEstimates.inner_sub_le_norm_mul_dist (U.s.toReductionData7.reduce2 (y' ⊞₂ z)) (U.s.toReductionData7.reduce2 (y ⊞₂ z)) (U.s.toReductionData7.reduce2 wTrunc)
  have hInnerWTruncZ := ZeroEstimates.inner_sub_le_norm_mul_dist (U.s.toReductionData7.reduce2 wTrunc) (U.s.toReductionData7.reduce2 w) (U.s.toReductionData7.reduce2 z)
  rw [hNormDecomp] at l1 hInnerWTruncYPrime hInnerYShiftWTrunc hInnerWTruncZ
  rw [inner_comm (U.s.toReductionData7.reduce2 w) (U.s.toReductionData7.reduce2 (y' ⊞₂ z)),
    inner_comm (U.s.toReductionData7.reduce2 wTrunc) (U.s.toReductionData7.reduce2 (y' ⊞₂ z))] at hInnerWTruncYPrime
  rw [inner_comm (U.s.toReductionData7.reduce2 wTrunc) (U.s.toReductionData7.reduce2 z), inner_comm (U.s.toReductionData7.reduce2 w) (U.s.toReductionData7.reduce2 z)] at hInnerWTruncZ
  have p1 : dist (U.s.toReductionData7.reduce2 (y ⊞₂ z)) (U.s.toReductionData7.reduce2 (y' ⊞₂ z)) * norm2 w ≤ U.θ * ρ :=
    mul_le_mul hDistYShiftLe hw.2 (normOf_nonneg _) hθ.le
  have p2 : dist (U.s.toReductionData7.reduce2 w) (U.s.toReductionData7.reduce2 wTrunc) * norm2 (y' ⊞₂ z) ≤ o' * (2 * ρ) :=
    mul_le_mul hDistMapWTruncLe hNormYPrimeAddZLe (normOf_nonneg _) ho'
  have hYShiftNormLe : dist (U.s.toReductionData7.reduce2 (y' ⊞₂ z)) (U.s.toReductionData7.reduce2 (y ⊞₂ z)) * norm2 wTrunc ≤ U.θ * ρ := by
    rw [dist_comm]; exact mul_le_mul hDistYShiftLe hNormTrunc (normOf_nonneg _) hθ.le
  have hWTruncDistNormZLe : dist (U.s.toReductionData7.reduce2 wTrunc) (U.s.toReductionData7.reduce2 w) * norm2 z ≤ o' * ρ := by
    rw [dist_comm]; exact mul_le_mul hDistMapWTruncLe hz.2 (normOf_nonneg _) ho'
  have hThetaRhoLe : U.θ * ρ ≤ ρ * U.θ * (ρ + U.θ + 1) := by nlinarith
  have hγ' : 2 * ρ * c + 2 * (U.θ * ρ) ≤ γ := by
    have : 2 * ρ * c = 2 * ρ * (B + 10 * U.θ * (ρ + U.θ + 1)) - 2 * (ρ * U.θ * (ρ + U.θ + 1)) := by
      rw [hc]; ring
    linarith only [this, hγ, hThetaRhoLe]
  linarith only [l1, hInnerWTruncYPrime, hInnerYShiftWTrunc, hInnerWTruncZ, p1, p2, hYShiftNormLe, hWTruncDistNormZLe, hBaseBound, hγ']

end LocalApproximationData

end ZetaTheory.ScalarExtensionEquiv
