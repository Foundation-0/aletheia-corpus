/- Reading edition
Proves norm, locality, and cardinality helper bounds for box sums and graded families, and
combines them to show the unselected factor is nonnegative under filter parameter
hypotheses.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.PrimeCoordinates.R.RationalLiftsForThreePointInterpolation
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

section Helpers

variable {w : ZeroEstimates.Setup2}

private lemma normFromZero_eq_dist_zero (p : w.A.M.F) : norm2 p = dist p 0 := by
  rw [← dist_self_box (0 : w.A.M.F) p, zero_box, dist_comm]

private lemma entropy_restrictTo_empty : H (restrictTo (∅ : Finset CoordSlot)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset CoordSlot)) → Fin (SizedIndex.size (n : CoordSlot))),
      (prob fun ω => restrictTo (∅ : Finset CoordSlot) ω = c) = 1 := by
    intro c
    have : (fun ω => restrictTo (∅ : Finset CoordSlot) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [prob]
  simp [hs]

private lemma zero_fixedByStabilizer {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : w.A.M.F) := AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero Z

private lemma normFromZero_cut_out_zero (θ : ℝ≥0) : norm2 (cut2 w.A.toEquivariantModel θ (0 : w.A.M.F)) = 0 := by
  have hB : (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot)).Is (restrictTo (∅ : Finset CoordSlot)) := by
    rw [Locality.copySupport_is_iff_ker_eq_agreeOn]
    ext a b
    unfold AuxiliaryTheory.agreeOn
    exact Iff.rfl
  rw [signedStep_eq hB (zero_fixedByStabilizer _) θ]
  have hneg : norm2 (indexElement w.A.toEquivariantModel (∅ : Finset CoordSlot)) = 0 := by
    have h2 := (indexElement_moments_and_norm_sq (W := w.A.toEquivariantModel) (∅ : Finset CoordSlot)).2
    rw [entropy_restrictTo_empty] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot)) = indexElement w.A.toEquivariantModel ∅ := by
    simp [SignedDigitExpansion.neg2, SignedDigitExpansion.copySupport]
  refine le_antisymm ?_ (normOf_nonneg _)
  calc norm2 (stabilizerProj (restrictTo ∅) (0 ⊞₂ θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport ∅)))
      ≤ norm2 (0 ⊞₂ θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot))) := Lift.norm_stabilizerProj_le _ _
    _ ≤ norm2 (0 : w.A.M.F) + norm2 (θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot))) :=
        AuxiliaryTheory.PrimeCoordinates.ImportedChain.norm_box_le_add _ _
    _ = 0 := by rw [normOf_zero, normOf_smul, hB', hneg]; simp

private lemma normFromZero_cut_out_le (θ : ℝ≥0) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {u : w.A.M.F} (hu : Invariant2 Z u) :
    norm2 (cut2 w.A.toEquivariantModel θ u) ≤ norm2 u := by
  have h1 := dist_weight_cut_le (W := w.A.toEquivariantModel) (hu.fixed_by_finite_coord_stabilizer hDataZ) ((zero_fixedByStabilizer (w := w) Z).fixed_by_finite_coord_stabilizer hDataZ) θ
  have h2 := dist_triangle (cut2 w.A.toEquivariantModel θ u) (cut2 w.A.toEquivariantModel θ 0) 0
  rw [normFromZero_eq_dist_zero, normFromZero_eq_dist_zero]
  rw [← normFromZero_eq_dist_zero (cut2 w.A.toEquivariantModel θ 0), normFromZero_cut_out_zero] at h2
  rw [← normFromZero_eq_dist_zero u] at h1 ⊢
  linarith

private lemma isBoundedBy_zero2 (R : ℝ) (hR : 0 ≤ R) : IsBoundedBy (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [Filtration2.zero_step, show -R ≤ 0 by linarith]
  · intro a ha
    simp [Filtration2.zero_step, show ¬ a ≤ 0 by intro h; linarith]

private lemma unit_pair_avoids_nodes : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma finsetBoxSum_zero2 {σ : Type} (s : Finset σ) : coneSum s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold coneSum
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, zero_box]

private lemma normFromZero_finsetBoxSum_le {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  have h := dist_finset_box_sum_le_sum_dist s u (fun _ => (0 : w.A.M.F))
  rw [finsetBoxSum_zero2] at h
  rw [normFromZero_eq_dist_zero]
  simpa [← normFromZero_eq_dist_zero] using h

private lemma normFromZero_combined_family_le {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : IntegralProjectivePoint → StructuralData w Γ)
    {F : ℝ} (hz : ∀ v (X : SampleDomain → Γ), Uniform2 X → norm2 ((z v).Y X) ≤ F) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    norm2 ((combineNodes ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : TransferCertificate.ControlledApprox (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (z (nodeChoices i)))
      (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun _ => TransferCertificate.topPath) (4 * F + 2 / ϖ) := by
    refine TransferCertificate.ControlledApprox.averagedStructuralData three_injective unit_pair_avoids_nodes (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (nodeWeight (nodeChoices i) • (z (nodeChoices i)).Y Y) 0 ≤ 4 * F
    rw [← normFromZero_eq_dist_zero, normOf_smul]
    have hc : (nodeWeight (nodeChoices i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [nodeWeight, nodeChoices] <;> norm_num
    have hF := hz (nodeChoices i) Y hY
    have h0 := normOf_nonneg ((z (nodeChoices i)).Y Y)
    nlinarith [NNReal.coe_nonneg (nodeWeight (nodeChoices i))]
  have h2 : TransferCertificate.ControlledApprox (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun _ => (TransferCertificate.topPath : StructuralData w Γ)) TransferCertificate.topPath
      (2 * 0 + 22 / ϖ) := by
    refine TransferCertificate.averaged_const_close three_injective unit_pair_avoids_nodes (by norm_num) hϖ TransferCertificate.topPath (fun Y hY => ?_)
    exact ⟨0, isBoundedBy_zero2 _ (by positivity), by simp [TransferCertificate.topPath]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show norm2 ((3 : ℝ≥0) • (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R _).Y X) ≤ _
  rw [normOf_smul, normFromZero_eq_dist_zero]
  have hDistTriangle := dist_triangle ((TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (z (nodeChoices i))).Y X)
    ((TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun _ => (TransferCertificate.topPath : StructuralData w Γ)).Y X) 0
  have : (TransferCertificate.topPath : StructuralData w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

private lemma loc_comp2 {Γ Δ : Type} {X : SampleDomain → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

private lemma normFromZero_node_family_le {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : SampleDomain → Γ) (hX : Uniform2 X) :
    norm2 ((filterFamily (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show norm2 (coneSum (Finset.range m) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o))) ≤ _
  refine (normFromZero_finsetBoxSum_le _ _).trans ?_
  have hi : ∀ i, norm2 (partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := loc_comp2 hX.1 (fun x => prefixRows v i (T x))
    rw [← Real.sqrt_sq (normOf_nonneg _), normFromZero_partitionElement_sq hl]
    apply Real.sqrt_le_sqrt
    rw [← Uniform2.H hX]
    exact entropy_le_of_measurable hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, norm2 (partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

private lemma card_weightedSimplex_le {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (hinj : Function.Injective (gridLiftInt 𝓔 N))
    {entryBound2 : ℝ} (hAbsLe6 : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ entryBound2) (h0 : 0 ≤ entryBound2) :
    (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (2 * entryBound2 + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊entryBound2⌋ with hM
  have hmem : ∀ x α, gridLiftInt 𝓔 N x α ∈ Finset.Icc (-M) M := by
    intro x α
    have h := abs_le.mp (hAbsLe6 x α)
    rw [Finset.mem_Icc]
    constructor
    · have : -(gridLiftInt 𝓔 N x α) ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr h.2
  let f : weightedSimplex 𝓔 N → (CoordIndex2 κ m → ↥(Finset.Icc (-M) M)) := fun x α => ⟨gridLiftInt 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrFun hxy α
    simpa [f] using congrArg Subtype.val this
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have hMNonneg : 0 ≤ M := Int.floor_nonneg.mpr h0
  have hMLe : (M : ℝ) ≤ entryBound2 := Int.floor_le entryBound2
  have hcard : Fintype.card (CoordIndex2 κ m) = κ * (m + 1) := by simp [CoordIndex2]
  rw [hcard] at hc
  calc (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (((M + 1 - -M).toNat ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ (κ * (m + 1)) := by
        push_cast
        congr 1
        have : (M + 1 - -M).toNat = ((2 * M + 1 : ℤ)).toNat := by ring_nf
        rw [this]
        have h2 : (0 : ℤ) ≤ 2 * M + 1 := by omega
        rw [show (((2 * M + 1).toNat : ℕ) : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h2]
        push_cast
        ring
    _ ≤ (2 * entryBound2 + 1) ^ (κ * (m + 1)) := by
        have hMRealNonneg : (0 : ℝ) ≤ M := by exact_mod_cast hMNonneg
        apply pow_le_pow_left₀ (by push_cast; linarith)
        push_cast; linarith

end Helpers

theorem truncatedSimplexFamily_norm_bounds : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ entryBound2 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ entryBound2) → Real.log entryBound2 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      0 ≤ TransferCertificate.familyNorm (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) ∧ TransferCertificate.familyNorm (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) * PrimePowerApproximation.lowDigitSum sc 6 ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj entryBound2 hAbsLe6 hFloorBound R hR1 hRadiusBound
  by_cases hX : ∃ X : SampleDomain → weightedSimplex 𝓔 N, Uniform2 X
  · obtain ⟨X, hBox⟩ := hX
    rw [TransferCertificate.unselectedFactor_eq_normFromZero _ X hBox]
    refine ⟨normOf_nonneg _, ?_⟩
    have hT := sc.hundred_le_T
    have hΘ := hS.theta_ge_hundred
    have hβ : (100 : ℝ) ≤ g.β := by
      have hw := hE.width_params_exist.2.2.2.1
      have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have hFortyLeVarpi : (40 : ℝ) ≤ ϖ := by
      rw [hS.varpiEq]
      have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.etaPos; positivity)
      nlinarith
    have hVarpiPos : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
    have hKappaGeOne : 1 ≤ κ := by
      rw [hS.hKeyEq]
      exact Nat.one_le_iff_ne_zero.mpr (by
        have := hS.ε_pos
        exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have hAbsBoundNonneg : 0 ≤ entryBound2 :=
      le_trans (abs_nonneg _) (hAbsLe6 (X (Classical.arbitrary SampleDomain)) (⟨0, hKappaGeOne⟩, 0))
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
    have hκ : (κ : ℝ) ≤ Θ := hS.kappaLe
    have hLogLeTwoThetaSq : Real.log (2 * entryBound2 + 1) ≤ 2 * Θ ^ 2 := by
      rcases le_or_gt entryBound2 1 with h1 | h1
      · have : Real.log (2 * entryBound2 + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
        have h3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
      · have h3 : Real.log (2 * entryBound2 + 1) ≤ Real.log 3 + Real.log entryBound2 := by
          rw [← Real.log_mul (by norm_num) (by linarith)]
          exact Real.log_le_log (by linarith) (by linarith)
        have h4 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
    have hIndexCardPos : (0 : ℝ) < Fintype.card (weightedSimplex 𝓔 N) := by
      have : Nonempty (weightedSimplex 𝓔 N) := ⟨X (Classical.arbitrary SampleDomain)⟩
      exact_mod_cast Fintype.card_pos
    have hL : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ 4 * Θ ^ 4 := by
      have hc := card_weightedSimplex_le 𝓔 hinj hAbsLe6 hAbsBoundNonneg
      have h1 : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * entryBound2 + 1) := by
        rw [← Real.log_pow]
        exact Real.log_le_log hIndexCardPos hc
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        nlinarith
      have h3 : 0 ≤ Real.log (2 * entryBound2 + 1) := Real.log_nonneg (by linarith)
      calc Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * entryBound2 + 1) := h1
        _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 hLogLeTwoThetaSq h3 (by positivity)
        _ = 4 * Θ ^ 4 := by ring
    have hsq : √(Real.log (Fintype.card (weightedSimplex 𝓔 N))) ≤ 2 * Θ ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hF : ∀ v (Y : SampleDomain → weightedSimplex 𝓔 N), Uniform2 Y → norm2 ((filterFamily (w := w) m v (gridLiftInt 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
      intro v Y hY
      refine (normFromZero_node_family_le v (gridLiftInt 𝓔 N) Y hY).trans ?_
      calc (m : ℝ) * √(Real.log (Fintype.card (weightedSimplex 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
            mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 2 * Θ ^ 3 := by ring
    have hH := normFromZero_combined_family_le hVarpiPos R (fun v => filterFamily (w := w) m v (gridLiftInt 𝓔 N)) hF X hBox
    have hNormComparison : norm2 ((truncatedSimplexFamily (w := w) 𝓔 N ϖ R).Y X) ≤ norm2 ((simplexFamily (w := w) 𝓔 N ϖ R).Y X) :=
      normFromZero_cut_out_le _ hBox.1 ((simplexFamily (w := w) 𝓔 N ϖ R).fix X hBox)
    have hb : norm2 ((truncatedSimplexFamily (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
      have hFractionSumLeOne : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
        rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
        linarith
      have : norm2 ((simplexFamily (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
      have hThetaCubeGeOne : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
      have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
      have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
      linarith
    have hThetaPowLeT := hS.baseLe2
    have hTPos : 0 < sc.T := by linarith
    have hThetaNonneg : 0 ≤ Θ := by linarith
    have hThetaFourLeTPow : Θ ^ 4 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
      have h1 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) :=
        Real.rpow_le_rpow (by positivity) hThetaPowLeT (by positivity)
      have h2 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) = Θ ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaNonneg,
          show ((2916 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 6 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2] at h1
      exact h1
    have hLowDigitSumEqInv : PrimePowerApproximation.lowDigitSum sc 6 = (sc.T ^ ((1 / 3 : ℝ) ^ 6))⁻¹ := by
      unfold PrimePowerApproximation.lowDigitSum
      rw [Real.rpow_neg hTPos.le]
    have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
      unfold PrimePowerApproximation.lowDigitSum
      positivity
    calc norm2 ((truncatedSimplexFamily (w := w) 𝓔 N ϖ R).Y X) * PrimePowerApproximation.lowDigitSum sc 6 ≤ Θ ^ 4 * PrimePowerApproximation.lowDigitSum sc 6 :=
          mul_le_mul_of_nonneg_right hb hLowDigitSumNonneg
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) * PrimePowerApproximation.lowDigitSum sc 6 := mul_le_mul_of_nonneg_right hThetaFourLeTPow hLowDigitSumNonneg
      _ = 1 := by rw [hLowDigitSumEqInv, mul_inv_cancel₀ (by positivity)]
  · simp [TransferCertificate.familyNorm, hX]

end ZetaTheory.Filter
