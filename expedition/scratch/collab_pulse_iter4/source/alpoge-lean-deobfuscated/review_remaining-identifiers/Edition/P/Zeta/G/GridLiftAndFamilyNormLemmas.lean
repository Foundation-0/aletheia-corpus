/- Reading edition
Establishes norm bounds for cutouts, finite box sums, and constructed graded families, and
bounds grid cardinality using an injective bounded integer lift.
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

namespace ZetaTheory.GridFamilyBounds

open ZetaTheory.Filter ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

section Helpers

variable {w : ZeroEstimates.Setup2}

lemma norm_from_zero_eq_dist_zero2 (p : w.A.M.F) : norm2 p = dist p 0 := by
  rw [← dist_self_box (0 : w.A.M.F) p, zero_box, dist_comm]

lemma entropy_restrict_to_empty : H (restrictTo (∅ : Finset CoordSlot)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset CoordSlot)) → Fin (SizedIndex.size (n : CoordSlot))),
      (prob fun ω => restrictTo (∅ : Finset CoordSlot) ω = c) = 1 := by
    intro c
    have : (fun ω => restrictTo (∅ : Finset CoordSlot) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [prob]
  simp [hs]

lemma fixed_by_stabilizer_zero7 {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : w.A.M.F) := AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero Z

lemma norm_cut_out_in_weight_zero (θ : ℝ≥0) : norm2 (cut2 w.A.toEquivariantModel θ (0 : w.A.M.F)) = 0 := by
  have hB : (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot)).Is (restrictTo (∅ : Finset CoordSlot)) := by
    rw [Locality.copySupport_is_iff_ker_eq_agreeOn]
    ext a b
    unfold AuxiliaryTheory.agreeOn
    exact Iff.rfl
  rw [signedStep_eq hB (fixed_by_stabilizer_zero7 _) θ]
  have hneg : norm2 (indexElement w.A.toEquivariantModel (∅ : Finset CoordSlot)) = 0 := by
    have h2 := (indexElement_moments_and_norm_sq (W := w.A.toEquivariantModel) (∅ : Finset CoordSlot)).2
    rw [entropy_restrict_to_empty] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot)) = indexElement w.A.toEquivariantModel ∅ := by
    simp [SignedDigitExpansion.neg2, SignedDigitExpansion.copySupport]
  refine le_antisymm ?_ (normOf_nonneg _)
  calc norm2 (stabilizerProj (restrictTo ∅) (0 ⊞₂ θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport ∅)))
      ≤ norm2 (0 ⊞₂ θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot))) := Lift.norm_stabilizerProj_le _ _
    _ ≤ norm2 (0 : w.A.M.F) + norm2 (θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot))) :=
        AuxiliaryTheory.PrimeCoordinates.ImportedChain.norm_box_le_add _ _
    _ = 0 := by rw [normOf_zero, normOf_smul, hB', hneg]; simp

lemma norm_cut_out_in_weight_le (θ : ℝ≥0) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {u : w.A.M.F} (hu : Invariant2 Z u) :
    norm2 (cut2 w.A.toEquivariantModel θ u) ≤ norm2 u := by
  have h1 := dist_weight_cut_le (W := w.A.toEquivariantModel) (hu.fixed_by_finite_coord_stabilizer hDataZ) ((fixed_by_stabilizer_zero7 (w := w) Z).fixed_by_finite_coord_stabilizer hDataZ) θ
  have h2 := dist_triangle (cut2 w.A.toEquivariantModel θ u) (cut2 w.A.toEquivariantModel θ 0) 0
  rw [norm_from_zero_eq_dist_zero2, norm_from_zero_eq_dist_zero2]
  rw [← norm_from_zero_eq_dist_zero2 (cut2 w.A.toEquivariantModel θ 0), norm_cut_out_in_weight_zero] at h2
  rw [← norm_from_zero_eq_dist_zero2 u] at h1 ⊢
  linarith

lemma is_bounded_by_zero_of_nonneg (R : ℝ) (hR : 0 ≤ R) : IsBoundedBy (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [Filtration2.zero_step, show -R ≤ 0 by linarith]
  · intro a ha
    simp [Filtration2.zero_step, show ¬ a ≤ 0 by intro h; linarith]

lemma admissible_zero_one_two_at_infinity2 : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

lemma finset_box_sum_zero8 {σ : Type} (s : Finset σ) : coneSum s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold coneSum
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, zero_box]

lemma norm_finset_box_sum_le_sum_norm {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  have h := dist_finset_box_sum_le_sum_dist s u (fun _ => (0 : w.A.M.F))
  rw [finset_box_sum_zero8] at h
  rw [norm_from_zero_eq_dist_zero2]
  simpa [← norm_from_zero_eq_dist_zero2] using h

lemma norm_combined_family_eval_le {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : IntegralProjectivePoint → StructuralData w Γ)
    {F : ℝ} (hz : ∀ v (X : SampleDomain → Γ), Uniform2 X → norm2 ((z v).Y X) ≤ F) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    norm2 ((combineNodes ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : TransferCertificate.ControlledApprox (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (z (nodeChoices i)))
      (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun _ => TransferCertificate.topPath) (4 * F + 2 / ϖ) := by
    refine TransferCertificate.ControlledApprox.averagedStructuralData three_injective admissible_zero_one_two_at_infinity2 (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (nodeWeight (nodeChoices i) • (z (nodeChoices i)).Y Y) 0 ≤ 4 * F
    rw [← norm_from_zero_eq_dist_zero2, normOf_smul]
    have hc : (nodeWeight (nodeChoices i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [nodeWeight, nodeChoices] <;> norm_num
    have hF := hz (nodeChoices i) Y hY
    have h0 := normOf_nonneg ((z (nodeChoices i)).Y Y)
    nlinarith [NNReal.coe_nonneg (nodeWeight (nodeChoices i))]
  have h2 : TransferCertificate.ControlledApprox (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun _ => (TransferCertificate.topPath : StructuralData w Γ)) TransferCertificate.topPath
      (2 * 0 + 22 / ϖ) := by
    refine TransferCertificate.averaged_const_close three_injective admissible_zero_one_two_at_infinity2 (by norm_num) hϖ TransferCertificate.topPath (fun Y hY => ?_)
    exact ⟨0, is_bounded_by_zero_of_nonneg _ (by positivity), by simp [TransferCertificate.topPath]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show norm2 ((3 : ℝ≥0) • (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R _).Y X) ≤ _
  rw [normOf_smul, norm_from_zero_eq_dist_zero2]
  have hDistTriangle := dist_triangle ((TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (z (nodeChoices i))).Y X)
    ((TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun _ => (TransferCertificate.topPath : StructuralData w Γ)).Y X) 0
  have : (TransferCertificate.topPath : StructuralData w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

lemma loc_comp2 {Γ Δ : Type} {X : SampleDomain → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

lemma norm_node_table_eval_bound {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : SampleDomain → Γ) (hX : Uniform2 X) :
    norm2 ((filterFamily (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show norm2 (coneSum (Finset.range m) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o))) ≤ _
  refine (norm_finset_box_sum_le_sum_norm _ _).trans ?_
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

lemma card_le_of_injective_bounded_coordinates {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (hinj : Function.Injective (gridLiftInt 𝓔 N))
    {radius9 : ℝ} (hEntryBound14 : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (h0 : 0 ≤ radius9) :
    (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (2 * radius9 + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊radius9⌋ with hM
  have hmem : ∀ x α, gridLiftInt 𝓔 N x α ∈ Finset.Icc (-M) M := by
    intro x α
    have h := abs_le.mp (hEntryBound14 x α)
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
  have hMLe : (M : ℝ) ≤ radius9 := Int.floor_le radius9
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
    _ ≤ (2 * radius9 + 1) ^ (κ * (m + 1)) := by
        have hMRealNonneg : (0 : ℝ) ≤ M := by exact_mod_cast hMNonneg
        apply pow_le_pow_left₀ (by push_cast; linarith)
        push_cast; linarith

end Helpers

end ZetaTheory.GridFamilyBounds
