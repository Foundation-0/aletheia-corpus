/- Reading edition
Combines filtration norm and grid cardinality estimates with measurability and band
constancy of indicator profiles to bound their self energy by m divided by ε.
-/

module

public import P.Zeta.W.WindowFamilyDefinitions
public import P.Zeta.W.WindowIndicatorFamilyProperties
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

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Filter.WindowFamilyDefs


variable {w : ZeroEstimates.Setup2}

theorem normFromZero_eq_dist_zero2 (p : w.A.M.F) : norm2 p = dist p 0 := by
  rw [← dist_self_box (0 : w.A.M.F) p, zero_box, dist_comm]

theorem entropy_empty_restriction : H (restrictTo (∅ : Finset CoordSlot)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset CoordSlot)) → Fin (SizedIndex.size (n : CoordSlot))),
      (prob fun ω => restrictTo (∅ : Finset CoordSlot) ω = c) = 1 := by
    intro c
    have : (fun ω => restrictTo (∅ : Finset CoordSlot) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [prob]
  simp [hs]

theorem fixedByStabilizer_zero2 {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : w.A.M.F) := AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero Z

theorem norm_cutOut_zero (θ : ℝ≥0) : norm2 (cut2 w.A.toEquivariantModel θ (0 : w.A.M.F)) = 0 := by
  have hB : (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot)).Is (restrictTo (∅ : Finset CoordSlot)) := by
    rw [Locality.copySupport_is_iff_ker_eq_agreeOn]
    ext a b
    unfold AuxiliaryTheory.agreeOn
    exact Iff.rfl
  rw [signedStep_eq hB (fixedByStabilizer_zero2 _) θ]
  have hneg : norm2 (indexElement w.A.toEquivariantModel (∅ : Finset CoordSlot)) = 0 := by
    have h2 := (indexElement_moments_and_norm_sq (W := w.A.toEquivariantModel) (∅ : Finset CoordSlot)).2
    rw [entropy_empty_restriction] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot)) = indexElement w.A.toEquivariantModel ∅ := by
    simp [SignedDigitExpansion.neg2, SignedDigitExpansion.copySupport]
  refine le_antisymm ?_ (normOf_nonneg _)
  calc norm2 (stabilizerProj (restrictTo ∅) (0 ⊞₂ θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport ∅)))
      ≤ norm2 (0 ⊞₂ θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot))) := Lift.norm_stabilizerProj_le _ _
    _ ≤ norm2 (0 : w.A.M.F) + norm2 (θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot))) :=
        AuxiliaryTheory.PrimeCoordinates.ImportedChain.norm_box_le_add _ _
    _ = 0 := by rw [normOf_zero, normOf_smul, hB', hneg]; simp

theorem norm_cutOut_le_of_local_fixed (θ : ℝ≥0) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {u : w.A.M.F} (hu : Invariant2 Z u) :
    norm2 (cut2 w.A.toEquivariantModel θ u) ≤ norm2 u := by
  have h1 := dist_weight_cut_le (W := w.A.toEquivariantModel) (hu.fixed_by_finite_coord_stabilizer hDataZ) ((fixedByStabilizer_zero2 (w := w) Z).fixed_by_finite_coord_stabilizer hDataZ) θ
  have h2 := dist_triangle (cut2 w.A.toEquivariantModel θ u) (cut2 w.A.toEquivariantModel θ 0) 0
  rw [normFromZero_eq_dist_zero2, normFromZero_eq_dist_zero2]
  rw [← normFromZero_eq_dist_zero2 (cut2 w.A.toEquivariantModel θ 0), norm_cutOut_zero] at h2
  rw [← normFromZero_eq_dist_zero2 u] at h1 ⊢
  linarith

theorem isBoundedBy_zero3 (R : ℝ) (hR : 0 ≤ R) : IsBoundedBy (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [Filtration2.zero_step, show -R ≤ 0 by linarith]
  · intro a ha
    simp [Filtration2.zero_step, show ¬ a ≤ 0 by intro h; linarith]

theorem admissiblePoint_three_nodes_infty : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem finsetBoxSum_zero3 {σ : Type} (s : Finset σ) : coneSum s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold coneSum
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, zero_box]

theorem norm_finsetBoxSum_le_sum {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  have h := dist_finset_box_sum_le_sum_dist s u (fun _ => (0 : w.A.M.F))
  rw [finsetBoxSum_zero3] at h
  rw [normFromZero_eq_dist_zero2]
  simpa [← normFromZero_eq_dist_zero2] using h
theorem three_node_family_norm_le {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : IntegralProjectivePoint → StructuralData w Γ)
    {F : ℝ} (hz : ∀ v (X : SampleDomain → Γ), Uniform2 X → norm2 ((z v).Y X) ≤ F) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    norm2 ((combineNodes ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : TransferCertificate.ControlledApprox (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (z (nodeChoices i)))
      (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun _ => TransferCertificate.topPath) (4 * F + 2 / ϖ) := by
    refine TransferCertificate.ControlledApprox.averagedStructuralData three_injective admissiblePoint_three_nodes_infty (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (nodeWeight (nodeChoices i) • (z (nodeChoices i)).Y Y) 0 ≤ 4 * F
    rw [← normFromZero_eq_dist_zero2, normOf_smul]
    have hc : (nodeWeight (nodeChoices i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [nodeWeight, nodeChoices] <;> norm_num
    have hF := hz (nodeChoices i) Y hY
    have h0 := normOf_nonneg ((z (nodeChoices i)).Y Y)
    nlinarith [NNReal.coe_nonneg (nodeWeight (nodeChoices i))]
  have h2 : TransferCertificate.ControlledApprox (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun _ => (TransferCertificate.topPath : StructuralData w Γ)) TransferCertificate.topPath
      (2 * 0 + 22 / ϖ) := by
    refine TransferCertificate.averaged_const_close three_injective admissiblePoint_three_nodes_infty (by norm_num) hϖ TransferCertificate.topPath (fun Y hY => ?_)
    exact ⟨0, isBoundedBy_zero3 _ (by positivity), by simp [TransferCertificate.topPath]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show norm2 ((3 : ℝ≥0) • (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R _).Y X) ≤ _
  rw [normOf_smul, normFromZero_eq_dist_zero2]
  have hDistTriangle := dist_triangle ((TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (z (nodeChoices i))).Y X)
    ((TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun _ => (TransferCertificate.topPath : StructuralData w Γ)).Y X) 0
  have : (TransferCertificate.topPath : StructuralData w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

theorem loc_comp3 {Γ Δ : Type} {X : SampleDomain → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

theorem node_table_family_norm_le {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : SampleDomain → Γ) (hX : Uniform2 X) :
    norm2 ((filterFamily (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show norm2 (coneSum (Finset.range m) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o))) ≤ _
  refine (norm_finsetBoxSum_le_sum _ _).trans ?_
  have hi : ∀ i, norm2 (partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := loc_comp3 hX.1 (fun x => prefixRows v i (T x))
    rw [← Real.sqrt_sq (normOf_nonneg _), normFromZero_partitionElement_sq hl]
    apply Real.sqrt_le_sqrt
    rw [← Uniform2.H hX]
    exact entropy_le_of_measurable hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, norm2 (partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

theorem grid_card_le_of_bounded_lift {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (hinj : Function.Injective (gridLiftInt 𝓔 N))
    {radius9 : ℝ} (hAbsLe6 : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (h0 : 0 ≤ radius9) :
    (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (2 * radius9 + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊radius9⌋ with hM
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


theorem band_prefix_indicator_le_one (g : ExtendedGridPoint) (i₀ kl logTwoSteps m j : ℕ) (μ : ℝ) :
    Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1) j μ ≤ 1 := by
  unfold Cone.prefixProfile
  split_ifs
  · by_cases h : μ ∈ scaleWindow g i₀ kl logTwoSteps
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · simp

theorem measurableSet_band_union (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) : MeasurableSet (scaleWindow g i₀ kl logTwoSteps) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold ExtendedGridPoint.schemeTensor; exact measurableSet_Ioc

theorem measurable_band_prefix_indicator (g : ExtendedGridPoint) (i₀ kl logTwoSteps m j : ℕ) :
    Measurable (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1) j) := by
  unfold Cone.prefixProfile
  split_ifs
  · exact measurable_const.indicator (measurableSet_band_union g i₀ kl logTwoSteps)
  · exact measurable_const

theorem mem_band_union_of_mem_band {g : ExtendedGridPoint} {i₀ kl logTwoSteps i : ℕ} (hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps)) {μ : ℝ}
    (hμ : μ ∈ g.schemeTensor i) : μ ∈ scaleWindow g i₀ kl logTwoSteps :=
  Set.mem_iUnion₂.2 ⟨i, hi, hμ⟩

theorem isBandConstant_prefix_indicator {g : ExtendedGridPoint} {i₀ kl logTwoSteps : ℕ} (hkLeLam : kl ≤ i₀) (m : ℕ) :
    (WindowIndicatorFamilies.shiftedGrid2 g i₀ kl logTwoSteps).IsBandConstant (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1)) := by
  refine ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · have hi' : i < kl + logTwoSteps := hi
    rw [WindowIndicatorFamilies.shiftedGrid_shell_eq] at hμ hμ'
    have hmem : i + (i₀ - kl) ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have h1 := mem_band_union_of_mem_band hmem hμ
    have h2 := mem_band_union_of_mem_band hmem hμ'
    unfold Cone.prefixProfile
    split_ifs
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      rfl
    · rfl
  · have hn : μ ∉ scaleWindow g i₀ kl logTwoSteps := by
      intro h
      obtain ⟨i', hi', hμ'⟩ := Set.mem_iUnion₂.1 h
      have hi'' := Finset.mem_Ico.1 hi'
      have h3 := hμ (i' - (i₀ - kl)) (by show i' - (i₀ - kl) < kl + logTwoSteps; omega)
      rw [WindowIndicatorFamilies.shiftedGrid_shell_eq, Nat.sub_add_cancel hi''.1] at h3
      exact h3 hμ'
    unfold Cone.prefixProfile
    split_ifs
    · exact Set.indicator_of_notMem hn _
    · rfl

theorem log_inner_indicator_self_le_mul_inv {g : ExtendedGridPoint} {m n i₀ kl logTwoSteps : ℕ} {ε : ℝ} (hmn : m ≤ n) (hkLeLam : kl ≤ i₀)
    (hε : 0 < ε) (hEpsUpper2 : ε ≤ 1 / 10) (hKTwoEq2 : logTwoSteps = ⌈Real.log 2 / g.η⌉₊) (hKlEq2 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    crossEnergy n (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1))
      (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1)) ≤ m * ε⁻¹ := by
  have hConeIndicator : crossEnergy n (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1))
      (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1)) =
      crossEnergy m (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1))
        (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1)) := by
    unfold crossEnergy
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : ¬ j < m := by simpa using hj
    simp [Cone.prefixProfile, hj']
  rw [hConeIndicator]
  refine (selfPairing_le (isBandConstant_prefix_indicator hkLeLam m) (band_prefix_indicator_le_one g i₀ kl logTwoSteps m)
    (measurable_band_prefix_indicator g i₀ kl logTwoSteps m)).trans ?_
  have hη := g.etaPos
  have hLogInvEpsNonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [le_inv_comm₀ (by norm_num) hε]; linarith)
  have hTenLeInvEps : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have hLogInvEpsLe : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogTwoUpper : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [hKlEq2]
    exact Nat.ceil_lt_add_one (div_nonneg hLogInvEpsNonneg hη.le)
  have hCountLt : (logTwoSteps : ℝ) < Real.log 2 / g.η + 1 := by
    rw [hKTwoEq2]
    exact Nat.ceil_lt_add_one (div_nonneg hLogTwoNonneg hη.le)
  have hGridBound := g.etaLe
  have hK : ((WindowIndicatorFamilies.shiftedGrid2 g i₀ kl logTwoSteps).K : ℝ) * (WindowIndicatorFamilies.shiftedGrid2 g i₀ kl logTwoSteps).η ≤ ε⁻¹ := by
    show ((kl + logTwoSteps : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg m)

end ZetaTheory.GridFamilyBounds
