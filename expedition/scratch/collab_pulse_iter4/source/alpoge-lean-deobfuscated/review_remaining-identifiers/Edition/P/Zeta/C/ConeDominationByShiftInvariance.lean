/- Reading edition
Shows a layer dominated pointwise by a decreasing profile pairs against localised fixed
vectors no more than the corresponding cone element, using invariance of box sums under
nondegenerate shifts.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.P.PartitionPairingsAndSignedDigits
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.I.IndexedPartitionElementLocality
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.ShiftInvariantCone

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem gram_le_cone_of_shift_invariant {u : (SampleDomain → Fin (r + 1) → ZMod (p ^ n)) → W.M.F}
    (hN : ∀ E, Uniform2 E → InFixedPolar (u E)) (hfix : ∀ E, Uniform2 E → Invariant2 E (u E)) {η : ℕ → ℝ → ℝ≥0}
    (hη : IsDecreasingProfile n η) {ρ : ℝ≥0} (hEtaLe9 : ∀ m μ, η m μ ≤ ρ)
    (hshift : ∀ E D' : SampleDomain → Fin (r + 1) → ZMod (p ^ n), Uniform2 (pair2 E D') →
      u E ⊞₂ coneSum2 S n (fun _ => η) D' = u (fun o => E o - D' o) ⊞₂ coneSum2 S n (fun _ => η) D')
    {E : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hE : Uniform2 E) {Γ : Type} {V : SampleDomain → Γ} (hV : Loc V)
    {Y : W.M.F} (hY : Invariant2 V Y) :
    pairing2 (u E) Y ≤ pairing2 (coneSum2 S n (fun _ => η) E) Y := by
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have hPairDependsOn : DependsOn (pair2 E V) ((I₁ ∪ I₂ : Finset CoordSlot) : Set CoordSlot) :=
    Locality.pair_dependsOn_support hI₁ hI₂
  obtain ⟨C, J, hDisj, hC, hUnif⟩ := exists_disjoint_uniform_copy (Fin (r + 1) → ZMod (p ^ n)) (I₁ ∪ I₂)
  have hCDependsOn : DependsOn C (J : Set CoordSlot) := Locality.dependsOn_of_copySupport_is hUnif
  have hIndepCEV : Indep C (pair2 E V) := indep_of_disjoint_supports hCDependsOn hPairDependsOn hDisj.symm
  have hCE : Indep C E :=
    hIndepCEV.mono (Locality.factors_through_self C) (Locality.fst_factors_through_pair E V)
  have hIndepCV : Indep C V :=
    hIndepCEV.mono (Locality.factors_through_self C) (Locality.snd_factors_through_pair E V)
  have hCENondeg : Uniform2 (pair2 C E) := nondegenerate_pair_iff.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, hADef⟩ : ∃ A : SampleDomain → Fin (r + 1) → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAENondeg : Uniform2 (pair2 A E) := by
    have h := Uniform2.shearMatrix hCENondeg (fun e => Equiv.subLeft e)
    rw [hADef]
    simpa only [Equiv.subLeft_apply] using h
  have hEANondeg : Uniform2 (pair2 E A) := hAENondeg.swap
  have hAC : Uniform2 (pair2 A C) := by
    have h := Uniform2.pair_add_function_of_snd hCENondeg.swap (fun c => -c)
    rw [hADef]
    simpa only [sub_eq_add_neg] using h
  have hA : Uniform2 A := hAC.toPaired
  have hIndepAC : Indep A C := hAC.linear_independent_of_cover
  have hIndepEC : Indep E C := hCE.symm
  have hESubAEqC : (fun ω => E ω - A ω) = C := by
    funext ω
    rw [hADef]
    exact sub_sub_cancel (E ω) (C ω)
  have hAddACEqE : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [hADef]
    exact sub_add_cancel (E ω) (C ω)
  have hSpec := cone_sum_equivariant_polar S (fun _ : Fin (r + 1) => hη)
  have hInPolarA : InFixedPolar (coneSum2 S n (fun _ => η) A) := hSpec.outputNode A hA
  have hFixedA : Invariant2 A (coneSum2 S n (fun _ => η) A) := hSpec.eqv.perm_apply_eq_of_fixes_torsion hA
  have hInPolarE : InFixedPolar (coneSum2 S n (fun _ => η) E) := hSpec.outputNode E hE
  have hFixedE : Invariant2 E (coneSum2 S n (fun _ => η) E) := hSpec.eqv.perm_apply_eq_of_fixes_torsion hE
  have hUCInPolar : InFixedPolar (u C) := hN C hC
  have hfC : Invariant2 C (u C) := hfix C hC
  have hSmulPartFixed : Invariant2 C (ρ • partitionValue W C) := TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hC.1) ρ
  have hCoordNondegA : ∀ α, Uniform2 fun ω => A ω α :=
    fun α => ((nondegenerate_family_iff (E := fun α ω => A ω α)).1 hA).1 α
  have hpos : 0 ≤ pairing2 (coneSum2 S n (fun _ => η) A) Y := by
    rw [MetricCone.inner_comm]
    refine le_trans ?_ (sum_inner_le_inner_finset_box_sum _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [MetricCone.inner_comm]
    exact gram_layered_digit_sum_nonneg S hη (hCoordNondegA α) (hY.fixed_by_finite_coord_stabilizer ⟨I₂, hI₂⟩)
  have h1 : pairing2 (u E) Y ≤ pairing2 (u E ⊞₂ coneSum2 S n (fun _ => η) A) Y := by
    have hb := MetricCone.inner_box_left_of_compatible Y (u E) (coneSum2 S n (fun _ => η) A)
    rw [MetricCone.inner_comm Y (u E), MetricCone.inner_comm Y (coneSum2 S n (fun _ => η) A), MetricCone.inner_comm Y] at hb
    linarith
  have h2 : u E ⊞₂ coneSum2 S n (fun _ => η) A = u C ⊞₂ coneSum2 S n (fun _ => η) A := by
    have hd := hshift E A hEANondeg
    rw [hESubAEqC] at hd
    exact hd
  have h3 : pairing2 (u C ⊞₂ coneSum2 S n (fun _ => η) A) Y ≤
      pairing2 ((u C ⊞₂ coneSum2 S n (fun _ => η) A) ⊞₂ ρ • partitionValue W C) Y := by
    have hb := MetricCone.inner_box_left_of_compatible Y (u C ⊞₂ coneSum2 S n (fun _ => η) A) (ρ • partitionValue W C)
    have h0 : pairing2 (ρ • partitionValue W C) Y = 0 := gram_eq_zero_of_indep hIndepCV (InFixedPolar.smul (polar_partitionElement hC.1) ρ) hSmulPartFixed hY
    rw [MetricCone.inner_comm Y (u C ⊞₂ coneSum2 S n (fun _ => η) A), MetricCone.inner_comm Y (ρ • partitionValue W C),
      MetricCone.inner_comm Y] at hb
    linarith
  have e1 : (u C ⊞₂ coneSum2 S n (fun _ => η) A) ⊞₂ ρ • partitionValue W C =
      u C ⊞₂ (coneSum2 S n (fun _ => η) A ⊞₂ ρ • partitionValue W C) := by
    rw [MetricCone.box_comm (u C) (coneSum2 S n (fun _ => η) A), ← (dist_box_and_assoc_of_indep hIndepAC hInPolarA hFixedA hfC hSmulPartFixed).2]
    exact TowerApproximation.box_interchange_of_indep hIndepAC hInPolarA hFixedA hfC hSmulPartFixed
  have e2 : coneSum2 S n (fun _ => η) A ⊞₂ ρ • partitionValue W C = coneSum2 S n (fun _ => η) E ⊞₂ ρ • partitionValue W C := by
    have h := cone_sum_le_scaled_partition S (fun _ : Fin (r + 1) => hη) (fun _ μ _ => hEtaLe9 0 μ) A C hAC
    rw [hAddACEqE] at h
    exact h.symm
  have hCombineEq : u C ⊞₂ (coneSum2 S n (fun _ => η) E ⊞₂ ρ • partitionValue W C) =
      coneSum2 S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • partitionValue W C) :=
    (TowerApproximation.box_interchange_of_indep hIndepEC hInPolarE hFixedE hfC hSmulPartFixed).symm
  have hPartCEq : partitionValue W C = partitionValue W (restrictTo J) :=
    (SignedDigitExpansion.Is.top hUnif).symm.trans
      (SignedDigitExpansion.Is.top ((Locality.copySupport_is_iff_ker_eq_agreeOn).2 (ker_restrict J)))
  have hX : InFixedPolar (u C ⊞₂ ρ • partitionValue W C) := by
    have hk := SupportedOn.eval_pairing_cancels (W := W) (hfC.supported_on_of_depends_on hCDependsOn)
    have hPartJProp : FinitelySupported (partitionValue W (restrictTo J)) :=
      ⟨J, (partitionElement_fixedByStabilizer (Locality.loc_restrict J)).supported_on_of_depends_on (Locality.restrict_dependsOn J)⟩
    have h := (polar_box_smul_opposites (partition_index_opposite J) ⟨polar_partitionElement (Locality.loc_restrict J), hPartJProp⟩
      ⟨SupportedStabilizerProjections.index_element_in_fixed_polar J, ⟨J, SupportedStabilizerProjections.supported_index_element J⟩⟩ hUCInPolar hk ρ).1
    rw [hPartCEq]
    exact h
  have hJoinFixed : Invariant2 C (u C ⊞₂ ρ • partitionValue W C) := TowerApproximation.fixed_box hfC hSmulPartFixed
  have h5 : pairing2 (coneSum2 S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • partitionValue W C)) Y = pairing2 (coneSum2 S n (fun _ => η) E) Y := by
    rw [MetricCone.box_comm]
    exact DigitPartitions.gram_box_indep hIndepCEV hX hJoinFixed (hFixedE.mono (Locality.fst_factors_through_pair E V))
      (hY.mono (Locality.snd_factors_through_pair E V))
  rw [e1, e2, hCombineEq, h5] at h3
  rw [h2] at h1
  linarith

def binomialMatrixEquiv (s : ZMod (p ^ n)) : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) where
  toFun := binomialMatrix s
  invFun := binomialMatrix (-s)
  left_inv x := by
    simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, neg_add_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]
  right_inv x := by
    simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, add_neg_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]

theorem nondegenerate_pair_equiv_map (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)))
    {E E' : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (h : Uniform2 (pair2 E E')) :
    Uniform2 (pair2 (fun ω => e (E ω)) fun ω => e (E' ω)) := by
  have h1 := Uniform2.shearMatrix h (fun _ => e)
  have h2 := Uniform2.shearMatrix h1.swap (fun _ => e)
  exact h2.swap

theorem box_node_eval_eq_box_node_eval_sub {t : ProfileFamily r} (ht : IsDecreasingTable n t) {η : ℕ → ℝ → ℝ≥0} (hη : IsDecreasingProfile n η)
    (hle : ∀ i m μ, t i m μ ≤ η m μ) (v : IntegralProjectivePoint) (E D' : SampleDomain → Fin (r + 1) → ZMod (p ^ n))
    (hNondeg18 : Uniform2 (pair2 E D')) :
    nodeShellPoint S n t E v ⊞₂ coneSum2 S n (fun _ => η) D' =
      nodeShellPoint S n t (fun o => E o - D' o) v ⊞₂ coneSum2 S n (fun _ => η) D' := by
  have hNondegPair : Uniform2 (pair2 (fun o => E o - D' o) D') := by
    have h' := Uniform2.pair_add_function_of_snd hNondeg18 (fun d => -d)
    simpa only [sub_eq_add_neg] using h'
  have hD : Uniform2 D' := hNondegPair.swap.toPaired
  cases v with
  | none =>
    have hL := weighted_family_mono S (A := t ∘ Fin.rev) (B := fun _ => η) (fun i => ht _) (fun _ => hη)
      (fun α i μ _ => hle _ i μ) _ _ hNondegPair
    simp only [sub_add_cancel] at hL
    simp only [nodeShellPoint, infinityShellPoint]
    exact hL
  | some v =>
    have hEtaAll : IsDecreasingTable n (fun _ : Fin (r + 1) => η) := fun _ => hη
    have hc := nodeShellPoint_of_constant_rows S hEtaAll (fun _ => rfl) hD (some v)
    have hp := nondegenerate_pair_equiv_map (binomialMatrixEquiv (r := r) (v : ZMod (p ^ n))) hNondegPair
    have hL := weighted_family_mono S (A := t) (B := fun _ => η) ht (fun _ => hη) (fun α i μ _ => hle α i μ) _ _ hp
    simp only [binomialMatrixEquiv, Equiv.coe_fn_mk, binomialMatrix, ← Matrix.mulVec_add, sub_add_cancel] at hL
    simp only [nodeShellPoint, finiteShellPoint, binomialMatrix] at hc ⊢
    rw [← hc]
    exact hL

theorem gram_layer_le_cone_of_dominated (hDataZ : Uniform2 Z) {t : ProfileFamily r} (ht : IsDecreasingTable n t) {η : ℕ → ℝ → ℝ≥0}
    (hη : ZeroEstimates.IsDecreasingProfile n η) (hle : ∀ i m μ, t i m μ ≤ η m μ) (u : IntegralProjectivePoint) {Γ : Type} {V : SampleDomain → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : Invariant2 V Y) :
    pairing2 (nodeShellPoint S n t Z u) Y ≤ pairing2 (ZeroEstimates.Cone.coneSum2 S n (fun _ => η) Z) Y := by
  obtain ⟨ρ, hρ⟩ := hη.2.1
  exact gram_le_cone_of_shift_invariant S (u := fun E => nodeShellPoint S n t E u) (fun E hE => nodeShellPoint_inFixedPolar S ht hE u)
    (fun E hE => nodeShellPoint_fixedByStabilizer S ht hE u) hη hρ (box_node_eval_eq_box_node_eval_sub S ht hη hle u) hDataZ hV hY

end ZetaTheory.LayerDecomposition.ShiftInvariantCone
