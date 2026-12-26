/- Reading edition
Splits the full partition element into orthogonal window and complementary digit sums,
studies the symmetric unit shear of two labellings, and combines Pythagorean distance
identities into a controlled approximation estimate.
-/

module

public import P.AuxiliaryBounds.S.ShearMatrixWeightedSupportPencil

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ControlledApprox
export _root_.AuxiliaryTheory.PrimeCoordinates.ControlledApprox (refl2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ControlledApprox
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (asymptotic_dist_le_dist exists_nondegenerate_indep indicator2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

private theorem dist_add_sq_of_orthogonal {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
    {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : MetricCone.Orthogonal2 n n' a) (hb : MetricCone.Orthogonal2 n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + norm2 n ^ 2 + 2 * (pairing2 n a - pairing2 n b) := by
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, inner_comm (a ⊞₂ n) b, MetricCone.Orthogonal2.inner_box_left_of_compatible h ha hb, inner_comm b a,
    inner_comm b n, inner_comm a n]
  ring
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} {η l : ℝ}

private theorem admissible_window_at_level (η l : ℝ) (_ : ℕ) : isAdmissibleWeight p (windowWeight η l) := by
  exact is_admissible_weight_window_weight η l
private theorem admissible_complement_window_at_level (η l : ℝ) (_ : ℕ) : isAdmissibleWeight p (1 - windowWeight η l) := by
  exact (isAdmissibleWeight.const (p := p) 1).sub2 (is_admissible_weight_window_weight (p := p) η l).1
private theorem complement_window_sum_and_gram_zero {j : ℕ} {L : SampleDomain → ZMod (p ^ j)} (hL : Uniform2 L) :
    complementSum D η l j L ⊞₂ windowSum D η l j L = partitionValue W L ∧ pairing2 (complementSum D η l j L) (windowSum D η l j L) = 0 := by
  have hZeroOrOne : ∀ μ, windowWeight η l μ = 0 ∨ windowWeight η l μ = 1 := fun μ => by
    by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowWeight, hμ]
  have hs := weighted_digit_sum_add_smul_gram (D := D) (admissible_complement_window_at_level η l) (admissible_window_at_level η l) 1 hL
  rw [complementSum, windowSum, ← hs.1, hs.2.2, ← weighted_digit_sum_one_eq_partition hL]
  constructor
  · congr 1
    funext i μ
    rcases hZeroOrOne μ with h0 | h0 <;> simp [h0]
  · exact Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (ae_of_all _ fun μ => by
      rcases hZeroOrOne μ with h0 | h0 <;> simp [h0])
variable {n : ℕ} {E E' : SampleDomain → ZMod (p ^ (n + 1))} (hE : Uniform2 (pair2 E E'))
private def digitwiseAdd (E E' : SampleDomain → ZMod (p ^ (n + 1))) : SampleDomain → ZMod (p ^ (n + 1)) :=
  digitwiseProjectiveForm E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem digitwise_add_comm (E E' : SampleDomain → ZMod (p ^ (n + 1))) : digitwiseAdd E E' = digitwiseAdd E' E := by
  funext ω
  simp [digitwiseAdd, digitwiseProjectiveForm, digitwiseLinearCombination, digitLinearCombination, ratio_scalar_descends, projectiveMatrix, ZMod.val_one, add_comm]
include hE
omit [W.IsDense] in
private theorem nondegenerate_digitwise_add_pairs : Uniform2 (pair2 (digitwiseAdd E E') E') ∧ Uniform2 (pair2 (digitwiseAdd E E') E) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hE
  refine ⟨nondegenerate_digitwise_projective_pair ((1 : ZMod p) : OnePoint (ZMod p)) hE, ?_⟩
  rw [digitwise_add_comm]
  exact nondegenerate_digitwise_projective_pair ((1 : ZMod p) : OnePoint (ZMod p)) (nondegenerate_pair_iff.2 ⟨h₂, h₁, h₁₂.symm⟩)
private theorem family_residue_sum_digitwise_add : familyResidueSum W _ ![E, E'] = familyResidueSum W _ ![digitwiseAdd E E', E] := by
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hE
  rw [digitwise_add_comm]
  refine Eq.trans ?_ (SamePrefixFibres.familyPrefixPartitionSum_flat (W := W)
    (same_residue_partitions_projective_pair E' E ((1 : ZMod p) : OnePoint (ZMod p)))
    (nondegenerate_fin_two_iff_pair.2 (nondegenerate_pair_iff.2 ⟨h₂, h₁, h₁₂.symm⟩))).symm
  unfold familyResidueSum
  rw [cone_sum_fin_two, cone_sum_fin_two]
  exact box_comm _ _
private theorem exists_orthogonal_window_opposite {𝒦 : Set W.M.F} (hCone5 : IsDigitSupportFlat D ![E, E'] 𝒦) :
    ∃ Y', windowSum D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, Invariant2 E x → MetricCone.Orthogonal2 (windowSum D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, MetricCone.Orthogonal2 (windowSum D η l _ E') Y' x) ∧
    MetricCone.Orthogonal2 (windowSum D η l _ E') Y' (complementSum D η l _ (digitwiseAdd E E')) := by
  obtain ⟨T, -, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := nondegenerate_pair_iff.1 (nondegenerate_digitwise_add_pairs hE).1
  have hPolarFamily2 : EquivariantPolarFamily (windowSum D η l (n + 1)) := equivariant_polar_weighted_digit_sum (admissible_window_at_level η l)
  have hEquivariant6 : EquivariantPolarFamily (complementSum D η l (n + 1)) := equivariant_polar_weighted_digit_sum (admissible_complement_window_at_level η l)
  have ker : ∀ ω ω', pair2 E E' ω = pair2 E E' ω' ↔
      pair2 (digitwiseAdd E E') E' ω = pair2 (digitwiseAdd E E') E' ω' := fun ω ω' => by
    have := (same_residue_partitions_projective_pair E E' (1 : ZMod p)).nsmul_eq_zero_of_mem_kernel ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, InFixedPolar z ∧ B.On2 z := fun z hz => ⟨hCone5.outputNode z hz,
    ((hCone5.fix z hz).mono (Z' := pair2 E E') fun ω ω' e =>
      funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have hWindowEMem : windowSum D η l _ E ∈ 𝒦 := hCone5.digitWeightedSum (admissible_window_at_level η l) 0
  have hWindowEPrimeMem : windowSum D η l _ E' ∈ 𝒦 := hCone5.digitWeightedSum (admissible_window_at_level η l) 1
  have hComplementEMem : complementSum D η l _ E ∈ 𝒦 := hCone5.digitWeightedSum (admissible_complement_window_at_level η l) 0
  have hComplementEPrimeMem : complementSum D η l _ E' ∈ 𝒦 := hCone5.digitWeightedSum (admissible_complement_window_at_level η l) 1
  have mF : partitionValue W E ∈ 𝒦 := (complement_window_sum_and_gram_zero (D := D) (η := η) (l := l) h₁).1 ▸ hCone5.flat.box _ hComplementEMem _ hWindowEMem
  have hBoxMem2 := hCone5.flat.box _ mF _ hComplementEPrimeMem
  have sum : windowSum D η l _ E' ⊞₂ (partitionValue W E ⊞₂ complementSum D η l _ E') = B.top W := by
    rw [box_comm, hCone5.flat.box_assoc2 mF hComplementEPrimeMem hWindowEPrimeMem, (complement_window_sum_and_gram_zero h₂).1, hB.top, (partitionElement_pair_of_indep h₁₂).1]
  obtain ⟨of_equiv2, -, -, hSumSpec⟩ := composeLeft (on _ hWindowEPrimeMem) (on _ hBoxMem2) sum
  simp only [of_equiv2.compatible_iff_inner_add_eq_zero] at hSumSpec
  have hShearComplement : B.On2 (complementSum D η l _ (digitwiseAdd E E')) :=
    ((hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₃).mono fun ω ω' e => congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge
  refine ⟨_, of_equiv2, fun x hx => (hSumSpec x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (hSumSpec x (on x hx).2).2 ?_, (hSumSpec _ hShearComplement).2 ?_⟩
  · have := inner_box_left_of_compatible x (partitionValue W E) (complementSum D η l _ E')
    rw [inner_comm x (complementSum ..), gram_eq_zero_of_indep h₁₂.symm (hEquivariant6.outputNode _ h₂) (hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₂) hx] at this
    rw [hB.top, (gram_partition_pair_of_indep h₁₂ hx).1, inner_comm x (windowSum ..),
      gram_eq_zero_of_indep h₁₂.symm (hPolarFamily2.outputNode _ h₂) (hPolarFamily2.eqv.perm_apply_eq_of_fixes_torsion h₂) hx]
    linarith
  · rw [← sum, hCone5.flat.add _ hWindowEPrimeMem _ hBoxMem2 _ hx]
  · obtain ⟨subsetK, h'⟩ := exists_digit_support_flat D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_digitwise_add_pairs hE).1)
    have trace_zero_on_real_span : ∀ {Z : SampleDomain → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (digitwiseAdd E E') Z → Invariant2 Z y →
        pairing2 (complementSum D η l _ (digitwiseAdd E E')) y = 0 := fun h => gram_eq_zero_of_indep h (hEquivariant6.outputNode _ h₃) (hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₃)
    have hComplementAdd : complementSum D η l _ (digitwiseAdd E E') ⊞₂ complementSum D η l _ E' = complementSum D η l _ E ⊞₂ complementSum D η l _ E' :=
      weighted_digit_sum_projective_pair _ hE (admissible_complement_window_at_level η l)
    have cS : complementSum D η l _ (digitwiseAdd E E') ∈ subsetK := h'.digitWeightedSum (admissible_complement_window_at_level η l) 0
    have hShearWindowMem : windowSum D η l _ (digitwiseAdd E E') ∈ subsetK := h'.digitWeightedSum (admissible_window_at_level η l) 0
    have top : B.top W = partitionValue W (pair2 (digitwiseAdd E E') E') :=
      hB.top.trans (partitionElement_eq_of_refines (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
    have e₁ : pairing2 (complementSum D η l _ (digitwiseAdd E E')) (B.top W) = norm2 (complementSum D η l _ (digitwiseAdd E E')) ^ 2 := by
      rw [top, (gram_partition_pair_of_indep h₃₂ (hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₃)).1, ← (complement_window_sum_and_gram_zero (D := D) (η := η) (l := l) h₃).1,
        h'.flat.add _ cS _ hShearWindowMem _ cS, inner_self, (complement_window_sum_and_gram_zero h₃).2, add_zero]
    have e₂ := inner_box_left_of_compatible (complementSum D η l _ (digitwiseAdd E E')) (windowSum D η l _ E)
      (complementSum D η l _ (digitwiseAdd E E') ⊞₂ complementSum D η l _ E')
    have e₃ := inner_box_left_of_compatible (complementSum D η l _ (digitwiseAdd E E')) (complementSum D η l _ (digitwiseAdd E E')) (complementSum D η l _ E')
    rw [inner_self, trace_zero_on_real_span h₃₂ (hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₂)] at e₃
    rw [trace_zero_on_real_span (nondegenerate_pair_iff.1 (nondegenerate_digitwise_add_pairs hE).2).2.2 (hPolarFamily2.eqv.perm_apply_eq_of_fixes_torsion h₁)] at e₂
    rw [e₁, trace_zero_on_real_span h₃₂ (hPolarFamily2.eqv.perm_apply_eq_of_fixes_torsion h₂), ← (complement_window_sum_and_gram_zero (D := D) (η := η) (l := l) h₁).1,
      box_comm (complementSum D η l _ E), hCone5.flat.box_assoc2 hWindowEMem hComplementEMem hComplementEPrimeMem, ← hComplementAdd]
    linarith
private theorem window_norm_sq_sum_le_dist_sq (c ϱ t : ℝ≥0) {x : W.M.F} (hx : Invariant2 E x) :
    (norm2 (c • windowSum D η l _ E) - norm2 x) ^ 2 + norm2 (c • complementSum D η l _ (digitwiseAdd E E')) ^ 2 +
      norm2 (ϱ • windowSum D η l _ E') ^ 2 ≤
      dist ((c • complementSum D η l _ (digitwiseAdd E E') ⊞₂ (c • windowSum D η l _ E ⊞₂ ϱ • windowSum D η l _ E'))
        ⊞₂ t • familyResidueSum W _ ![E, E'])
        (x ⊞₂ t • familyResidueSum W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := nondegenerate_pair_iff.1 (nondegenerate_digitwise_add_pairs hE).1
  have h₃₁ := (nondegenerate_pair_iff.1 (nondegenerate_digitwise_add_pairs hE).2).2.2
  have hPolarFamily2 : EquivariantPolarFamily (windowSum D η l (n + 1)) := equivariant_polar_weighted_digit_sum (admissible_window_at_level η l)
  have hEquivariant6 : EquivariantPolarFamily (complementSum D η l (n + 1)) := equivariant_polar_weighted_digit_sum (admissible_complement_window_at_level η l)
  obtain ⟨𝒦, hCone5⟩ := exists_digit_support_flat D (nondegenerate_fin_two_iff_pair.2 hE)
  obtain ⟨Y', of_equiv2, hLiftFixed, hOrthLift, hLiftNorm⟩ := exists_orthogonal_window_opposite (η := η) (l := l) hE hCone5
  have of_equiv2 := smul_box_eq_zero of_equiv2 ϱ
  have hScaledLiftNorm := (hLiftNorm.smul c).smul_left2 ϱ
  have hScaledLiftFixed := ((hLiftFixed _ (hPolarFamily2.eqv.perm_apply_eq_of_fixes_torsion h₁)).smul c).smul_left2 ϱ
  have hScaledOrthLift := ((hOrthLift _ hCone5.familyPrefixPartitionSum_flat).smul t).smul_left2 ϱ
  have hLiftFixedSmulLeft := (hLiftFixed x hx).smul_left2 ϱ
  have hBoxSpec := hScaledLiftNorm.box of_equiv2 hScaledLiftFixed
  have trace_zero_on_real_span : ∀ {Z : SampleDomain → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → Invariant2 Z y →
      pairing2 (ϱ • windowSum D η l _ E') y = 0 := fun h hy => by
    rw [inner_smul_left2, gram_eq_zero_of_indep h.symm (hPolarFamily2.outputNode _ h₂) (hPolarFamily2.eqv.perm_apply_eq_of_fixes_torsion h₂) hy, mul_zero]
  have hSmulFixedRight := (stabilizer_fixed_closed_subcone _).1.smul c _ (hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₃)
  have hSmulFixedLeft := (stabilizer_fixed_closed_subcone _).1.smul c _ (hPolarFamily2.eqv.perm_apply_eq_of_fixes_torsion h₁)
  rw [← MetricCone.Orthogonal2.box_assoc2 of_equiv2 hScaledLiftNorm hScaledLiftFixed, box_comm _ (t • _), ← MetricCone.Orthogonal2.box_assoc2 of_equiv2 hScaledOrthLift hBoxSpec,
    box_comm (t • _), dist_add_sq_of_orthogonal of_equiv2 (hBoxSpec.box of_equiv2 hScaledOrthLift) (hLiftFixedSmulLeft.box of_equiv2 hScaledOrthLift),
    hBoxSpec.inner_box_of_compatible of_equiv2 hScaledOrthLift, hLiftFixedSmulLeft.inner_box_of_compatible of_equiv2 hScaledOrthLift, hScaledLiftNorm.inner_box_of_compatible of_equiv2 hScaledLiftFixed, trace_zero_on_real_span h₃₂ hSmulFixedRight, trace_zero_on_real_span h₁₂ hSmulFixedLeft,
    trace_zero_on_real_span h₁₂ hx, add_zero, sub_self, mul_zero, add_zero, add_le_add_iff_right]
  obtain ⟨subsetK, h'⟩ := exists_digit_support_flat D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_digitwise_add_pairs hE).2)
  have hSmulShearComplementMem : c • complementSum D η l _ (digitwiseAdd E E') ∈ subsetK := h'.flat.smul c _ (h'.digitWeightedSum (admissible_complement_window_at_level η l) 0)
  have hSmulWindowMem : c • windowSum D η l _ E ∈ subsetK := h'.flat.smul c _ (h'.digitWeightedSum (admissible_window_at_level η l) 1)
  have mQ : t • prefixPartitionSum W _ (digitwiseAdd E E') ∈ subsetK := h'.flat.smul t _ (h'.prefixPartitionSum_mem_cone 0)
  have hSmulMemFlat : t • prefixPartitionSum W _ E ∈ subsetK := h'.flat.smul t _ (h'.prefixPartitionSum_mem_cone 1)
  have hSmulPrefixFixedRight := (stabilizer_fixed_closed_subcone _).1.smul t _ (prefix_partition_sum_polar_and_fixed (W := W) h₃).2
  have hSmulPrefixFixedLeft := (stabilizer_fixed_closed_subcone _).1.smul t _ (prefix_partition_sum_polar_and_fixed (W := W) h₁).2
  have split : t • familyResidueSum W _ ![E, E'] = t • prefixPartitionSum W _ (digitwiseAdd E E') ⊞₂ t • prefixPartitionSum W _ E := by
    rw [family_residue_sum_digitwise_add hE, familyResidueSum, cone_sum_fin_two, smul_box]
    rfl
  have hBoxMem := h'.flat.box _ hSmulShearComplementMem _ mQ
  rw [split, h'.flat.box_box_comm2 hSmulShearComplementMem hSmulWindowMem mQ hSmulMemFlat, box_comm x,
    ← (dist_box_and_assoc_of_indep h₃₁ (h'.outputNode _ mQ) hSmulPrefixFixedRight hSmulPrefixFixedLeft hx).2,
    (indep_product_formulas h₃₁ (h'.outputNode _ hBoxMem) (h'.outputNode _ mQ) (h'.outputNode _ (h'.flat.box _ hBoxMem _ mQ))
      ((stabilizer_fixed_closed_subcone _).1.box _ hSmulFixedRight _ hSmulPrefixFixedRight) hSmulPrefixFixedRight ((stabilizer_fixed_closed_subcone _).1.box _ hSmulFixedLeft _ hSmulPrefixFixedLeft)
      ((stabilizer_fixed_closed_subcone _).1.box _ hSmulPrefixFixedLeft _ hx)).1,
    box_comm (c • complementSum ..), dist_comm, dist_self_box, add_comm, add_le_add_iff_left, box_comm,
    ← dist_self_box (t • prefixPartitionSum W _ E) x, ← dist_self_box (t • prefixPartitionSum W _ E) (c • windowSum ..),
    dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2
variable (h : WindowBounds p η l) {G : DigitFamily W (n + 1)} (hG : Good D η l (n + 1) G) {c ϱ : ℝ≥0} (hGammaLe10 : c ≤ ϱ)
include h hG hGammaLe10
private theorem controlled_approx_add_window_split : ControlledApprox (familyResidueSum W _ ![E, E']) (c • partitionValue W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • complementSum D η l _ (digitwiseAdd E E') ⊞₂ (c • windowSum D η l _ E ⊞₂ ϱ • windowSum D η l _ E')) := by
  have hEPrimeNondegenerate := (nondegenerate_pair_iff.1 hE).2.1
  have hFirstNondegenerate := (nondegenerate_pair_iff.1 (nondegenerate_digitwise_add_pairs hE).1).1
  set s1 : OnePoint (ZMod p) := ((1 : ZMod p) : OnePoint (ZMod p)) with hs1
  have hL := (nondegenerate_pair_iff.1 (nondegenerate_shear hE s1).1).1
  have one : ∀ i, isAdmissibleWeight p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => isAdmissibleWeight.const 1
  have hc := controlled_approx_projective_pair (D := D) (s := s1) (γ := c • (fun _ => 1 : ℕ → ℝ → ℝ≥0))
    (γ' := ϱ • (fun _ => windowWeight η l : ℕ → ℝ → ℝ≥0)) (x := c • partitionValue W (projectiveForm E E' s1))
    (y := ϱ • G E') hE (le_trans (by norm_num) h.hSevenLeP4) (fun i => (one i).smul c)
    (fun i => (admissible_window_at_level η l i).smul ϱ) ((stabilizer_fixed_closed_subcone _).1.smul c _ (partitionElement_fixedByStabilizer hL.1))
    ((stabilizer_fixed_closed_subcone E').1.smul ϱ _ (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hEPrimeNondegenerate))
    (by rw [(weighted_digit_sum_add_smul_gram one one c hL).2.1, weighted_digit_sum_one_eq_partition hL]; exact ControlledApprox.refl2 _ _)
    (by
      change ControlledApprox (prefixPartitionSum W _ E') _ (digitWeightedSum D _ _ E')
      rw [(weighted_digit_sum_add_smul_gram (admissible_window_at_level η l) (admissible_window_at_level η l) ϱ hEPrimeNondegenerate).2.1]
      exact (hG.controlled_approx_of_same_point E' hEPrimeNondegenerate).smul ϱ)
  have hAtOneEqAdd : projectiveForm E E' s1 = fun ω => E ω + E' ω :=
    funext fun ω => by simp [hs1, projectiveForm, ZMod.val_one]
  change ControlledApprox _ _ (digitWeightedSum D _ _ (digitwiseAdd E E') ⊞₂ digitWeightedSum D _ _ E') at hc
  rw [(weighted_digit_sum_add_smul_gram one one c hFirstNondegenerate).2.1, weighted_digit_sum_one_eq_partition hFirstNondegenerate,
    (weighted_digit_sum_add_smul_gram (admissible_window_at_level η l) (admissible_window_at_level η l) ϱ hEPrimeNondegenerate).2.1,
    ← (complement_window_sum_and_gram_zero (D := D) (η := η) (l := l) hFirstNondegenerate).1, hAtOneEqAdd] at hc
  refine hc.trans (controlled_approx_of_eq (t := 0) ?_)
  congr 1
  change _ ⊞₂ ϱ • windowSum D η l _ E' = _
  set Y := windowSum D η l (n + 1)
  obtain ⟨K₁, hK₁⟩ := exists_digit_support_flat D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_digitwise_add_pairs hE).1)
  obtain ⟨K₂, hK₂⟩ := exists_digit_support_flat D (nondegenerate_fin_two_iff_pair.2 hE)
  have c₁ : complementSum D η l _ (digitwiseAdd E E') ∈ K₁ := (hK₁.weighted_digit_sums_mem (admissible_complement_window_at_level η l)).1
  have y₁ : Y (digitwiseAdd E E') ∈ K₁ ∧ Y E' ∈ K₁ := hK₁.weighted_digit_sums_mem (admissible_window_at_level η l)
  have y₂ : Y E ∈ K₂ ∧ Y E' ∈ K₂ := hK₂.weighted_digit_sums_mem (admissible_window_at_level η l)
  have hWindowAdd : Y (digitwiseAdd E E') ⊞₂ Y E' = Y E ⊞₂ Y E' := weighted_digit_sum_projective_pair s1 hE (admissible_window_at_level η l)
  have split : ϱ • Y E' = c • Y E' ⊞₂ (ϱ - c) • Y E' := by
    rw [smul_box_smul_same, add_tsub_cancel_of_le hGammaLe10]
  have k₁ := hK₁.flat
  have k₂ := hK₂.flat
  rw [split, smul_box, k₁.box_assoc2 (k₁.smul c _ c₁) (k₁.smul c _ y₁.1)
      (k₁.box _ (k₁.smul c _ y₁.2) _ (k₁.smul _ _ y₁.2)),
    ← k₁.box_assoc2 (k₁.smul c _ y₁.1) (k₁.smul c _ y₁.2) (k₁.smul _ _ y₁.2), ← smul_box c, hWindowAdd,
    smul_box c, k₂.box_assoc2 (k₂.smul c _ y₂.1) (k₂.smul c _ y₂.2) (k₂.smul _ _ y₂.2)]
theorem Good.gram_partition_add_growth_le {x : W.M.F} (hx : Invariant2 E x) :
    pairing2 (c • partitionValue W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ norm2 (c • G E) * norm2 x := by
  obtain ⟨u, hu⟩ : ∃ u, u = c • partitionValue W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' := ⟨_, rfl⟩
  have hN := controlled_approx_add_window_split hE h hG hGammaLe10
  rw [← hu] at hN ⊢
  rw [normOf_smul c, (hG.controlled_approx_of_same_point E (nondegenerate_pair_iff.1 hE).1).extendedGroupLaw.2.1, ← normOf_smul c]
  set a := norm2 (c • windowSum D η l _ E)
  have key : ∀ y, Invariant2 E y → (a - norm2 y) ^ 2 ≤ dist u y ^ 2 :=
    fun y hy => (Real.sq_sqrt (sq_nonneg _)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((le_ciInf fun t => (Real.sqrt_le_sqrt ((window_norm_sq_sum_le_dist_sq hE c ϱ t hy).trans'
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)))).trans
        (Real.sqrt_sq dist_nonneg).le).trans ((hN.asymptotic_dist_eq_map_dist y).symm.le.trans (asymptotic_dist_le_dist _ _ _))) 2)
  by_contra! hlt
  have hδ : 0 < 2 * (pairing2 u x - a * norm2 x) := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) * (2 * (pairing2 u x - a * norm2 x)) = norm2 u ^ 2 + 1 :=
    ⟨⟨_, div_nonneg (by positivity) hδ.le⟩, div_mul_cancel₀ _ hδ.ne'⟩
  have k := key (s • x) ((stabilizer_fixed_closed_subcone E).1.smul s x hx)
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul s x, inner_smul_right2 s u x] at k
  nlinarith [k, hs, sq_nonneg a]
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
