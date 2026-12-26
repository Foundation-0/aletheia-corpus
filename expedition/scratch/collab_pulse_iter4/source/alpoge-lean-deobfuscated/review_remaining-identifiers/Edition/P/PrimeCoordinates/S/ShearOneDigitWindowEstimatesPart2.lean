/- Reading edition
Introduces the unit shear of two digit-valued coordinates and shows it is symmetric and
nondegenerate. Derives distance and controlled approximation estimates for complement and
window digit sums used in growth function arguments.
-/

module

public import P.PrimeCoordinates.S.ShearMatricesAndProjectivePencilsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

private theorem dist_box_sq_of_orth {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
    {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : MetricCone.Orthogonal2 n n' a) (hb : MetricCone.Orthogonal2 n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + norm2 n ^ 2 + 2 * (pairing2 n a - pairing2 n b) := by
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, inner_comm (a ⊞₂ n) b, MetricCone.Orthogonal2.inner_box_left_of_compatible h ha hb, inner_comm b a,
    inner_comm b n, inner_comm a n]
  ring
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ}

private theorem window_admissible_const (η l : ℝ) (_ : ℕ) : isAdmissibleWeight p (windowIndicator η l) := by
  exact window_indicator_admissible η l
private theorem complement_admissible_const (η l : ℝ) (_ : ℕ) : isAdmissibleWeight p (1 - windowIndicator η l) := by
  exact (isAdmissibleWeight.const (p := p) 1).sub2 (window_indicator_admissible (p := p) η l).1
private theorem complement_add_window {j : ℕ} {L : SampleDomain → ZMod (p ^ j)} (hL : Uniform2 L) :
    complementDigitSum D η l j L ⊞₂ windowDigitSum D η l j L = partitionValue W L ∧ pairing2 (complementDigitSum D η l j L) (windowDigitSum D η l j L) = 0 := by
  have hZeroOrOne : ∀ μ, windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := fun μ => by
    by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, hμ]
  have hs := weighted_digit_sum_linear_and_gram (D := D) (complement_admissible_const η l) (window_admissible_const η l) 1 hL
  rw [complementDigitSum, windowDigitSum, ← hs.1, hs.2.2, ← weighted_digit_sum_one hL]
  constructor
  · congr 1
    funext i μ
    rcases hZeroOrOne μ with h0 | h0 <;> simp [h0]
  · exact Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (ae_of_all _ fun μ => by
      rcases hZeroOrOne μ with h0 | h0 <;> simp [h0])
variable {n : ℕ} {E E' : SampleDomain → ZMod (p ^ (n + 1))} (hE : Uniform2 (pair2 E E'))
private def shearOne (E E' : SampleDomain → ZMod (p ^ (n + 1))) : SampleDomain → ZMod (p ^ (n + 1)) :=
  shearCombination E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem shearOne_comm (E E' : SampleDomain → ZMod (p ^ (n + 1))) : shearOne E E' = shearOne E' E := by
  funext ω
  simp [shearOne, shearCombination, digitwiseLinearCombination, digitLinearCombination, ratio_scalar_descends, shearMatrix2, ZMod.val_one, add_comm]
include hE
omit [W.IsDense] in
private theorem nondegenerate_shearOne_pairs : Uniform2 (pair2 (shearOne E E') E') ∧ Uniform2 (pair2 (shearOne E E') E) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hE
  refine ⟨nondegenerate_shear_pair ((1 : ZMod p) : OnePoint (ZMod p)) hE, ?_⟩
  rw [shearOne_comm]
  exact nondegenerate_shear_pair ((1 : ZMod p) : OnePoint (ZMod p)) (nondegenerate_pair_iff.2 ⟨h₂, h₁, h₁₂.symm⟩)
private theorem prefixSum_shearOne : familyPrefixPartitionSum W _ ![E, E'] = familyPrefixPartitionSum W _ ![shearOne E E', E] := by
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hE
  rw [shearOne_comm]
  refine Eq.trans ?_ (SameResiduePartitions.family_residue_sum_mem (W := W)
    (shear_preserves_digits E' E ((1 : ZMod p) : OnePoint (ZMod p)))
    (nondegenerate_fin_two_iff_pair.2 (nondegenerate_pair_iff.2 ⟨h₂, h₁, h₁₂.symm⟩))).symm
  unfold familyPrefixPartitionSum
  rw [cone_sum_fin_two, cone_sum_fin_two]
  exact box_comm _ _
private theorem exists_window_opposite {𝒦 : Set W.M.F} (hCone5 : DigitFlatSubcone D ![E, E'] 𝒦) :
    ∃ Y', windowDigitSum D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, Invariant2 E x → MetricCone.Orthogonal2 (windowDigitSum D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, MetricCone.Orthogonal2 (windowDigitSum D η l _ E') Y' x) ∧
    MetricCone.Orthogonal2 (windowDigitSum D η l _ E') Y' (complementDigitSum D η l _ (shearOne E E')) := by
  obtain ⟨T, -, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := nondegenerate_pair_iff.1 (nondegenerate_shearOne_pairs hE).1
  have hSymm : EquivariantPolarFamily (windowDigitSum D η l (n + 1)) := weighted_digit_sum_symmetric (window_admissible_const η l)
  have hEquivariant6 : EquivariantPolarFamily (complementDigitSum D η l (n + 1)) := weighted_digit_sum_symmetric (complement_admissible_const η l)
  have ker : ∀ ω ω', pair2 E E' ω = pair2 E E' ω' ↔
      pair2 (shearOne E E') E' ω = pair2 (shearOne E E') E' ω' := fun ω ω' => by
    have := (shear_preserves_digits E E' (1 : ZMod p)).nsmul_eq_zero_of_mem_kernel ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, InFixedPolar z ∧ B.On2 z := fun z hz => ⟨hCone5.outputNode z hz,
    ((hCone5.fix z hz).mono (Z' := pair2 E E') fun ω ω' e =>
      funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have hWindowEMem : windowDigitSum D η l _ E ∈ 𝒦 := hCone5.weighted_digit_sum_mem (window_admissible_const η l) 0
  have hWindowEPrimeMem : windowDigitSum D η l _ E' ∈ 𝒦 := hCone5.weighted_digit_sum_mem (window_admissible_const η l) 1
  have hComplementEMem : complementDigitSum D η l _ E ∈ 𝒦 := hCone5.weighted_digit_sum_mem (complement_admissible_const η l) 0
  have hComplementEPrimeMem : complementDigitSum D η l _ E' ∈ 𝒦 := hCone5.weighted_digit_sum_mem (complement_admissible_const η l) 1
  have mF : partitionValue W E ∈ 𝒦 := (complement_add_window (D := D) (η := η) (l := l) h₁).1 ▸ hCone5.flat.box _ hComplementEMem _ hWindowEMem
  have hBoxMem2 := hCone5.flat.box _ mF _ hComplementEPrimeMem
  have sum : windowDigitSum D η l _ E' ⊞₂ (partitionValue W E ⊞₂ complementDigitSum D η l _ E') = B.top W := by
    rw [box_comm, hCone5.flat.box_assoc2 mF hComplementEPrimeMem hWindowEPrimeMem, (complement_add_window h₂).1, hB.top, (partitionElement_pair_of_indep h₁₂).1]
  obtain ⟨of_equiv2, -, -, hSumSpec⟩ := composeLeft (on _ hWindowEPrimeMem) (on _ hBoxMem2) sum
  simp only [of_equiv2.compatible_iff_inner_add_eq_zero] at hSumSpec
  have hShearComplement : B.On2 (complementDigitSum D η l _ (shearOne E E')) :=
    ((hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₃).mono fun ω ω' e => congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge
  refine ⟨_, of_equiv2, fun x hx => (hSumSpec x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (hSumSpec x (on x hx).2).2 ?_, (hSumSpec _ hShearComplement).2 ?_⟩
  · have := inner_box_left_of_compatible x (partitionValue W E) (complementDigitSum D η l _ E')
    rw [inner_comm x (complementDigitSum ..), gram_eq_zero_of_indep h₁₂.symm (hEquivariant6.outputNode _ h₂) (hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₂) hx] at this
    rw [hB.top, (gram_pair_of_indep_fixed h₁₂ hx).1, inner_comm x (windowDigitSum ..),
      gram_eq_zero_of_indep h₁₂.symm (hSymm.outputNode _ h₂) (hSymm.eqv.perm_apply_eq_of_fixes_torsion h₂) hx]
    linarith
  · rw [← sum, hCone5.flat.add _ hWindowEPrimeMem _ hBoxMem2 _ hx]
  · obtain ⟨subsetK, h'⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_shearOne_pairs hE).1)
    have trace_zero_on_real_span : ∀ {Z : SampleDomain → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (shearOne E E') Z → Invariant2 Z y →
        pairing2 (complementDigitSum D η l _ (shearOne E E')) y = 0 := fun h => gram_eq_zero_of_indep h (hEquivariant6.outputNode _ h₃) (hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₃)
    have hComplementShear : complementDigitSum D η l _ (shearOne E E') ⊞₂ complementDigitSum D η l _ E' = complementDigitSum D η l _ E ⊞₂ complementDigitSum D η l _ E' :=
      digitSum_shear_box _ hE (complement_admissible_const η l)
    have cS : complementDigitSum D η l _ (shearOne E E') ∈ subsetK := h'.weighted_digit_sum_mem (complement_admissible_const η l) 0
    have hShearWindowMem : windowDigitSum D η l _ (shearOne E E') ∈ subsetK := h'.weighted_digit_sum_mem (window_admissible_const η l) 0
    have top : B.top W = partitionValue W (pair2 (shearOne E E') E') :=
      hB.top.trans (partitionElement_eq_of_refines (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
    have e₁ : pairing2 (complementDigitSum D η l _ (shearOne E E')) (B.top W) = norm2 (complementDigitSum D η l _ (shearOne E E')) ^ 2 := by
      rw [top, (gram_pair_of_indep_fixed h₃₂ (hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₃)).1, ← (complement_add_window (D := D) (η := η) (l := l) h₃).1,
        h'.flat.add _ cS _ hShearWindowMem _ cS, inner_self, (complement_add_window h₃).2, add_zero]
    have e₂ := inner_box_left_of_compatible (complementDigitSum D η l _ (shearOne E E')) (windowDigitSum D η l _ E)
      (complementDigitSum D η l _ (shearOne E E') ⊞₂ complementDigitSum D η l _ E')
    have e₃ := inner_box_left_of_compatible (complementDigitSum D η l _ (shearOne E E')) (complementDigitSum D η l _ (shearOne E E')) (complementDigitSum D η l _ E')
    rw [inner_self, trace_zero_on_real_span h₃₂ (hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₂)] at e₃
    rw [trace_zero_on_real_span (nondegenerate_pair_iff.1 (nondegenerate_shearOne_pairs hE).2).2.2 (hSymm.eqv.perm_apply_eq_of_fixes_torsion h₁)] at e₂
    rw [e₁, trace_zero_on_real_span h₃₂ (hSymm.eqv.perm_apply_eq_of_fixes_torsion h₂), ← (complement_add_window (D := D) (η := η) (l := l) h₁).1,
      box_comm (complementDigitSum D η l _ E), hCone5.flat.box_assoc2 hWindowEMem hComplementEMem hComplementEPrimeMem, ← hComplementShear]
    linarith
private theorem dist_sq_lower_bound (c ϱ t : ℝ≥0) {x : W.M.F} (hx : Invariant2 E x) :
    (norm2 (c • windowDigitSum D η l _ E) - norm2 x) ^ 2 + norm2 (c • complementDigitSum D η l _ (shearOne E E')) ^ 2 +
      norm2 (ϱ • windowDigitSum D η l _ E') ^ 2 ≤
      dist ((c • complementDigitSum D η l _ (shearOne E E') ⊞₂ (c • windowDigitSum D η l _ E ⊞₂ ϱ • windowDigitSum D η l _ E'))
        ⊞₂ t • familyPrefixPartitionSum W _ ![E, E'])
        (x ⊞₂ t • familyPrefixPartitionSum W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := nondegenerate_pair_iff.1 (nondegenerate_shearOne_pairs hE).1
  have h₃₁ := (nondegenerate_pair_iff.1 (nondegenerate_shearOne_pairs hE).2).2.2
  have hSymm : EquivariantPolarFamily (windowDigitSum D η l (n + 1)) := weighted_digit_sum_symmetric (window_admissible_const η l)
  have hEquivariant6 : EquivariantPolarFamily (complementDigitSum D η l (n + 1)) := weighted_digit_sum_symmetric (complement_admissible_const η l)
  obtain ⟨𝒦, hCone5⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 hE)
  obtain ⟨Y', of_equiv2, hLiftFixed, hOrthLift, hLiftNorm⟩ := exists_window_opposite (η := η) (l := l) hE hCone5
  have of_equiv2 := smul_box_eq_zero of_equiv2 ϱ
  have hScaledLiftNorm := (hLiftNorm.smul c).smul_left2 ϱ
  have hScaledLiftFixed := ((hLiftFixed _ (hSymm.eqv.perm_apply_eq_of_fixes_torsion h₁)).smul c).smul_left2 ϱ
  have hScaledOrthLift := ((hOrthLift _ hCone5.family_residue_sum_mem).smul t).smul_left2 ϱ
  have hLiftFixedSmulLeft := (hLiftFixed x hx).smul_left2 ϱ
  have hBoxSpec := hScaledLiftNorm.box of_equiv2 hScaledLiftFixed
  have trace_zero_on_real_span : ∀ {Z : SampleDomain → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → Invariant2 Z y →
      pairing2 (ϱ • windowDigitSum D η l _ E') y = 0 := fun h hy => by
    rw [inner_smul_left2, gram_eq_zero_of_indep h.symm (hSymm.outputNode _ h₂) (hSymm.eqv.perm_apply_eq_of_fixes_torsion h₂) hy, mul_zero]
  have hSmulFixedRight := (stabilizer_fixed_closed_subcone _).1.smul c _ (hEquivariant6.eqv.perm_apply_eq_of_fixes_torsion h₃)
  have hSmulFixedLeft := (stabilizer_fixed_closed_subcone _).1.smul c _ (hSymm.eqv.perm_apply_eq_of_fixes_torsion h₁)
  rw [← MetricCone.Orthogonal2.box_assoc2 of_equiv2 hScaledLiftNorm hScaledLiftFixed, box_comm _ (t • _), ← MetricCone.Orthogonal2.box_assoc2 of_equiv2 hScaledOrthLift hBoxSpec,
    box_comm (t • _), dist_box_sq_of_orth of_equiv2 (hBoxSpec.box of_equiv2 hScaledOrthLift) (hLiftFixedSmulLeft.box of_equiv2 hScaledOrthLift),
    hBoxSpec.inner_box_of_compatible of_equiv2 hScaledOrthLift, hLiftFixedSmulLeft.inner_box_of_compatible of_equiv2 hScaledOrthLift, hScaledLiftNorm.inner_box_of_compatible of_equiv2 hScaledLiftFixed, trace_zero_on_real_span h₃₂ hSmulFixedRight, trace_zero_on_real_span h₁₂ hSmulFixedLeft,
    trace_zero_on_real_span h₁₂ hx, add_zero, sub_self, mul_zero, add_zero, add_le_add_iff_right]
  obtain ⟨subsetK, h'⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_shearOne_pairs hE).2)
  have hSmulShearComplementMem : c • complementDigitSum D η l _ (shearOne E E') ∈ subsetK := h'.flat.smul c _ (h'.weighted_digit_sum_mem (complement_admissible_const η l) 0)
  have hSmulWindowMem : c • windowDigitSum D η l _ E ∈ subsetK := h'.flat.smul c _ (h'.weighted_digit_sum_mem (window_admissible_const η l) 1)
  have mQ : t • prefixPartitionSum W _ (shearOne E E') ∈ subsetK := h'.flat.smul t _ (h'.jetFiltration2 0)
  have hSmulMemFlat : t • prefixPartitionSum W _ E ∈ subsetK := h'.flat.smul t _ (h'.jetFiltration2 1)
  have hSmulPrefixFixedRight := (stabilizer_fixed_closed_subcone _).1.smul t _ (prefix_sum_fixed_polar_and_stabilized (W := W) h₃).2
  have hSmulPrefixFixedLeft := (stabilizer_fixed_closed_subcone _).1.smul t _ (prefix_sum_fixed_polar_and_stabilized (W := W) h₁).2
  have split : t • familyPrefixPartitionSum W _ ![E, E'] = t • prefixPartitionSum W _ (shearOne E E') ⊞₂ t • prefixPartitionSum W _ E := by
    rw [prefixSum_shearOne hE, familyPrefixPartitionSum, cone_sum_fin_two, smul_box]
    rfl
  have hBoxMem := h'.flat.box _ hSmulShearComplementMem _ mQ
  rw [split, h'.flat.box_box_comm2 hSmulShearComplementMem hSmulWindowMem mQ hSmulMemFlat, box_comm x,
    ← (dist_box_and_assoc_of_indep h₃₁ (h'.outputNode _ mQ) hSmulPrefixFixedRight hSmulPrefixFixedLeft hx).2,
    (indep_product_formulas h₃₁ (h'.outputNode _ hBoxMem) (h'.outputNode _ mQ) (h'.outputNode _ (h'.flat.box _ hBoxMem _ mQ))
      ((stabilizer_fixed_closed_subcone _).1.box _ hSmulFixedRight _ hSmulPrefixFixedRight) hSmulPrefixFixedRight ((stabilizer_fixed_closed_subcone _).1.box _ hSmulFixedLeft _ hSmulPrefixFixedLeft)
      ((stabilizer_fixed_closed_subcone _).1.box _ hSmulPrefixFixedLeft _ hx)).1,
    box_comm (c • complementDigitSum ..), dist_comm, dist_self_box, add_comm, add_le_add_iff_left, box_comm,
    ← dist_self_box (t • prefixPartitionSum W _ E) x, ← dist_self_box (t • prefixPartitionSum W _ E) (c • windowDigitSum ..),
    dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2
variable (h : WindowParameterBounds p η l) {G : LevelFunction W (n + 1)} (hG : Good D η l (n + 1) G) {c ϱ : ℝ≥0} (hGammaLe10 : c ≤ ϱ)
include h hG hGammaLe10
private theorem controlled_shear_combination : ControlledApprox (familyPrefixPartitionSum W _ ![E, E']) (c • partitionValue W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • complementDigitSum D η l _ (shearOne E E') ⊞₂ (c • windowDigitSum D η l _ E ⊞₂ ϱ • windowDigitSum D η l _ E')) := by
  have hEPrimeNondegenerate := (nondegenerate_pair_iff.1 hE).2.1
  have hFirstNondegenerate := (nondegenerate_pair_iff.1 (nondegenerate_shearOne_pairs hE).1).1
  set s1 : OnePoint (ZMod p) := ((1 : ZMod p) : OnePoint (ZMod p)) with hs1
  have hL := (nondegenerate_pair_iff.1 (nondegenerate_shear hE s1).1).1
  have one : ∀ i, isAdmissibleWeight p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => isAdmissibleWeight.const 1
  have hc := controlled_box_shear (D := D) (s := s1) (γ := c • (fun _ => 1 : ℕ → ℝ → ℝ≥0))
    (γ' := ϱ • (fun _ => windowIndicator η l : ℕ → ℝ → ℝ≥0)) (x := c • partitionValue W (projectiveForm E E' s1))
    (y := ϱ • G E') hE (le_trans (by norm_num) h.hScaledBound8) (fun i => (one i).smul c)
    (fun i => (window_admissible_const η l i).smul ϱ) ((stabilizer_fixed_closed_subcone _).1.smul c _ (partitionElement_fixedByStabilizer hL.1))
    ((stabilizer_fixed_closed_subcone E').1.smul ϱ _ (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hEPrimeNondegenerate))
    (by rw [(weighted_digit_sum_linear_and_gram one one c hL).2.1, weighted_digit_sum_one hL]; exact ControlledApprox.refl2 _ _)
    (by
      change ControlledApprox (prefixPartitionSum W _ E') _ (weighted_digit_sum_mem D _ _ E')
      rw [(weighted_digit_sum_linear_and_gram (window_admissible_const η l) (window_admissible_const η l) ϱ hEPrimeNondegenerate).2.1]
      exact (hG.controlled_approx_of_same_point E' hEPrimeNondegenerate).smul ϱ)
  have hAtOneEqAdd : projectiveForm E E' s1 = fun ω => E ω + E' ω :=
    funext fun ω => by simp [hs1, projectiveForm, ZMod.val_one]
  change ControlledApprox _ _ (weighted_digit_sum_mem D _ _ (shearOne E E') ⊞₂ weighted_digit_sum_mem D _ _ E') at hc
  rw [(weighted_digit_sum_linear_and_gram one one c hFirstNondegenerate).2.1, weighted_digit_sum_one hFirstNondegenerate,
    (weighted_digit_sum_linear_and_gram (window_admissible_const η l) (window_admissible_const η l) ϱ hEPrimeNondegenerate).2.1,
    ← (complement_add_window (D := D) (η := η) (l := l) hFirstNondegenerate).1, hAtOneEqAdd] at hc
  refine hc.trans (controlled_approx_of_eq (t := 0) ?_)
  congr 1
  change _ ⊞₂ ϱ • windowDigitSum D η l _ E' = _
  set Y := windowDigitSum D η l (n + 1)
  obtain ⟨K₁, hK₁⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_shearOne_pairs hE).1)
  obtain ⟨K₂, hK₂⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 hE)
  have c₁ : complementDigitSum D η l _ (shearOne E E') ∈ K₁ := (hK₁.digitFlat_mem_pair (complement_admissible_const η l)).1
  have y₁ : Y (shearOne E E') ∈ K₁ ∧ Y E' ∈ K₁ := hK₁.digitFlat_mem_pair (window_admissible_const η l)
  have y₂ : Y E ∈ K₂ ∧ Y E' ∈ K₂ := hK₂.digitFlat_mem_pair (window_admissible_const η l)
  have hWindowShear : Y (shearOne E E') ⊞₂ Y E' = Y E ⊞₂ Y E' := digitSum_shear_box s1 hE (window_admissible_const η l)
  have split : ϱ • Y E' = c • Y E' ⊞₂ (ϱ - c) • Y E' := by
    rw [smul_box_smul_same, add_tsub_cancel_of_le hGammaLe10]
  have k₁ := hK₁.flat
  have k₂ := hK₂.flat
  rw [split, smul_box, k₁.box_assoc2 (k₁.smul c _ c₁) (k₁.smul c _ y₁.1)
      (k₁.box _ (k₁.smul c _ y₁.2) _ (k₁.smul _ _ y₁.2)),
    ← k₁.box_assoc2 (k₁.smul c _ y₁.1) (k₁.smul c _ y₁.2) (k₁.smul _ _ y₁.2), ← smul_box c, hWindowShear,
    smul_box c, k₂.box_assoc2 (k₂.smul c _ y₂.1) (k₂.smul c _ y₂.2) (k₂.smul _ _ y₂.2)]
theorem Good.gram_le_norm_mul_norm {x : W.M.F} (hx : Invariant2 E x) :
    pairing2 (c • partitionValue W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ norm2 (c • G E) * norm2 x := by
  obtain ⟨u, hu⟩ : ∃ u, u = c • partitionValue W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' := ⟨_, rfl⟩
  have hN := controlled_shear_combination hE h hG hGammaLe10
  rw [← hu] at hN ⊢
  rw [normOf_smul c, (hG.controlled_approx_of_same_point E (nondegenerate_pair_iff.1 hE).1).extendedGroupLaw.2.1, ← normOf_smul c]
  set a := norm2 (c • windowDigitSum D η l _ E)
  have key : ∀ y, Invariant2 E y → (a - norm2 y) ^ 2 ≤ dist u y ^ 2 :=
    fun y hy => (Real.sq_sqrt (sq_nonneg _)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((le_ciInf fun t => (Real.sqrt_le_sqrt ((dist_sq_lower_bound hE c ϱ t hy).trans'
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)))).trans
        (Real.sqrt_sq dist_nonneg).le).trans ((hN.asymptotic_dist_eq_map_dist y).symm.le.trans (asymptotic_dist_le_dist _ _ _))) 2)
  by_contra! hlt
  have hδ : 0 < 2 * (pairing2 u x - a * norm2 x) := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) * (2 * (pairing2 u x - a * norm2 x)) = norm2 u ^ 2 + 1 :=
    ⟨⟨_, div_nonneg (by positivity) hδ.le⟩, div_mul_cancel₀ _ hδ.ne'⟩
  have k := key (s • x) ((stabilizer_fixed_closed_subcone E).1.smul s x hx)
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul s x, inner_smul_right2 s u x] at k
  nlinarith [k, hs, sq_nonneg a]
end AuxiliaryTheory.PrimeCoordinates
