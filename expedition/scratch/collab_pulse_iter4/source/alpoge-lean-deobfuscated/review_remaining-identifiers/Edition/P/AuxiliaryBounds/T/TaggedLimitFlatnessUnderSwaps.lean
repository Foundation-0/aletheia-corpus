/- Reading edition
Combines admissible coordinate forms, cancellation, renaming of disjoint coordinate sets
and explicit swap and shear group elements to show that tagged matrix limits are polar,
stabilizer-fixed and flat under these moves.
-/

module

public import P.AuxiliaryBounds.L.LimitPairNormAndTargetBounds

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.GroupAction2
export _root_.AuxiliaryTheory.PrimeCoordinates.GroupAction2 (toFiltration3)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.GroupAction2
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (On2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
export _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions (smul_eq_of_on copySupport_adapted_iff copySupport_on_iff)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (dist_box_and_assoc_of_adapted)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ} {D : WeightedSupportData W} {G : DigitFamily W j}

section TransportedFamily
variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {B : TransportedFamily p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : CoordSpace p}
theorem isAdmissibleForm_lapply (i : ℕ) : IsAdmissibleForm p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, (eventually_ne_atTop i).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun h (Finsupp.single i 1)
  · simp [e, Finsupp.single_apply, hn.symm]
theorem orthogonal_F_H_lapply_of_cancelled (hγ : isAdmissibleWeight p γ) (hy : B.isCancelledAll y) {i : ℕ} (hd : d i ≠ 0) :
    MetricCone.Orthogonal2 (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  ((B.of_equiv2 hγ (isAdmissibleForm_lapply i) hd).compatible_iff_inner_add_eq_zero y).1 ((hy.weight3 hγ).2.2 d _ (isAdmissibleForm_lapply i) hd)
theorem box_right_comm_of_cancelled (hγ : isAdmissibleWeight p γ) (hy : B.isCancelledAll y) (hy' : B.isCancelledAll y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h0
    exact hd (Finsupp.ext h0)
  have o := B.of_equiv2 hγ (isAdmissibleForm_lapply i) hi
  rw [box_comm _ y', ← MetricCone.Orthogonal2.box_assoc2 o (orthogonal_F_H_lapply_of_cancelled hγ hy' hi) (orthogonal_F_H_lapply_of_cancelled hγ hy hi),
    box_comm y' y]
theorem box_interchange_of_independent_pair (hγ : isAdmissibleWeight p γ) (hy : B.isCancelledAll y) (hy' : B.isCancelledAll y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have hDPrimeNeZero : d' ≠ 0 := by simpa using ind.ne_zero 1
  have o := B.of_equiv2 hγ (isAdmissibleForm_lapply i) hd
  have q : MetricCone.Orthogonal2 (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [MetricCone.Orthogonal2, inner_comm, B.gram_F_F_indep hγ hγ ind,
      B.gram_F_H_of_eq_zero hγ hγ (isAdmissibleForm_lapply i) hDPrimeNeZero (by simpa using hd'), add_zero]
  have hz := MetricCone.Orthogonal2.box o (orthogonal_F_H_lapply_of_cancelled hγ hy' hd) q
  have hBoxOrthogonal := MetricCone.Orthogonal2.box o (orthogonal_F_H_lapply_of_cancelled hγ hy' hd) (orthogonal_F_H_lapply_of_cancelled hγ hy hd)
  rw [box_comm (y ⊞₂ B.F γ d), ← MetricCone.Orthogonal2.box_assoc2 o hz (orthogonal_F_H_lapply_of_cancelled hγ hy hd),
    box_right_comm_of_cancelled hγ hy' hy hDPrimeNeZero, MetricCone.Orthogonal2.box_assoc2 o hBoxOrthogonal q, box_comm y' y, box_comm (B.F γ d')]
end TransportedFamily

private theorem agreeOff_iff2 {I : Finset CoordSlot} {a b : SampleDomain} : agreeOff I a b ↔ ∀ n ∉ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩
private theorem agreeOn_iff2 {I : Finset CoordSlot} {a b : SampleDomain} : agreeOn I a b ↔ ∀ n ∈ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem renaming_union {γ : RenamingGroup} {J : Finset CoordSlot} (hγ : Renaming γ.1 J) (I : Finset CoordSlot) :
    Renaming γ.1 (J ∪ I) := by
  refine ⟨fun ω => agreeOff_iff2.2 fun n hn =>
    agreeOff_iff2.1 (hγ.1 ω) n fun h => hn (Finset.mem_union_left _ h),
    fun ω ω' e => agreeOn_iff2.2 fun n hn => ?_⟩
  by_cases hIndexJ : n ∈ J
  · exact agreeOn_iff2.1 (hγ.2 ω ω' (agreeOn_iff2.2 fun m hm =>
      agreeOn_iff2.1 e m (Finset.mem_union_left _ hm))) n hIndexJ
  · rw [agreeOff_iff2.1 (hγ.1 ω) n hIndexJ, agreeOff_iff2.1 (hγ.1 ω') n hIndexJ]
    exact agreeOn_iff2.1 e n hn

omit [Fact p.Prime] in
theorem agreeOff_renaming_of_disjoint {γ : RenamingGroup} {I J : Finset CoordSlot} (hγ : Renaming γ.1 I) (hd : Disjoint J I)
    {a b : SampleDomain}
    (h : agreeOff J a b) : agreeOff J (γ.1 a) (γ.1 b) := by
  rw [agreeOff_iff2] at h ⊢
  intro n hn
  by_cases hI : n ∈ I
  · have hf : agreeOn I a b := agreeOn_iff2.2 fun m hm => h m (Finset.disjoint_right.1 hd hm)
    exact agreeOn_iff2.1 (hγ.2 a b hf) n hI
  · rw [agreeOff_iff2.1 (hγ.1 a) n hI, agreeOff_iff2.1 (hγ.1 b) n hI]
    exact h n hn
private theorem evenLinearForm_add (a b : PrimePowerCoordSpace p j) : evenForm (a + b) = fun ω => evenForm a ω + evenForm b ω := linear_form_add evenEmbedding a b
private theorem survives_pairShear_mul_swap (i : ℕ) : basisImage (pairShear p j i * swapBasePair p j i) 0 = basisVector 0 + basisVector (2 * i + 2) ∧
    basisImage (pairShear p j i * swapBasePair p j i) 1 = basisVector 1 + basisVector (2 * i + 3) ∧
    basisImage (pairShear p j i * swapBasePair p j i) (2 * i + 2) = basisVector 0 ∧ basisImage (pairShear p j i * swapBasePair p j i) (2 * i + 3) = basisVector 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → basisImage (pairShear p j i * swapBasePair p j i) l = basisVector l := by
  rw [survives_mul, survives_mul, survives_mul, survives_mul, (survives_swapBaseWithPair i).1, (survives_swapBaseWithPair i).2.1, (survives_swapBaseWithPair i).2.2.1,
    (survives_swapBaseWithPair i).2.2.2.1]
  exact ⟨(survives_shear_to_base i).1, (survives_shear_to_base i).2.1, (survives_shear_to_base i).2.2 0 (by omega) (by omega),
    (survives_shear_to_base i).2.2 1 (by omega) (by omega), fun l a b c d => by
      rw [survives_mul, (survives_swapBaseWithPair i).2.2.2.2 l a b c d]
      exact (survives_shear_to_base i).2.2 l c d⟩
variable [W.IsDense] {O : GrowthLiftData D η l G} (h : WindowBounds p η l) (hG : Good D η l j G) {u Φ : W.M.F}
omit h hG in
theorem HasTaggedMatrixLimit.outputNode (hΦ : HasTaggedMatrixLimit O u Φ) : InFixedPolar Φ := by
  obtain ⟨Ξ, hXiSpec, R⟩ := exists_shearReductionData W j 2
  have zero : isAdmissibleWeight p 0 := isAdmissibleWeight.const 0
  have n₀ := equivariant_polar_weighted_digit_sum (D := D) (j := j + 1)
    (is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := upperThreshold η l) (is_admissible_weight_energy η l))
  have n₁ := equivariant_polar_weighted_digit_sum (D := D) (j := j + 1)
    (is_admissible_weight_degree_weight (η := η) (l := l) (j := j) (ϱ := upperThreshold η l) zero)
  have u₀ := (generalPosition_evenBasisForm (p := p) (j := j) 0).exists_uniform_multiplier_of_lifts
  have u₁ := (generalPosition_evenBasisForm (p := p) (j := j) 1).exists_uniform_multiplier_of_lifts
  have on : SupportedOn (pairDigitIndices p j 0 1) (inputPairModel D η l j) :=
    (supported_on_closed_subcone _).1.box _ (((generalPosition_evenBasisForm 0).supported_on_of_depends_on (n₀.eqv.perm_apply_eq_of_fixes_torsion u₀)).mono Finset.subset_union_left) _
      (((generalPosition_evenBasisForm 1).supported_on_of_depends_on (n₁.eqv.perm_apply_eq_of_fixes_torsion u₁)).mono Finset.subset_union_right)
  have controlled_approx_of_same_point : ControlledApprox Ξ Φ (inputPairModel D η l j) := by
    rw [ControlledApprox, R.two 0 (by norm_num) 1 (by norm_num) zero_ne_one Φ _ hΦ.on on]
    exact hΦ.controlled_approx_of_same_point
  have hXiRelation : Filtration2.CancelsOnSteps Ξ hXiSpec (inputPairModel D η l j) :=
    (flat_cancels_on_steps R.of_equiv2).box _
      (R.cancelsOnSteps_digitWeightedSum D (is_admissible_weight_degree_weight (is_admissible_weight_energy η l)) (a := 0) (by norm_num)) _
      (R.cancelsOnSteps_digitWeightedSum D (is_admissible_weight_degree_weight zero) (a := 1) (by norm_num))
  have := ControlledApprox.outputNode R.of_equiv2 hXiRelation controlled_approx_of_same_point (inFixedPolar_box_equivariant n₀ n₁ (generalPosition_pair_evenBasisForm zero_ne_one).exists_uniform_multiplier_of_lifts) R.inv 0
  simpa using this
include h hG
theorem toFiltration_growthGenerator (g : LinearGroup p j) {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) :
    O.T.b.toFiltration3 g (O.G' a) = O.G' (g.1 a) := by
  rw [GrowthLiftData.G', GrowthLiftData.G', GrowthLiftData.inducedMap, GrowthLiftData.inducedMap, O.T.transfer_equivariant, even_action_to_filtration,
    (equivariantPolarFamily_up h hG).eqv.smul_apply_even_linear_form g ha]
theorem HasTaggedMatrixLimit.move (hΦ : HasTaggedMatrixLimit O u Φ) (g : LinearGroup p j) : rho2 _ evenEmbedding g • Φ ∈ constantWeightGrowthClosure G g {0, 1} (upperThreshold η l) ∧
    O.inducedMap (rho2 _ evenEmbedding g • Φ) = taggedPair O (basisImage g 0) (basisImage g 1) ∧ (pairExpansion g 0 1).On2 (rho2 _ evenEmbedding g • Φ) := by
  refine ⟨by simpa using constantWeightGrowthClosure.move h hG hΦ.hClosure21 g, ?_, ?_⟩
  · have hb : ∀ x y, O.T.b.toFiltration3 g (x ⊞₂ y) = O.T.b.toFiltration3 g x ⊞₂ O.T.b.toFiltration3 g y := fun x y => by
      simp only [GroupAction2.toFiltration3, isoTransfer_add]
    have hs : ∀ (c : ℝ≥0) x, O.T.b.toFiltration3 g (c • x) = c • O.T.b.toFiltration3 g x := fun c x => by
      simp only [GroupAction2.toFiltration3, isoTransfer_smul]
    simp only [GrowthLiftData.inducedMap]
    rw [← even_action_to_filtration, ← O.T.transfer_equivariant, ← GrowthLiftData.inducedMap, hΦ.inducedMap, taggedPair, taggedPair, hb, hs, hb,
      toFiltration_growthGenerator h hG g (reduceCoeffs_basis_ne_zero 0), toFiltration_growthGenerator h hG g (reduceCoeffs_basis_ne_zero 1),
      O.act_filtration_step h hG (is_admissible_weight_energy η l) g (reduceCoeffs_basis_ne_zero 0)]
  · simp only [SignedDigitExpansion.On2, pairExpansion, inv_smul_smul]
    exact hΦ.on
theorem up_evenLinearForm_mem_growthClosure (O : GrowthLiftData D η l G) (g : LinearGroup p j) (a : ℕ) :
    G.up (j + 1) (evenForm (basisImage g a)) ∈ eventualGramLiftClosure G g :=
  mem_closure_of_eventually_matches_growth (GrowthLiftData.eventually_matches_growth_up h hG g a)
theorem growthGenerator_box_four_eq_graph (g : LinearGroup p j) (a b c d : ℕ) :
    (O.G' (basisImage g a) ⊞₂ O.G' (basisImage g b)) ⊞₂ (O.G' (basisImage g c) ⊞₂ O.G' (basisImage g d)) =
    O.inducedMap ((G.up (j + 1) (evenForm (basisImage g a)) ⊞₂ G.up (j + 1) (evenForm (basisImage g b))) ⊞₂
      (G.up (j + 1) (evenForm (basisImage g c)) ⊞₂ G.up (j + 1) (evenForm (basisImage g d)))) := by
  have m := up_evenLinearForm_mem_growthClosure h hG O g
  have k := (growth_matching_closure_flat_and_closed h hG g).1
  simp only [GrowthLiftData.G', GrowthLiftData.inducedMap]
  rw [(to_filtration_dist_add_gram h hG O.T (k.box _ (m a) _ (m b)) (k.box _ (m c) _ (m d))).2.1,
    (to_filtration_dist_add_gram h hG O.T (m a) (m b)).2.1, (to_filtration_dist_add_gram h hG O.T (m c) (m d)).2.1]
private theorem exists_flatSubcone_containing_up (g : LinearGroup p j) (s : Finset ℕ) :
    ∃ K : Set W.M.F, FlatSubcone K ∧ ∀ l ∈ s, G.up (j + 1) (evenForm (basisImage g l)) ∈ K := by
  obtain ⟨K, f, m, -⟩ := exists_flatSubcone_of_indep (MixedLift.independent_survives g s)
    (x := fun i : s => G.up (j + 1) (evenForm (basisImage g i))) fun i =>
      ⟨(equivariantPolarFamily_up h hG).outputNode _ (LinearCombinations.nondegenerate_even_linear_form_survives g i), (equivariantPolarFamily_up h hG).eqv.perm_apply_eq_of_fixes_torsion (LinearCombinations.nondegenerate_even_linear_form_survives g i)⟩
  exact ⟨K, f, fun l hl => m ⟨l, hl⟩⟩
theorem tagged_pair_box_shear_invariant (i : ℕ) :
    taggedPair O (basisVector 0 + basisVector (2 * i + 2)) (basisVector 1 + basisVector (2 * i + 3)) ⊞₂
      taggedPair O (basisVector (2 * i + 2)) (basisVector (2 * i + 3)) =
      taggedPair O (basisVector 0) (basisVector 1) ⊞₂ taggedPair O (basisVector (2 * i + 2)) (basisVector (2 * i + 3)) := by
  have hψ := is_admissible_weight_energy (p := p) η l
  have b₂ : basisImage (shearFromBase p j i) (2 * i + 2) = basisVector (2 * i + 2) := (survives_shear_from_base i).2.2 _ (by omega) (by omega)
  have b₃ : basisImage (shearFromBase p j i) (2 * i + 3) = basisVector (2 * i + 3) := (survives_shear_from_base i).2.2 _ (by omega) (by omega)
  have hScaledPair : ∀ {a b : PrimePowerCoordSpace p j}, reduceCoeffs a ≠ 0 → reduceCoeffs b ≠ 0 → O.Z.isCancelledAll (upperThreshold η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.isFibreClosedCone_cancelled.cone.smul _ _ (cancelled_growthGenerator_pair O h hG ha hb)
  have k₂ := hScaledPair (reduceCoeffs_basis_ne_zero (2 * i + 2)) (reduceCoeffs_basis_ne_zero (2 * i + 3))
  have hReducedBasisIndependent : LinearIndependent (ZMod p) ![reduceCoeffs (basisVector 0 : PrimePowerCoordSpace p j), reduceCoeffs (basisVector (2 * i + 2) : PrimePowerCoordSpace p j)] :=
    independent_survives 1 (show 0 ≠ 2 * i + 2 by omega)
  have li : LinearIndependent (ZMod p)
      ![reduceCoeffs (basisVector 0 + basisVector (2 * i + 2) : PrimePowerCoordSpace p j), reduceCoeffs (basisVector (2 * i + 2) : PrimePowerCoordSpace p j)] := by
    simpa only [(survives_shear_from_base i).1, b₂] using independent_survives (shearFromBase p j i) (show 0 ≠ 2 * i + 2 by omega)
  have hB : reduceCoeffs (basisVector 1 + basisVector (2 * i + 3) : PrimePowerCoordSpace p j) ≠ 0 := (survives_shear_from_base i).2.1 ▸ reduce_coeffs_survives_ne_zero (shearFromBase p j i) 1
  obtain ⟨K, f, m⟩ := exists_flatSubcone_containing_up h hG (shearFromBase p j i) {0, 1, 2 * i + 2, 2 * i + 3}
  obtain ⟨K₀, f₀, m₀⟩ := exists_flatSubcone_containing_up h hG 1 {0, 1, 2 * i + 2, 2 * i + 3}
  have le := (hG.up_properties_of_le h j.le_succ).2.1
  have e₁ := growthGenerator_box_four_eq_graph h hG (O := O) (shearFromBase p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have e₀ := growthGenerator_box_four_eq_graph h hG (O := O) 1 0 1 (2 * i + 2) (2 * i + 3)
  rw [FlatSubcone.box_box_comm f (m 0 (by simp)) (m 1 (by simp)) (m (2 * i + 2) (by simp))
      (m (2 * i + 3) (by simp)),
    (survives_shear_from_base i).1, (survives_shear_from_base i).2.1, b₂, b₃, evenLinearForm_add, evenLinearForm_add,
    le _ _ (generalPosition_pair_evenBasisForm (p := p) (j := j) (a := 0) (b := 2 * i + 2) (by omega)).exists_uniform_multiplier_of_lifts,
    le _ _ (generalPosition_pair_evenBasisForm (p := p) (j := j) (a := 1) (b := 2 * i + 3) (by omega)).exists_uniform_multiplier_of_lifts] at e₁
  rw [FlatSubcone.box_box_comm f₀ (m₀ 0 (by simp)) (m₀ 1 (by simp)) (m₀ (2 * i + 2) (by simp))
    (m₀ (2 * i + 3) (by simp))] at e₀
  simp only [taggedPair]
  rw [box_interchange_of_independent_pair hψ (hScaledPair (by simpa using li.ne_zero 0) hB) k₂ li (i := 0)
      (by simp [reduce_coeffs_add, reduce_coeffs_basis])
      (by simp [reduce_coeffs_basis, Finsupp.single_apply]),
    box_interchange_of_independent_pair hψ (hScaledPair (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1)) k₂ hReducedBasisIndependent (i := 0) (by simp [reduce_coeffs_basis])
      (by simp [reduce_coeffs_basis, Finsupp.single_apply]),
    reduce_coeffs_add, O.Z.F_add_box_eq hψ hReducedBasisIndependent, ← smul_box, ← smul_box, e₁.trans e₀.symm]
  rfl
theorem HasTaggedMatrixLimit.flat (hΦ : HasTaggedMatrixLimit O u Φ) (i : ℕ) :
    rho2 _ evenEmbedding (pairShear p j i * swapBasePair p j i) • Φ ⊞₂ rho2 _ evenEmbedding (swapBasePair p j i) • Φ =
    Φ ⊞₂ rho2 _ evenEmbedding (swapBasePair p j i) • Φ := by
  have f := survives_pairShear_mul_swap (p := p) (j := j) i
  have b₂ : basisImage (shearFromBase p j i) (2 * i + 2) = basisVector (2 * i + 2) := (survives_shear_from_base i).2.2 _ (by omega) (by omega)
  have b₃ : basisImage (shearFromBase p j i) (2 * i + 3) = basisVector (2 * i + 3) := (survives_shear_from_base i).2.2 _ (by omega) (by omega)
  have hMoveShearSwap := hΦ.move h hG (pairShear p j i * swapBasePair p j i)
  have hMoveSwap := hΦ.move h hG (swapBasePair p j i)
  rw [f.1, f.2.1] at hMoveShearSwap
  rw [(survives_swapBaseWithPair i).1, (survives_swapBaseWithPair i).2.1] at hMoveSwap
  have hd : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega
  have xA :=
    constantWeightGrowthClosure.toFamily2 h hG (subfamily_pair_eq_of_survives_eq (f.1.trans (survives_shear_from_base i).1.symm) (f.2.1.trans (survives_shear_from_base i).2.1.symm)) hMoveShearSwap.1
  have xC := constantWeightGrowthClosure.toFamily2 h hG (subfamily_pair_eq_of_survives_eq ((survives_swapBaseWithPair i).1.trans b₂.symm) ((survives_swapBaseWithPair i).2.1.trans b₃.symm)) hMoveSwap.1
  have hSwapAux := constantWeightGrowthClosure.toFamily2 h hG (g' := 1) (subfamily_pair_eq_of_survives_eq (survives_swapBaseWithPair i).1 (survives_swapBaseWithPair i).2.1) hMoveSwap.1
  have s₄ : SubFamily 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) =
      SubFamily (shearFromBase p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have m := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => survives_mem_subFamily (shearFromBase p j i) hl
    have m₁ := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
      survives_mem_subFamily (1 : LinearGroup p j) hl
    refine subFamily_eq_of_mutual_mem (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | (rfl | rfl)
    · have := sub_mem (m 0 (by simp)) (m (2 * i + 2) (by simp))
      rwa [(survives_shear_from_base i).1, b₂, add_sub_cancel_right] at this
    · have := sub_mem (m 1 (by simp)) (m (2 * i + 3) (by simp))
      rwa [(survives_shear_from_base i).2.1, b₃, add_sub_cancel_right] at this
    · exact (show basisVector (2 * i + 2) ∈ _ from b₂ ▸ m (2 * i + 2) (by simp))
    · exact (show basisVector (2 * i + 3) ∈ _ from b₃ ▸ m (2 * i + 3) (by simp))
    · rw [(survives_shear_from_base i).1]
      exact add_mem (m₁ 0 (by simp)) (m₁ (2 * i + 2) (by simp))
    · rw [(survives_shear_from_base i).2.1]
      exact add_mem (m₁ 1 (by simp)) (m₁ (2 * i + 3) (by simp))
    · rw [b₂]
      exact m₁ _ (by simp)
    · rw [b₃]
      exact m₁ _ (by simp)
  apply dist_eq_zero.1
  rw [← (to_filtration_dist_add_gram h hG O.T (constantWeightGrowthClosure.mem_growth_matching_closure (constantWeightGrowthClosure.box h hG hd xA xC))
      (constantWeightGrowthClosure.mem_growth_matching_closure (constantWeightGrowthClosure.toFamily2 h hG s₄ (constantWeightGrowthClosure.box h hG hd hΦ.hClosure21 hSwapAux)))).1,
    (to_filtration_dist_add_gram h hG O.T (constantWeightGrowthClosure.mem_growth_matching_closure xA) (constantWeightGrowthClosure.mem_growth_matching_closure xC)).2.1,
    (to_filtration_dist_add_gram h hG O.T (constantWeightGrowthClosure.mem_growth_matching_closure hΦ.hClosure21) (constantWeightGrowthClosure.mem_growth_matching_closure hSwapAux)).2.1,
    show O.T.inducedMap.toFiltration3 _ = _ from hMoveShearSwap.2.1, show O.T.inducedMap.toFiltration3 _ = _ from hMoveSwap.2.1,
    show O.T.inducedMap.toFiltration3 _ = _ from hΦ.inducedMap,
    tagged_pair_box_shear_invariant h hG i,
    dist_self]

omit h hG in
private theorem evenLinearForm_basis_renaming_invariant {γ : RenamingGroup} {I : Finset CoordSlot} (hγ : Renaming γ.1 I) {l : ℕ}
    (hl : evenDigitIndex p j l ∉ I)
    (ω : SampleDomain) : evenForm (basisVector l : PrimePowerCoordSpace p j) (γ.1 ω) = evenForm (basisVector l) ω := by
  have := (coord_eq_iff (two_le_prime_pow_succ p j) (evenEmbedding l) (γ.1 ω) ω).2 (agreeOff_iff2.1 (hγ.1 ω) _ hl)
  rw [← evenBasisForm_eq_coord] at this
  exact this
theorem HasTaggedMatrixLimit.perm_apply_eq_of_fixes_torsion (hΦ : HasTaggedMatrixLimit O u Φ) : Invariant2 (evenBasisPair p j 0 1) Φ := by
  intro γ hγ
  have hInputVarInvariant : ∀ ω, evenBasisPair p j 0 1 (γ.1 ω) = evenBasisPair p j 0 1 ω := fun ω => by
    simpa using (congrFun hγ (γ.1 ω)).symm
  obtain ⟨J, hIndexJ⟩ := γ.2
  obtain ⟨m, hm⟩ := exists_doubling_element (p := p) (j := j) (J ∪ pairDigitIndices p j 0 1)
  have hDisjointUnion := hm m le_rfl
  have hDisjointParts := Finset.disjoint_union_right.1 hDisjointUnion
  have f := survives_pairShear_mul_swap (p := p) (j := j) m
  have mem₂ : evenDigitIndex p j (2 * m + 2) ∈ pairDigitIndices p j (2 * m + 2) (2 * m + 3) := by simp [pairDigitIndices]
  have hRightIndexMem : evenDigitIndex p j (2 * m + 3) ∈ pairDigitIndices p j (2 * m + 2) (2 * m + 3) := by simp [pairDigitIndices]
  have hRenamingAux : ∀ (δ : RenamingGroup) (I : Finset CoordSlot), Renaming δ.1 I →
      Disjoint (pairDigitIndices p j (2 * m + 2) (2 * m + 3)) I →
      ∀ (g : LinearGroup p j) {y : W.M.F}, (pairExpansion g 0 1).On2 y →
      (pairExpansion g 0 1).offBlockPartition = agreeOff (pairDigitIndices p j (2 * m + 2) (2 * m + 3)) →
      (∀ ω, evenForm (basisImage g 0) (δ.1 ω) = evenForm (basisImage g 0) ω) → (∀ ω, evenForm (basisImage g 1) (δ.1 ω) = evenForm (basisImage g 1) ω) →
      δ • y = y := by
    intro δ I hδ hd g y hy hc e₀ e₁
    refine smul_eq_of_on hy (fun ω => ?_) (fun a b hab => ?_)
    · have e := pair_expansion_is_pair g (zero_ne_one (α := ℕ))
      rw [SignedDigitExpansion.Is] at e
      rw [← e]
      show pair2 (evenForm (basisImage g 0)) (evenForm (basisImage g 1)) (δ.1 ω) = pair2 (evenForm (basisImage g 0)) (evenForm (basisImage g 1)) ω
      simp only [pair2, e₀, e₁]
    · rw [hc] at hab ⊢
      exact agreeOff_renaming_of_disjoint hδ hd hab
  have w₂ := evenLinearForm_basis_renaming_invariant hIndexJ (fun h => Finset.disjoint_left.1 hDisjointParts.1 mem₂ h)
  have w₃ := evenLinearForm_basis_renaming_invariant hIndexJ (fun h => Finset.disjoint_left.1 hDisjointParts.1 hRightIndexMem h)
  have hGammaFixesShearSwap : γ • rho2 _ evenEmbedding (pairShear p j m * swapBasePair p j m) • Φ = rho2 _ evenEmbedding (pairShear p j m * swapBasePair p j m) • Φ :=
    hRenamingAux γ J hIndexJ hDisjointParts.1 _ (hΦ.move h hG _).2.2
      (pair_expansion_agree_off_of_base_images ⟨by omega, by omega⟩ f.2.2.1 f.2.2.2.1 f.2.2.2.2)
      (fun ω => by
        rw [f.1, evenLinearForm_add]
        exact congrArg₂ (· + ·) (congrArg Prod.fst (hInputVarInvariant ω)) (w₂ ω))
      (fun ω => by
        rw [f.2.1, evenLinearForm_add]
        exact congrArg₂ (· + ·) (congrArg Prod.snd (hInputVarInvariant ω)) (w₃ ω))
  have hSwapRenaming := pair_expansion_agree_off_of_base_images (g := swapBasePair p j m) ⟨by omega, by omega⟩ (survives_swapBaseWithPair m).2.2.1 (survives_swapBaseWithPair m).2.2.2.1
    (survives_swapBaseWithPair m).2.2.2.2
  have hSwapSupported : SupportedOn (pairDigitIndices p j (2 * m + 2) (2 * m + 3)) (rho2 _ evenEmbedding (swapBasePair p j m) • Φ) :=
    fun δ I hδ hd =>
    hRenamingAux δ I hδ hd _ (hΦ.move h hG _).2.2 hSwapRenaming
      (fun ω => by
        rw [(survives_swapBaseWithPair m).1]
        exact evenLinearForm_basis_renaming_invariant hδ (fun h => Finset.disjoint_left.1 hd mem₂ h) ω)
      (fun ω => by
        rw [(survives_swapBaseWithPair m).2.1]
        exact evenLinearForm_basis_renaming_invariant hδ (fun h => Finset.disjoint_left.1 hd hRightIndexMem h) ω)
  have hGammaFixesSwap : γ • rho2 _ evenEmbedding (swapBasePair p j m) • Φ = rho2 _ evenEmbedding (swapBasePair p j m) • Φ :=
    hSwapSupported γ J hIndexJ hDisjointParts.1
  have fl := hΦ.flat h hG m
  have e : γ • Φ ⊞₂ rho2 _ evenEmbedding (swapBasePair p j m) • Φ = Φ ⊞₂ rho2 _ evenEmbedding (swapBasePair p j m) • Φ := by
    have := congrArg (γ • ·) fl
    simp only [smul_box2, hGammaFixesShearSwap, hGammaFixesSwap] at this
    rw [← this, fl]
  have hGammaPhiPairCondition : StepsDisjointGenerated W (pairDigitIndices p j (2 * m + 2) (2 * m + 3)) (γ • Φ) :=
    ((hΦ.on.mono (Finset.subset_union_right (s₁ := J))).renaming (renaming_union hIndexJ _)).agreeOff hDisjointUnion
  have := (dist_box_and_assoc_of_adapted (B := SignedDigitExpansion.copySupport _) ((HasTaggedMatrixLimit.outputNode hΦ).g _) (copySupport_on_iff.2 hSwapSupported) (copySupport_adapted_iff.2 hGammaPhiPairCondition)
    (copySupport_adapted_iff.2 (hΦ.on.agreeOff hDisjointParts.2))).1
  rw [box_comm _ (γ • Φ), box_comm _ Φ, e, dist_self] at this
  exact dist_eq_zero.1 this.symm
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
