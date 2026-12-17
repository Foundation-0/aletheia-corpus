/- Reading edition
Transfers a relation condition from product coordinates to one factor and combines kernel
estimates with bounded field extensions and uniform power bounds.
-/

import P.SpecialSubvarieties.D.DescentTreeIngredients
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialSubvarieties.H.HeightControlledSpanSize
import P.Shimura.R.RelationCoordinatesAndKernelBounds
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.RelationInput
open PureShimura2 MixedDatum
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht proportional_of_coordinate_ratios_eq ratios_eq_of_galois_translate beta2)
open PureShimuraBounds2 (flagWeightsSatisfy A ScaleAtLeast65536 hxPolar)
open MixedShimura2 (IsPowerBounded)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : MixedShimura2.Sub r} {B : MixedDatum g}

theorem relation_input_of_product_coords {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {x' : κ' → ℂ} (h : x' ≠ 0) {d t}
    (a : ZilberPink3.RelationInput (coordinateRatio fun i : κ × κ' => x i.1 * x' i.2) d t) : ZilberPink3.RelationInput (coordinateRatio x) d t := by
  obtain ⟨j, t0⟩ := Function.ne_iff.1 h
  obtain ⟨k, _, y, hd, hy, hh⟩ := a
  exact ⟨k, _, fun i => y ((i.1, j), (i.2, j)), hd, fun i => (hy _).trans (mul_div_mul_right _ _ t0),
    le_trans (div_le_div_of_nonneg_right ((Finset.sum_map Finset.univ ⟨fun i : κ × κ => ((i.1, j), (i.2, j)), fun a b e =>
      Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e)⟩ fun i => Height.logHeight₁ (y i)).ge.trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Height.zero_le_logHeight₁ _)) (Nat.cast_nonneg _)) hh⟩
theorem kernel_bound_of_size_and_flip (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) (S : Scheme2) (hu : MixedShimura2.Special2.depth4 𝔲) {p : B.P r} {T N N₁} (pm : p ∈ B.X r) (AuxiliaryBounds : T ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) p.1)
    (sz : MixedShimura2.SizeAtMost2 (MixedShimura2.modular_uniform_below_budget g 𝔲 ⊔ beta2 ⊥ T) N) (neg_one_zpow_mul_self3 : B.E.HasSpecialLevel (B.E.pointSpecialClosure (B.flipFirstBlock p)) N₁) : KernelTestBounds M (toFamily2 M 𝔲 p) (N + N₁) := by
  have e1 : B.flipFirstBlock (T, p.2) = B.flipFirstBlock p := by
    obtain ⟨s, -, rfl⟩ := (((a.l.hMatrixInput g r).2.2 _ pm.1).2.2.2.2.2 𝔲 hu).2.2.2.le AuxiliaryBounds
    exact congrArg (fun τ => LinearGroup.prob B.e (B.π τ) p.2) (Matrix.ext fun i j => by simp [MixedShimura2.tau2, MixedShimura2.idempotent_combination_mul])
  obtain ⟨U, u1, hU, hUSpec⟩ := (((PrimeFiltrationFamily.special_set_spec_of_lie_geometry b.lv b.overflow_le_bucket_capacity b.energyBounds b.map_arithmeticAction2 b.alg _ 3 _ _ _ three_pos dvd_rfl (Z.logT.first_index_card_le_two_pow_T (S.C B.E)) rfl).2 _ (flip_mem_domain pm)).2.2 _).1 neg_one_zpow_mul_self3
  obtain ⟨hOptimal, hOptimalSpec⟩ := admissible_sup_and_orbit_eq a.l hu pm.1 AuxiliaryBounds (MixedShimura2.Special2.normalizer_admissible_and_hull_le a.l MixedShimura2.Special2.isSymmSub_bot AuxiliaryBounds.1).1 le_rfl
  have hNegStep := ((b.energyBounds _ _ _ (negStep.torsionCompat_of_admissible (b.overflow_le_bucket_capacity _ _ _ (negStep.torsionCompat_of_admissible u1)).2.2.2.2.1)).2.1 U (negStep.torsionCompat_of_admissible u1)
    fun y m => ⟨m.1, negStep.lie_image_span_mono (sInf_le u1.2) m.2⟩).2 hU.le
  refine ⟨(_, U), (T, p.2), ⟨hOptimal, e1 ▸ u1⟩, ⟨MixedShimura2.budget_mono2 sz (by omega), N₁, by omega, hUSpec⟩, ?_⟩
  simp only [toFamily2, pairedLocus, specialHull, hOptimalSpec, hNegStep, e1]
theorem exists_bounded_splitting_extension (fl : PureShimuraBounds2.K.boundedPrimitiveElementStatement) {R : ℕ} (b : ScaleAtLeast65536 R) (k : ComplexSubfield) [NumberField k] : ∃ (K : ComplexSubfield) (_ : NumberField K), k ≤ K ∧
    (∀ z, flagWeightsSatisfy R z → z ∈ K) ∧ finrank ℚ K ≤ finrank ℚ k * A 1 R := by
  obtain ⟨-, -, ζ, -, hZeta, hSplit, -, hZetaSpec⟩ := fl R {z | flagWeightsSatisfy R z} b fun _ u => u
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z : ℂ | flagWeightsSatisfy R z}) :=
    hSplit ▸ IntermediateField.adjoin.finiteDimensional hZeta.tower_top
  haveI := MixedShimura2.PointedDifferentialAlgebra.binaryEquiv (IntermediateField.adjoin ℚ {z : ℂ | flagWeightsSatisfy R z})
  exact ⟨k ⊔ _, MixedShimura2.PointedDifferentialAlgebra.binaryEquiv _, le_sup_left, fun z u => le_sup_right (a := k) (IntermediateField.subset_adjoin ℚ {z : ℂ | flagWeightsSatisfy R z} u),
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ hZetaSpec.1)⟩
theorem exists_power_dominating_sum {b c e : ℕ} (hAdmissible55 : ScaleAtLeast65536 b) (h : e ≤ b) (h' : c ≤ A 1 b) : ∃ n ≤ A 20 b, ∀ X : ℝ, 2 ≤ X →
    0 ≤ X ^ e + b * (X * c) ^ b ∧ X ^ e + b * (X * c) ^ b ≤ X ^ n :=
  have : b ≤ b := le_rfl
  ((IsPowerBounded.id2.pow e).add ((IsPowerBounded.const b).mul ((IsPowerBounded.id2.mul (IsPowerBounded.const c)).pow b))).outputMatrix (by
    repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hAdmissible55 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hAdmissible55 | apply PureShimuraBounds2.Setup6.segmentProfile hAdmissible55 | apply PureShimuraBounds2.Setup6.scale2 hAdmissible55)

theorem assemble_relation_input_bundle (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) (fl : PureShimuraBounds2.K.boundedPrimitiveElementStatement) (X : MixedShimura2.MixedArithmeticBounds.Ext) (hgZero2 : ZilberPink3.UniformThetaBoundsAndRelations) (lc : ZilberPink3.L.lieSizeHeightBound2) : ShimuraComponentBounds.ZilberPinkAssembly ShimuraComponentBounds.GaloisConjugateCompat ShimuraComponentBounds.torsionLevelFromDescentBounds := by
  intro F S hFS mk g M lv i f R h p pm d t ar
  replace pm : p ∈ i.B.X i.r := pm
  have inducedMap := hFS.inducedMap.toMonotoneWithAckermannLowerBound
  have hRLarge : 65536 ≤ R := h.2.1.1
  have badSet : ScaleAtLeast65536 (F R) := hRLarge.trans (ShimuraComponentBounds.lt_growth_self inducedMap R).le
  have hLogT : PureShimuraBounds2.logT 3 R := ⟨three_pos, dvd_rfl, by omega⟩
  have n1 := i.𝒟.model.ne _ pm.1
  have neg_one_zpow_mul_self3 := ((S.C i.B.D).base M lv.1
    ((Nat.dvd_factorial three_pos (le_trans (by omega) (GrowthBounds.le_E 8 (g + 65536)))).trans lv.2)).1.model.ne _ pm.2
  obtain ⟨N, n, T, AuxiliaryBounds, sz⟩ := ZilberPink3.L.height_size_bound_holds a.G a.l a.b X a.h0 hgZero2 lc g M
    ⟨lv.1, (Nat.factorial_dvd_factorial (GrowthBounds.E_mono_index (by norm_num) _)).trans lv.2⟩ _ _ i.𝒟 R h.1 p.1 pm.1 d t (relation_input_of_product_coords neg_one_zpow_mul_self3 ar)
  obtain ⟨k, _, y, hd, hy, hh⟩ := ar
  obtain ⟨K, _, hAdjointPairs, hExtension, hSpec⟩ := exists_bounded_splitting_extension fl badSet k
  obtain ⟨h1, h2⟩ := roots_of_product_factors n1 neg_one_zpow_mul_self3 (P := (· ∈ k)) fun j => Set.mem_of_eq_of_mem (hy j).symm (y j).2
  obtain ⟨N₁, c1, c2⟩ := hFS.hcLe2 _ _ 3 R h.2.2.2.1 (hFS.hNormHeight2 _) hLogT _ _ (flip_mem_domain pm) (degree_bound_of_ratios_mem_number_field K fun j => mem_field_of_fixed_by_aut a.G K fun σ s => by
    have q : ∀ {κ : Type} {v : κ → ℂ}, v ≠ 0 → (∀ i, coordinateRatio v i ∈ k) → NonzeroScalarProportional (fun i => σ (v i)) v := fun n u =>
      proportional_of_coordinate_ratios_eq (fun z => n (funext fun i => by simpa using congrFun z i)) (funext fun i => (s _ (hAdjointPairs (u i))).symm.trans (map_div₀ σ _ _))
    obtain ⟨u, hu⟩ := mk g M lv i f R h σ (fun z u => s z (hExtension z u)) p p ⟨pm, pm, proportional_galois_product σ (q n1 h1) (q neg_one_zpow_mul_self3 h2)⟩
    exact (congrFun (ratios_eq_of_galois_translate (((S.C i.B.E).ex 3 σ three_pos dvd_rfl (s _ (hExtension _ (hFS.nm.nm _ 3 R h.2.2.2.1 hLogT).ζ))).2 _ _ _ hu
      ((S.C i.B.E).wf _ _ _ _ hu).2.2.1)) j).symm)
  refine ⟨N + N₁, ?_, kernel_bound_of_size_and_flip a b S i.𝒟.symm pm AuxiliaryBounds sz c2⟩
  obtain ⟨m, m1, hM⟩ := exists_power_dominating_sum badSet ((ShimuraComponentBounds.explicit_le_ack_six (k := 45) (by omega) (by omega)).trans
    ((ShimuraComponentBounds.ackIterate_mono (m := 1) (n := 9) (by omega) R).trans (inducedMap.le R))) le_rfl
  have t0 : 0 ≤ t := (MixedShimura2.Special2.ht_nonneg y).trans hh
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hN1Le : (N₁ : ℝ) ≤ F R * (d * A 1 (F R)) ^ F R := by
    exact_mod_cast c1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hSpec.trans (Nat.mul_le_mul_right _ hd)) _))
  have hTwoLe : (2 : ℝ) ≤ d + t + 2 := le_add_of_nonneg_left (add_nonneg d0 t0)
  rw [Nat.cast_add]
  exact (add_le_add n (hN1Le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg d0 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right t0).trans (le_add_of_nonneg_right zero_le_two)) (Nat.cast_nonneg _)) _)
      (Nat.cast_nonneg _)))).trans ((hM _ hTwoLe).2.trans (pow_le_pow_right₀ (one_le_two.trans hTwoLe) (m1.trans (PureShimuraBounds2.Setup6.nat_le_iterate_of_bound inducedMap (by decide)))))
end MixedShimura3.RelationInput
