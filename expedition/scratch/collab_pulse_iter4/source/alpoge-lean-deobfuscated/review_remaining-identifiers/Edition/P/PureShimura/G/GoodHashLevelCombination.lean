/- Reading edition
Combines a leveled statement that good hash data yields a property with further leveled
inputs to derive a combined leveled conclusion.
-/

import P.PureShimura.L.LocalFinitenessFromEtaleInputs
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.ForwardStepUniquenessAndIntegrality
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix X MvPowerSeries
open FiniteGrowthAlgebra.ChevalleyLocal (G_map)
set_option maxHeartbeats 1000000 in
theorem good_hash_level_combination (hLower8 : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 10)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e => LocalHypotheses e → GatheringStructure e) (congruent_to_one_in_group : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) CongruentToOneInGroup) (hLocalInput11 : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) IntegralDescent) (formRelation_main_properties : FormalNeighborRelationAxioms) (levelSubgroupEtaleReduction_holds : LevelSubgroupEtaleReduction) (norm_exp_div_two_mul : GradedFamilyLiftExists) : PairWitnessExists := PureShimura2.LatticeModel.forAllRingData.up (
  (hLower8.conj2 (congruent_to_one_in_group.conj2 (hLocalInput11.conj2 (LevelledUniform.conj2 formRelation_main_properties (lift_from_loc_family norm_exp_div_two_mul))))).mono fun {_ _ p _} e ⟨J, congruent_to_one_in_group, hLocalInput11, formRelation_main_properties, _, norm_exp_div_two_mul⟩ r ok N 𝔞 P hInput30 m M c a ha x E₀ o => by
  replace J := J ok
  obtain ⟨pr, w, -⟩ := J.transcendenceRank2 r N 𝔞
  obtain ⟨x₀, k₀, e0, O, F₀⟩ := J.exists_integral_point_and_gauge hInput30 w m c ha o
  obtain rfl := comp_injective2 e0
  obtain ⟨⟨f, k⟩, ⟨F, rfl, rfl⟩, -⟩ := J.existsUnique_lift2 ha (r := r) pr.wn.1 F₀
  obtain ⟨hAdjoint, hkAddTwo, G₁, ⟨φ₀, l₀, b⟩, q⟩ := frobeniusGauge_iff.1 F
  obtain ⟨_, _, _, -, -, -, -, -, n, n'⟩ := 𝔞.ok
  have a0 := map_ringHom2 hAdjoint constantCoeff
  have hMapMem : k.map constantCoeff ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := hLocalInput11 _ a0.1 (by
    obtain ⟨k₁, -, -, hKSpec, c₃, z, t, -⟩ := hInput30
    obtain ⟨E₁, o₁, e₁⟩ := frame_of_height_bound J.monic_relation_bound t m
    obtain ⟨E₂, o₂, e₂⟩ := O
    obtain ⟨g, hGSpec, rfl⟩ := e.approxData.inner_frame_apply_eq_matrix_sum _ _ a ha c₃ t.1 _ _ _ _ _ _ o₂ o₁
    refine J.mem_group_of_mul_left (e.w.V.subtype.comp e.ι) (G_map e.K.subtype eq_zero_of_zsmul_eq_zero (fun _ _ => trivial) w.1) ?_
    exact (C_mul6 _ _ _).symm.trans (mul_right_cancel3 o₂ (e₂.symm.trans (e₁.trans (Matrix.mul_assoc _ _ _).symm))) ▸
      mul_mem (G_map e.K.subtype eq_zero_of_zsmul_eq_zero (fun _ _ => trivial) hKSpec) hGSpec)
  have g1 : k ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := by
    rw [← nonsing_inv_mul_cancel_right _ k (bounded_det2 (map_ringHom2 a0 C))]
    refine mul_mem (congruent_to_one_in_group _ C _ (bounded_mul4 hAdjoint (nonsing_inv (map_ringHom2 a0 C))) fun i j u => ?_) (G_map (A' := ⊤) (C : e.W →+* FormalCoordinateData 1 e.W) (J.slotDegree (.id _)) (fun _ _ => trivial) hMapMem)
    have : (k * ((k.map constantCoeff).map C)⁻¹ - 1).map constantCoeff = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← inv_map (bounded_det2 a0), Matrix.map_one _ (map_zero _) (map_one _), sub_eq_zero]
      exact mul_nonsing_inv _ (bounded_det2 a0)
    exact not_isUnit_zero ((congrArg IsUnit (congrFun₂ this i j)).mp (u.map constantCoeff))
  have := (J.output.2 p e.toLoc).2.2.2.2.2.1
  have hRel : IsLiftedFrobeniusMatrix e a r.φ _ _ := ⟨φ₀, l₀, map_of_comp_eq2 b r.ι r.scale2.2.1⟩
  obtain ⟨a', ha', κ, hKappa, x', g, G₂, hGSpecAux, algebraicCoord, s, ⟨φ₁, l₁, b'⟩, q'⟩ := ok.exists_lift9 _ (c.pow_left 2) a ha _ _ _ (of_boundedStrip r) _ r.ρ N _ _ (𝔞.G'.map r.ι)
    ((𝔞.Γ * k).map r.ι) r.res.1 r.res.2.1 (J.prob ha o (J.posDef_succ_smul_sub_of_form_le r.of_boundedStrip.1) congMod_refl) (fun v => (r.res.2.2.2 _).2 ⟨f v, by simp⟩) hRel
    (isUnit_weightMinor_of_twist (abs_weight_dot_le_one _) r.of_boundedStrip.1 (commutesWithCalc_map q r.ι r.scale2.2.1) (J.lifted_frame_weight_condition ha r.of_boundedStrip.1 r.of_boundedStrip.2.1 hRel) (bounded_det2 (map_ringHom2 hAdjoint _)) (isWeightTriangular_map hkAddTwo _)
      (by rw [map_det3]; exact baseSubmodule2 n)) (gateInput_map2 pr.wn.2 _) (by rw [map_det3]; exact baseSubmodule2 n')
    (scaledMem_map (mul40 (J.scaledMem_of_pair congruent_to_one_in_group (J.frame_base_mem_group formRelation_main_properties hInput30)).1 (scaledMem_zero_of_mem_group (J.slotDegree C) g1)) _) (commutesWithCalc_map (computable_nat_mul q pr.stabilizer_proj_eq_of_cond_indep) r.ι r.scale2.2.1)
  rw [← frobTwist, ← map_frobTwist_eq r.scale2.2.1, frobTwist_mul_right q] at s
  rw [← map_frobenius_iterate_comm r.scale2.2.1] at q'
  obtain ⟨al, hOk⟩ := ok.alg _ (c.pow_left 2) a ha _ _ _ (of_boundedStrip r) N a' ha' κ _ _ _ (bounded_degree_of_adjusted r.of_boundedStrip.1 s)
  have := PowerSeriesFrobeniusLifts.hermitianDomain2 r
  have le : (r.ι.comp f).range ⊔ (r.ι.comp C).range ≤ r.ι.range := sup_le (fun _ ⟨_, e⟩ => ⟨_, e⟩) fun _ ⟨_, e⟩ => ⟨_, e⟩
  have up : ∀ v, IsAlgebraic ↥((r.ι.comp f).range ⊔ (r.ι.comp C).range) v → IsAlgebraic r.ι.range v := fun v h =>
    h.ringHom_of_comp_eq (Subring.inclusion le) (RingHom.id r.O)
      (Subring.inclusion_injective _) rfl
  obtain ⟨Γ', hΓ⟩ := (upper_mul ((J.hRelation3 J.pS).pair_double_level pr).up (upper_zero_of_automorphism hAdjoint)).2.1
  obtain ⟨f', k', F', t⟩ := norm_exp_div_two_mul r _ _ _ x' G₂ _ g (Witness.selectedChart_withinBounds e ha' l₁) (levelSubgroupEtaleReduction_holds p _ _ a'.t ⟨a'.eq_one_of_pow_eq_one_of_reduction, a'.torsion_bound_of_projection_inputs⟩ a'.intervalProjection2) hGSpecAux (fun i => up _ (al i))
    (fun i j => IsAlgebraic.of_smul (y := (p : r.ι.range) ^ (2 * (2 * N + 0))) (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ fun z =>
      r.of_boundedStrip.1.1.ne_zero (congrArg Subtype.val z))) (by
      have e1 : (g * (frobTwist r.φ₁ 𝔞.G 𝔞.Γ N * k).map r.ι * Γ'.map r.ι) i j = (p : r.O) ^ (2 * (2 * N + 0)) * g i j := by
        rw [mul_assoc, ← Matrix.map_mul, hΓ]
        simp [mul_apply, one_apply, apply_ite r.ι, mul_comm]
      exact (congrArg (IsAlgebraic r.ι.range) e1).mp (sum_mem fun l _ => mul_mem (up _ (hOk i l)) (isAlgebraic_algebraMap (⟨_, Γ' l j, rfl⟩ : r.ι.range)) :
        ∑ l, _ * r.ι (Γ' l j) ∈ Subalgebra.algebraicClosure r.ι.range r.O))) algebraicCoord
    (gateInput_map2 pr.wn.2 _) b' q'
  have hRelation : powerSeriesTransportCongruence a a' r N κ f f' (k'⁻¹ * frobTwist r.φ₁ 𝔞.G 𝔞.Γ N * k) := ⟨x', _, transport_of_local t, by
    rwa [mul_assoc, ← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det2 F'.1)]⟩
  obtain ⟨d, i, I, π, R⟩ := J.hDecompose4 r N 𝔞
  obtain ⟨z, Y, hY, -, -, tr⟩ := R.main_of_components5 _ (c.pow_left 2) a ha a' ha' κ f f' k k' _ _ hRelation F ⟨φ₁, l₁, F'⟩
  obtain ⟨t₀, ev, hTZero⟩ := R.ex
  obtain ⟨α, y, -, -, _, E', -, o', -⟩ := tr t₀ ev hTZero
  obtain ⟨y', E'', hE⟩ := a'.ex _ (e.ι.comp (constantCoeff.comp f')) _ _ o' fun v h =>
    (DFunLike.congr_fun (R.ev t₀ ev hTZero).2.1 _).symm.trans (congrArg ev ((congrArg i (J.eq_C_constantCoeff ha' h).symm).trans (J.constantLift ha' R.pd hY h)))
  exact ⟨a', _, ⟨y', κ * P.a, _⟩, ha, ha', m, K.levelSet_mul_mem hKappa m, f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨⟨φ₁, l₁, F'⟩, E'', hE, rfl⟩, by
    rwa [mul_assoc, K.gen_mul_inv J.monic_relation_bound m.1, mul_one]⟩)
end PureShimura2.LatticeModel.TriBits
