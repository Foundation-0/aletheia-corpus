/- Reading edition
Restates the polynomial Lie height bound at the root level for a fixed level and combines
it with fiber height bounds and many structural inputs into a final assembly statement.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.Shimura.R.RelationCoordinatesAndKernelBounds

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura3.RelationInput
open MvPolynomial PureShimura2 MixedDatum
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (GaloisRelated formsOver)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht logRootDiscriminant2 isInertConjugate IsInertiaOnAlgebraic specializationData4 beta2 ratios_eq_of_proportional ratios_eq_of_galois_translate)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}
def _root_.MixedCoordinateModels.lieSizeHeightBound (level8 : ℕ) : Prop := ∀ g, ZilberPink3.holdsAtLevel level8 g fun M => ∀ r, ∃ c : ℕ, ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, specializationData4 M T k y →
  ∃ (𝔥 : Siegel2.Lie (g + r)) (N : ℕ), MixedShimura2.IsAdmissibleExtension 𝔥 T ∧ 𝔥 ≤ beta2 ⊥ T ∧ MixedShimura2.SizeAtMost2 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
end MixedShimura3.RelationInput
end
noncomputable section
namespace MixedShimura3.RelationInput
open PureShimura2 MixedDatum
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (GaloisRelated formsOver coordForm)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht logRootDiscriminant2 isInertConjugate LaurentPoly specializationData4 smallAdmissibleCorrespondence hasSmallSubSpecial DiagonalTorsion HasBoundedDuplicationModel seq2 ratios_eq_of_proportional proportional_of_coordinate_ratios_eq ratios_eq_of_galois_translate ht_nonneg ht_eq mem_sup_adjoin_range numberField_sup_adjoin_range)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : MixedShimura2.Sub r} {B : MixedDatum g}
variable (𝒟 : MixedShimura2.AsympMonotone g r M 𝔲) (C : B.D.ThetaFamilyData) (C' : B.E.ThetaFamilyData)
variable {𝒟 C C'} {K : ComplexSubfield} (a : OptimalSubvarietyInputs) (F : CoordinateFieldData 𝒟 C C' K) {x x' : B.P r}
include F
include a
omit a
omit F
set_option maxHeartbeats 400000 in
theorem _root_.MixedCoordinateModels.relation_bound_of_scheme_inputs {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) (radius2 : MixedCoordinateModels.UniformLevelExistenceCondition level8) (lc : MixedCoordinateModels.lieSizeHeightBound level8) (hb : MixedCoordinateModels.UniformFiberHeightBound level8) (assemble_theta_level_estimates : ThetaHeightComparison) (hModel15 : MixedCoordinateModels.ProductModelAndOrbitCriterion level8) (hLevelEight : MixedCoordinateModels.FiberConditionOfNoLift level8) (bounded_family_statement_holds : MixedCoordinateModels.CountingImpliesPositiveDimensionalLift level8) (S : Scheme2)
    (mk : MixedCoordinateModels.SchemeConjugationCompatibility level8 S) (auxInput4 : MixedCoordinateModels.SchemeSpecializationData level8 S) (reduction_input_holds : SmallOrValuationBound S) (discriminant_estimate_of_inputs : HeightBoundByDiscriminant S) (height_step_of_bundles : InertConjugateAlternative S) (hcLe2 : torsionLevelFromThreeBounds S) : MixedCoordinateModels.PolynomialBoundOrSmallConjugate level8 S := by
  classical
  intro g
  refine ZilberPink3.holdsAtLevel.mono (ZilberPink3.holdsAtLevel.conj2 (lb.good g) (ZilberPink3.holdsAtLevel.conj2 (hModel15 g) (ZilberPink3.holdsAtLevel.conj2 (hLevelEight g) (ZilberPink3.holdsAtLevel.conj2 (bounded_family_statement_holds g) (ZilberPink3.holdsAtLevel.conj2 (hb g)
    (ZilberPink3.holdsAtLevel.conj2 (radius2 g) (ZilberPink3.holdsAtLevel.conj2 (lc g) (ZilberPink3.holdsAtLevel.conj2 (mk g) (auxInput4 g))))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, hModel15, hLevelEight, bounded_family_statement_holds, hb, radius2, lc, mk, auxInput4⟩ r 𝔲 𝒟 hDProp B E V hVSub hV
  have A := Siegel2.ValuationGaloisDescent.isAut_of a.G.f.fieldTag
  have hu : MixedShimura2.Special2.depth4 𝔲 := 𝒟.symm
  have bs := ((S.C B.D).base M M0 hDProp).1
  have hV' := MixedShimura2.closed_of_coeff_set_subset (Set.subset_univ _) hV
  obtain ⟨⟨_, hWeighted⟩, -⟩ := hModel15 r 𝔲 𝒟 hDProp B _ _ _ bs
  obtain ⟨ζ, hHeightBound, auxInput4⟩ := auxInput4 r 𝔲 𝒟 hDProp B
  obtain ⟨ζ', hModel, mk⟩ := mk r 𝔲 𝒟 hDProp B
  have hDyadicTheta2 := (a.G.f.hDyadicTheta _ _ _ _ _ _ _ _ _ hWeighted auxInput4).2.2
  replace hLevelEight := hLevelEight r 𝔲 𝒟 hDProp B _ _ _ bs V hV'
  obtain ⟨K, _, hEInK, hZetaInK, F⟩ : ∃ (K : ComplexSubfield) (_ : NumberField K), (∀ ⦃t⦄, t ∈ E → t ∈ K) ∧ ζ ∈ K ∧ CoordinateFieldData 𝒟 (S.C B.D) (S.C B.E) K := by
    let E₀ : ComplexSubfield := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
    have hNumberField : NumberField E := ⟨⟩
    have : NumberField E₀ := hNumberField
    have m := mem_sup_adjoin_range E₀ ![seq2 M, ζ, ζ', (S.C B.D).ζ 3, (S.C B.D).ζ M, (S.C B.E).ζ 3]
    exact ⟨_, numberField_sup_adjoin_range E₀ fun i => by
      fin_cases i
      exacts [MixedShimura2.Special2.is_algebraic_level_constant M0, hHeightBound, hModel, ((S.C B.D).base 3 three_pos dvd_rfl).2, ((S.C B.D).base M M0 hDProp).2,
        ((S.C B.E).base 3 three_pos dvd_rfl).2], le_sup_left (a := E₀), m 1, M0, hDProp, hg.is_galois_of_algebraic_alg_closed, m 0, m 3, m 4, m 5,
      fun σ s x x' c => (mk σ (s _ (m 2)) x c.1).2 x' c⟩
  obtain ⟨n, hn⟩ := MixedShimura2.Special2.exists_bounded_conjugate_count a.G a.l a.b hg 𝒟
  obtain ⟨c1, radius2⟩ := radius2 r
  obtain ⟨c2, reduction_input_holds⟩ := reduction_input_holds B.D
  obtain ⟨bE, height_step_of_bundles⟩ := height_step_of_bundles B.E
  obtain ⟨c, l1, hCTwoLe, hFinLe⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ bE ≤ c := ⟨c1 + c2 + bE, by omega⟩
  obtain ⟨hLc, lc⟩ := lc r
  obtain ⟨hDual, discriminant_estimate_of_inputs⟩ := discriminant_estimate_of_inputs B.D
  obtain ⟨thetaConst, hLinear, hThetaLevel, assemble_theta_level_estimates⟩ := assemble_theta_level_estimates _ (S.C B.D) M M0 hDProp
  obtain ⟨C, bounded_family_statement_holds⟩ := bounded_family_statement_holds r 𝔲 𝒟 hDProp B _ _ _ bs V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨μ, _, α, 𝒢, g1, g2⟩ := eval2 (K := K) (MixedShimura2.closed_of_coeff_set_subset hEInK hV)
  obtain ⟨hbSpec, hb⟩ := hb r 𝔲 𝒟 _ 𝒢 g1
  obtain ⟨frobBound, hFrobSpec⟩ := MixedShimura2.Special2.IsUniformizerLike.additional_joint_input_proof a.G.f.fieldTag K
  obtain ⟨N, hNProp, exists_unramified_level⟩ := MixedShimura2.Special2.IsUniformizerLike.exists_unramified_level K
  obtain ⟨branchData, hBranchSpec, hcLe2⟩ := kernel_bound_of_field_degree (B := B) (M := M) a b hcLe2 hu
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 1 + |hbSpec| + |hDual| + |thetaConst| + n ^ 3 * (1 + 4 * |C|) + n := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 14 * P ^ 4 := ⟨_, rfl⟩
  have hTwoLeBeta : 2 ≤ β := by
    linarith [one_le_pow₀ (show 1 ≤ P by rw [hP]; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have hTwoLeSq : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith
  obtain ⟨radiusBound, hRadiusSpec⟩ := radius2 _ hTwoLeSq
  have hLogNNonneg := Real.log_natCast_nonneg N
  have lL := Real.log_natCast_nonneg hLinear
  have α0 := ht_nonneg α
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have hWNonneg : 0 ≤ W := by rw [hW]; positivity
  refine ⟨⌈((n + 14 * P ^ 4 * (|frobBound| + Real.log N + n ^ 3 * (Real.log hLinear + W) + (n + 1) * W + 1 + ht α + |thetaConst|) + 2) *
    finrank ℚ K ^ (2 * c + 2)) ^ hLc⌉₊ + branchData * finrank ℚ K ^ hBranchSpec + (radiusBound + ⌈((β * 2 ^ 0) ^ 2) ^ c2⌉₊), (2 * c + 2) * hLc + hBranchSpec,
    fun d p hp dl hDeg => or_iff_not_imp_right.2 fun hNotRight => ?_⟩
  have pm : p ∈ B.X r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, hTMem, nm, hn⟩ := hn p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have hXMem : x ∈ B.X r := ⟨hTMem.1, ex ▸ pm.2⟩
  have hRefl : ∀ {κ : Type} (v : κ → ℂ), NonzeroScalarProportional v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have hStateRel : NonzeroScalarProportional (stateAt 𝒟.θ ((S.C B.D).θ M) p) (stateAt 𝒟.θ ((S.C B.D).θ M) x) :=
    proportional_product2 ((𝒟.sep _ pm.1 _ hTMem.1).2 (MixedShimura2.mem_orbit_hull _ hTMem)) (ex ▸ hRefl _)
  obtain ⟨periodWitness, hPeriodSpec⟩ := (((hDyadicTheta2 (RingEquiv.refl ℂ) rfl).2 p x ⟨pm, hXMem, hStateRel⟩).2 E fun _ _ => rfl).2 V hV
  obtain ⟨d1, k, _, hk, hKProp⟩ := MixedShimura2.Special2.finrank_adjoin_ratios_le A E K hEInK dl (ratios_eq_of_proportional hStateRel)
  have hKLe : K ≤ k := hk ▸ le_sup_left
  obtain ⟨m1, hModelSpec⟩ := F.mem_hom_iff_intertwines a hXMem hKLe fun i => hk ▸ mem_sup_adjoin_range K _ i
  obtain ⟨hnFst, hCardLe68⟩ := hn k (hKLe F.z) m1
  have hConjugate : ∀ (σ : ℂ ≃+* ℂ) x', (∀ t ∈ K, σ t = t) → GaloisRelated (B.X r) (stateAt 𝒟.θ ((S.C B.D).θ M)) σ x x' →
      ¬ hasSmallSubSpecial 𝔲 radiusBound x'.1 ∧ ¬ H.Small2 B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c2) := fun σ x' s powAct => not_or.1 fun u => by
    refine hNotRight ⟨σ, x', fun t m => s t (hEInK m), ⟨pm, powAct.2.1, proportional_of_coordinate_ratios_eq (fun z => hWeighted.ne p pm (funext fun i => by
      simpa using congrFun z i)) (by rw [ratios_eq_of_galois_translate powAct, ratios_eq_of_proportional hStateRel]; ext i; simp [coordinateRatio])⟩, u.imp
      (fun ⟨𝔫, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2⟩ => ⟨𝔫, n1, neg_one_zpow_mul_self3, hSubLe7, MixedShimura2.budget_mono2 hPeriod2 (le_add_left le_self_add)⟩) fun ⟨U, Y, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2, hLast⟩ =>
        ⟨U, Y, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2, hLast.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_add_left le_add_self)))⟩⟩
  obtain ⟨hDegFst, hDegSnd⟩ := hConjugate (RingEquiv.refl ℂ) x (fun _ _ => rfl) ⟨hXMem, hXMem, hRefl _⟩
  clear hNotRight
  replace hnFst : ∀ i, IsAlgebraic ℚ (combinedThetaRatios 𝒟 (S.C B.D) (S.C B.E) x i) := Sum.rec hnFst fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, hModelSpec i⟩ : k))
  obtain ⟨k₁, _, hKLeKOne, hCoordsIn, hCardLe68, hRest⟩ : ∃ (k₁ : ComplexSubfield) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, combinedThetaRatios 𝒟 (S.C B.D) (S.C B.E) x i ∈ k₁) ∧
      (HasBoundedDuplicationModel k (combinedThetaRatios 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n ∧ finrank ℚ k₁ ≤ n * finrank ℚ k := by
    have := numberField_sup_adjoin_range k hnFst
    have u : (HasBoundedDuplicationModel k (combinedThetaRatios 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (hModelSpec i)).trans (s' _ (hModelSpec i)).symm))
      (MixedShimura2.Special2.orbit_finite_and_card_le_finrank k _ fun i => mem_sup_adjoin_range k (combinedThetaRatios 𝒟 (S.C B.D) (S.C B.E) x) (Sum.inl i)).1).trans hCardLe68
    exact ⟨_, this, le_sup_left, mem_sup_adjoin_range k _, u, MixedShimura2.Special2.finrank_sup_adjoin_le_of_orbit_bound A k hnFst u⟩
  obtain ⟨y, periodPoints2⟩ : ∃ y, specializationData4 M x.1 k₁ y := ⟨_, (F.periodPoints2 hXMem (hKLe.trans hKLeKOne) hCoordsIn).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = coordinateRatio ((S.C B.D).θ M x.2) i := ⟨fun i => ⟨_, hModelSpec (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, hZMem, hZEq⟩, lv⟩ := assemble_theta_level_estimates _ hXMem.2 k ω (hKLe F.hDetNe22) (hKLe F.hZetaMem11) hω
  obtain ⟨hSpecialFst, hSpecialSnd⟩ := MixedShimura2.Special2.orbit_finite_and_card_le_finrank K k fun i => hModelSpec (.inl i)
  obtain ⟨𝒮, hFinsetEq, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = HasBoundedDuplicationModel K (coordinateRatio (stateAt 𝒟.θ ((S.C B.D).θ M) x)) \ {coordinateRatio (stateAt 𝒟.θ ((S.C B.D).θ M) x)} ∧
      𝒮.card ≤ finrank ℚ k := ⟨hSpecialFst.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ hSpecialFst.diff]; exact (Set.ncard_le_ncard Set.diff_subset hSpecialFst).trans hSpecialSnd⟩
  have hFinrankPos : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, hFinrankLePow, hPowLeTwiceFinrank⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := MixedShimura2.Special2.exists_dyadic_scale_sum_le 𝒮 (fun i baseHom2 => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ t ∈ K, σ t = t) ∧
      GaloisRelated (B.X r) (stateAt 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧ coordinateRatio (stateAt 𝒟.θ ((S.C B.D).θ M) x') = baseHom2 ∧
      smallAdmissibleCorrespondence 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ levelPowerOperator B.E (((β * 2 ^ i) ^ 2) ^ c) (B.flipFirstBlock x') (B.flipFirstBlock x)) |C| β I (by linarith)
    (abs_nonneg C) (fun i s _ hS => by
      have hTwoLeScaled : 2 ≤ β * 2 ^ i := hTwoLeBeta.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      refine card_image_le_of_large_finset hTwoLeScaled (fun f => bounded_family_statement_holds x hXMem (Siegel2.F.dim (B.X r) (coordForm (stateAt 𝒟.θ ((S.C B.D).θ M))) (toFamily2 M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans hTwoLeScaled)))) s fun t ht => ?_
      obtain ⟨x', ⟨σ, hσ, powAct⟩, e, nb⟩ := hS t ht
      obtain ⟨e', hConjSpec⟩ := (hDyadicTheta2 σ (hσ _ hZetaInK)).2 x _ powAct
      obtain ⟨v, j⟩ := (hConjSpec E fun t m => hσ t (hEInK m)).2 V hV
      exact ⟨x', ⟨v.1 (periodWitness.1 hp), e', nb⟩, fun u => hDeg (hPeriodSpec (j u)), e⟩)
    ((Nat.cast_le.2 cS).trans (hFinrankLePow.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have hYBound := ht_nonneg y
  have z0 := ht_nonneg z
  have hDiscrNonneg : 0 ≤ logRootDiscriminant2 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have hYNonneg : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + logRootDiscriminant2 k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + logRootDiscriminant2 k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s hWidthBound hExponentBound hShiftBound => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right hWidthBound (sq_nonneg _)) ((dyadic_scale_power_bounds hTwoLeBeta hPowLeTwiceFinrank u v).2.2.2 s hExponentBound hShiftBound)
  have hLeSpecial := fun i u c' v w hWidthBound => le i u c' v w 0 hWidthBound le_rfl (sq_nonneg _)
  simp only [add_zero] at hLeSpecial
  have e1 := hFrobSpec _ _ k 𝒮 (fun t => Real.log N + n ^ 3 * ((ht y + ht z + logRootDiscriminant2 k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log hLinear + Y)))
    hk hFinsetEq fun baseHom2 h' k' _ levelStepCount xiLift => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := hFinsetEq.le h'
      obtain ⟨jWitness, hjSpec⟩ := hj fun i => σ₀ (coordinateRatio (stateAt 𝒟.θ ((S.C B.D).θ M) x) i)
      refine MixedShimura2.Special2.conjugate_place_bound_of_orbit_card A a.wt K k k' hk hNProp exists_unramified_level hnFst hCardLe68 s0 levelStepCount xiLift (by positivity) fun σ s1 s2 k₃ _ hSubfieldLe hBound hMul => ?_
      generalize j _ = i at jWitness hjSpec ⊢
      obtain ⟨x', powAct, e⟩ := F.powAct a s1 hXMem
      have e' := (ratios_eq_of_galois_translate powAct).trans (funext s2)
      obtain ⟨p1, hPeriodFst⟩ := F.periodPoints2 hXMem (hKLe.trans hSubfieldLe) hBound
      obtain ⟨p2, hPeriodSnd⟩ := F.periodPoints2 powAct.2.1 (hKLe.trans hSubfieldLe) (e ▸ hMul)
      have hy := (ht_eq a.h0 fun i => (p1.2.2 i).trans (periodPoints2.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + logRootDiscriminant2 k by linarith)
      have hz := (ht_eq a.h0 fun i => (hPeriodFst.2 i).trans (hZMem.2 i).symm).trans_le (show ht z ≤ ht y + ht z + logRootDiscriminant2 k by linarith)
      have A2 := (dyadic_scale_power_bounds hTwoLeBeta hPowLeTwiceFinrank jWitness l1).2.1.trans' hTwoLeBeta
      rw [← e]
      rcases hjSpec with rfl | hPolar
      · by_cases o : x'.1 ∈ Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) x.1)
        · refine MixedShimura2.Special2.LaurentPoly.mono (valuation_bound_add_log a.wt hThetaLevel ((reduction_input_holds _ hTwoLeSq _ _ k₃ _ hPeriodFst hPeriodSnd.1).resolve_left hDegSnd) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨inertConj_comp m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.snd_not_mem_orbit_of_theta_ratios_ne hXMem powAct.2.1 (e'.trans_ne ne) o ((lv _ powAct.2.1.2 O v (inertConj_comp m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith [hLeSpecial 0 jWitness _ hCTwoLe _ hz]
        · exact ((hRadiusSpec 𝔲 _ _ k₃ _ _ hu p1 p2).2.resolve_right (hConjugate _ _ s1 powAct).1).mono (fun O m => ⟨inertConj_comp m .inl, trivial, .inl o⟩)
            (by linarith [hLeSpecial 0 jWitness _ l1 _ hy])
      obtain ⟨_, hRadius⟩ := radius2 _ A2
      rcases (hRadius 𝔲 _ _ k₃ _ _ hu p1 p2).1 with w | ⟨𝔮, N₁, hWidthBound, w⟩
      · exact w.mono (fun O m => ⟨inertConj_comp m .inl, trivial⟩) (by linarith [hLeSpecial i jWitness _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, hFieldEq, hEmbed⟩ := exists_conjugate_field_bounded σ hk (k₃ := k₃) (fun t u => (s1 t u).symm ▸ hSubfieldLe (hKLe u)) fun i => hMul (.inr (.inl i))
      rcases height_step_of_bundles _ A2 _ _ k₀ (k ⊔ k₀) ⟨flip_mem_domain powAct.2.1, inferInstance, s1 _ F.hZetaThreeMem ▸ hFieldEq _ (hKLe F.hZetaThreeMem), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.hCompat7 s1 powAct) (s, t)) (hFieldEq _ (hModelSpec (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨flip_mem_domain hXMem, inferInstance,
          le_sup_left (a := k) (hKLe F.hZetaThreeMem), fun s t => le_sup_left (a := k) (hModelSpec (.inr (.inr (.inr (s, t)))))⟩ with ⟨U, N₂, v⟩ | v
      · exact (hPolar ⟨x', ⟨σ, s1, powAct⟩, e', ⟨𝔮, N₁, hWidthBound.trans (dyadic_scale_power_bounds hTwoLeBeta hPowLeTwiceFinrank jWitness l1).2.2.1, w⟩, U, N₂, v.1, v.2.1, v.2.2.1,
          v.2.2.2.1.trans (dyadic_scale_power_bounds hTwoLeBeta hPowLeTwiceFinrank jWitness hFinLe).2.2.1, v.2.2.2.2⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le hSubfieldLe hEmbed)).1 v).mono (fun O m => inertConj_symm (inertConj_comp m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith [le i jWitness _ hFinLe (logRootDiscriminant2 k₀) _ (by linarith) (Nat.cast_nonneg _) f2])
  have hSumLe : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + logRootDiscriminant2 k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + logRootDiscriminant2 k) / β + Y :=
    fun c' v u w => (hLeSpecial 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (dyadic_scale_power_bounds hTwoLeBeta hPowLeTwiceFinrank (Nat.zero_le _) v).2.1) le_rfl)
  have e2 := discriminant_estimate_of_inputs _ k z _ hZMem (((reduction_input_holds _ hTwoLeSq _ _ k z hZMem hZMem.1).resolve_left hDegSnd).mono (fun _ => .inl) (hSumLe _ hCTwoLe _ (by linarith)))
  have hBoundK := hb k k₁ (Sum.elim (fun i => ⟨_, hKLe (α i).2⟩) ω) {T | (T, x.2) ∈ V} ((g2 _ hXMem.2 (bs.model.ne _ hXMem.2)).trans (by
      rw [show Sum.elim (fun i => (α i : ℂ)) (coordinateRatio ((S.C B.D).θ M x.2)) = fun i => ((Sum.elim (fun i => ⟨_, hKLe (α i).2⟩) ω : _ → k) i : ℂ)
        from funext (Sum.rec (fun _ => rfl) fun i => (hω i).symm)])) x.1 (periodWitness.1 hp) y _ (hKLe F.z) m1 periodPoints2 nm
    (hLevelEight x (periodWitness.1 hp) fun u => hDeg (hPeriodSpec u)) (((a.wt k).2.2.2 k₁ _ _ n hKLeKOne).2 hRest (((hRadiusSpec 𝔲 _ _ k₁ y y hu periodPoints2 periodPoints2).2.resolve_right hDegFst).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, trivial, .inr u⟩) (hSumLe _ l1 _ (by linarith))))
  rw [show ht (Sum.elim (fun i => ⟨_, hKLe (α i).2⟩) ω : _ → k) = ht α + ht ω by
    rw [← ht_eq a.h0 (y := α) (y' := fun i => (⟨_, hKLe (α i).2⟩ : k)) fun _ => rfl]
    simp only [ht, Fintype.sum_sum_type, add_div, Sum.elim_inl, Sum.elim_inr]] at hBoundK
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 hFinrankPos
  have hHeightEst := le_mul_of_coupled_linear_bounds (Z := (finrank ℚ k : ℝ) ^ (2 * c + 2)) (W := W) hYBound z0 (ht_nonneg ω) hDiscrNonneg (Nat.cast_nonneg n) hOneLeFinrank hLogNNonneg lL α0 hYNonneg
    (Nat.cast_le.2 cS) (pow_le_pow_right₀ hOneLeFinrank le_add_self) (by
      rw [hY, mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeFinrank (by omega)) hWNonneg) hP (sj.trans_eq (by rw [hβ])) e1 (hβ ▸ e2) hZEq (hβ ▸ hBoundK)
  obtain ⟨𝔥, N', s1, s2, hWitness, hRest2⟩ := lc _ k₁ y periodPoints2
  refine hcLe2 p x.1 𝔥 N' k pm hTMem s1 s2 hWitness (fun i => ex ▸ hModelSpec (.inr (.inr (.inr i)))) _ (absorb_degree_polynomial d1 (by positivity) hKProp (hRest2.trans
    (pow_le_pow_left₀ (by positivity) (le_trans ?_ hHeightEst) _)))
  have : (finrank ℚ k₁ : ℝ) ≤ n * finrank ℚ k := by exact_mod_cast hRest
  linarith
end MixedShimura3.RelationInput
end
