/- Reading edition
Rewrites polynomial equations in products of coordinates into equations in quotient
coordinates with doubled rank, proves additivity of heights on concatenations, and
assembles adjoint separation conclusions.
-/

import P.SpecialSubvarieties.A.AdjointSeparationImportedInputs
import P.Shimura.G.GaloisCompatibilityOfThetaCoordinates
import P.SpecialSubvarieties.S.SizeMonotonicityAndRefinement
import P.SpecialSubvarieties.D.DiscriminantAndHeightComparisons

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Bridge
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MixedShimura3.RelationInput
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (GaloisRelated coordForm IsOptimalAt)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht logRootDiscriminant2 isInertConjugate LaurentPoly specializationData4 smallAdmissibleCorrespondence hasSmallSubSpecial DiagonalTorsion HasBoundedDuplicationModel IsInertiaOnAlgebraic seq2 ratios_eq_of_proportional proportional_of_coordinate_ratios_eq ratios_eq_of_galois_translate ht_nonneg ht_eq mem_sup_adjoin_range numberField_sup_adjoin_range)
open ZilberPink3 (RelationInput RankPresentation StepFiber)
open ZilberPink3.P (logHeight2 degree_height_of_input input_of_height_bound ratio_heights_le_two_mul logHeight_eq_number_field)
open GrowthBounds (E Le le_E_one_of_Le)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MvPolynomial hiding funext
open PureShimuraBounds2 (flagWeightsSatisfy MonotoneWithAckermannLowerBound hxPolar)

theorem eliminate_product_coordinates {μ κ κ' : Type} [Fintype μ] [Fintype κ] [Fintype κ'] {m R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ × κ') ℤ)} (h : RankPresentation R 𝒢)
    (c : κ') (e : μ ⊕ κ' × κ' ≃ Fin m) : ∃ 𝒢' : Set (MvPolynomial (Fin m ⊕ κ) ℤ), RankPresentation (2 * R) 𝒢' ∧
      ∀ (a : μ → ℂ) (x : κ → ℂ) (y : κ' → ℂ), y c ≠ 0 → ((∀ G ∈ 𝒢', aeval (Sum.elim (Sum.elim a (coordinateRatio y) ∘ e.symm) x) G = 0) ↔
        ∀ G ∈ 𝒢, aeval (Sum.elim a fun i => x i.1 * y i.2) G = 0) := by
  let s : μ ⊕ κ × κ' → MvPolynomial (Fin m ⊕ κ) ℤ :=
    Sum.elim (fun i => .X (.inl (e (.inl i)))) fun i => .X (.inr i.1) * .X (.inl (e (.inr (i.2, c))))
  refine ⟨bind₁ s '' 𝒢, ?_, fun a x y n => Set.forall_mem_image.trans (forall₂_congr fun G m => ?_)⟩
  · rintro _ ⟨G, m, rfl⟩
    obtain ⟨p, k, q⟩ := h G m
    refine ⟨fun t ρ u v => ?_, k, ?_⟩
    · rw [aeval_bind₁, pow_mul ρ]
      refine (p _ (ρ ^ 2) (one_le_pow₀ u) ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity))
      rintro (i | i)
      · exact (congrArg _ (aeval_X _ _)).trans_le ((v _).trans (le_self_pow₀ u two_ne_zero))
      · rw [show s (.inr i) = .X _ * .X _ from rfl, map_mul, aeval_X, aeval_X, norm_mul, sq]
        exact mul_le_mul (v _) (v _) (norm_nonneg _) (zero_le_one.trans u)
    · rw [← aeval_eq_bind₁, aeval_def, eval₂_eq']
      refine IsWeightedHomogeneous.sum _ _ _ fun d w => ?_
      rw [← q (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
      refine (isWeightedHomogeneous_C _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ (d i))
      rcases i with i | i
      exacts [isWeightedHomogeneous_X ℤ _ _, (isWeightedHomogeneous_X ℤ _ (Sum.inr i.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl _))]
  · obtain ⟨-, k, q⟩ := h G m
    rw [aeval_bind₁, ← ZilberPink3.P.weighted_zero_iff_proportional a q ⟨(y c)⁻¹, inv_ne_zero n, rfl⟩]
    refine iff_of_eq (congrArg (fun z => aeval z G = 0) (funext ?_))
    rintro (i | i) <;> simp [s, coordinateRatio, div_eq_inv_mul, mul_left_comm]

theorem height_sum_elim {μ κ : Type} [Fintype μ] [Fintype κ] {m : ℕ} (e : μ ⊕ κ ≃ Fin m) {k : ComplexSubfield} [NumberField k] (a : μ → k) (b : κ → k) :
    ht (Sum.elim a b ∘ e.symm) = ht a + ht b := by
  rw [ht, ht, ht, ← add_div, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [Function.comp_apply, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

theorem congruence_level_embedding_holds {c R r : ℕ} (b : GrowthBounds.ScaleAtLeast65536 c) (h1 : R ≤ c) (h2 : r ≤ c) : 8 * R ^ 2 ≤ E 1 c ∧ 2 * (c + 1) ≤ E 1 c ∧ 2 * R ≤ E 1 c ∧
    R + r * r ≤ E 1 c ∧ R + R * r * (R * r) ≤ E 1 c ∧ c.factorial ≤ E 1 c := by
  have h5 := le_refl c
  refine ⟨le_E_one_of_Le b ?_, le_E_one_of_Le b ?_, le_E_one_of_Le b ?_, le_E_one_of_Le b ?_, le_E_one_of_Le b ?_, (Nat.factorial_le_pow c).trans (le_E_one_of_Le b ?_)⟩ <;>
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (apply Le.of_nat2; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

attribute [local irreducible] GrowthBounds.E in
theorem adjoint_separation_assembly (a : OptimalSubvarietyInputs) (y : AuxiliaryConstructionInputs) (powAct : GaloisTransportOfLieDomains) (l1 : SpecialSubvarietyAxioms) (fl : PureShimuraBounds2.K.boundedPrimitiveElementStatement) (weightPairs : GenericParameterExists) (go : MixedShimura2.growthFunctionExists 8) (al : MixedCoordinateModels.SliceSubvarietyAndDimension 8)
    (hLevelEight : MixedCoordinateModels.FiberConditionOfNoLift 8) (li : MixedShimura2.Special2.BoundedAlgebraicCoordinateOrbit) (hb : ZilberPink3.FiniteDegreeReductionBound) (radius2 : ZilberPink3.HeightGapAlternative) {F : ℕ → ℕ} {S : Scheme2} (inducedMap : MonotoneWithAckermannLowerBound F) (nm : PureShimuraBounds2.ExplicitInequalities2 F S)
    (mk : GaloisConjugateCompat F S) (assemble_theta_level_estimates : LevelChangeComparison F S) (bounded_family_statement_holds : LiftedCountingEstimates F S) (reduction_input_holds : HeightGapAlternative F S) (discriminant_estimate_of_inputs : uniformIntegralSizeFromHeight F S) (height_step_of_bundles : FieldExtensionHeightGap F S) : LiftedSourceBounds (hxPolar F) S := by
  intro g M lv i f R hRConditions μ hμ 𝒢 pr α d H t p hp A1 A2 hFinalCondition
  have hLevelConsequence := ThetaConjugacy.three_dvd_admissible_level lv
  have hZPLevel : ZilberPink3.logT 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  obtain ⟨f', z'⟩ := ThetaConjugacy.exists_data_with_bounded_zeta inducedMap nm a y powAct l1 fl go al lv f
  replace z' := z' R hRConditions
  have hRLower := hRConditions.2.1.1
  have hMLeR : M ≤ R := (GrowthBounds.le_E 95 M).trans hRConditions.1.1.1
  have hLevelMR : PureShimuraBounds2.logT M R := ⟨lv.1, hLevelConsequence, hMLeR⟩
  have hLevelThreeR : PureShimuraBounds2.logT 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) hRLower⟩
  have up := fun (m n : ℕ) (h : m ≤ n) => iterate_mono_count inducedMap h R
  have hIterateLower : ∀ n, PureShimuraBounds2.ScaleAtLeast65536 (F^[n] R) := fun n => hRLower.trans (up 0 n n.zero_le)
  have rc := (nm.nm _ M R hRConditions.2.1 hLevelMR).r
  obtain ⟨hInitialBound, hKAddTwo, hLower, hFirstTerm, hMulLe, hLeMulLeft⟩ := congruence_level_embedding_holds (hIterateLower 1) (up 0 1 zero_le_one) rc
  have E2 : E 1 (F^[1] R) ≤ F^[2] R := iterate_bound_step inducedMap (hIterateLower 1) le_rfl
  replace hInitialBound := hInitialBound.trans E2
  replace hKAddTwo := hKAddTwo.trans E2
  replace hLower := hLower.trans E2
  replace hFirstTerm := hFirstTerm.trans E2
  replace hMulLe := (hMulLe.trans E2).trans (up 2 5 (by norm_num))
  replace hLeMulLeft := (hLeMulLeft.trans E2).trans (up 2 5 (by norm_num))
  obtain ⟨ρ, hRhoCondition, hRhoAction, -⟩ := weightPairs _ (hIterateLower 2)
  have hIterateBound : PureShimuraBounds2.A 20 (F^[2] R) ≤ F^[5] R := (ackIterate_mono (show 20 ≤ 9 * 3 by norm_num) _).trans (ackIterate_le_iterate inducedMap 3 _)
  obtain ⟨c1, hConstCondition, radius2⟩ := radius2 g M lv i.r R hRConditions.1.1
  have hUpBound := level_bound_mono hRConditions (up 0 2 zero_le_two)
  have cut := ZilberPink3.P.fiber_defined_by f.toFamily2.X f.toFamily2.θ pr (up 0 2 zero_le_two) (a := α) (K := ⊤) fun _ => trivial
  have bs := ((S.C i.B.D).base M lv.1 hLevelConsequence).1
  have nb : NumberField (⊥ : ComplexSubfield) := NumberField.of_module_finite ℚ _
  have J : BoundedData i.𝒟 (S.C i.B.D) (S.C i.B.E) (F^[5] R) (F R) c1 (F R).factorial α ρ (StepFiber f.toFamily2.X f.toFamily2.θ 𝒢 α) := by
    refine ⟨hIterateLower 5, ⟨hConstCondition.trans (iterate_bound_step (m := 0) inducedMap hRLower le_rfl), up 1 5 (by norm_num), (Real.log_le_self (Nat.cast_nonneg _)).trans
      (Nat.cast_le.2 hLeMulLeft), Nat.factorial_pos _, fun j => (hRConditions.1.2.2.1 j).trans (up 0 5 (by norm_num)), le_trans ?_ hMulLe⟩, ?_, ?_,
      fun q u => ⟨u.1, f.model.ne q u.1⟩, fun σ s s' q q' c m n => ?_, fun q u => ?_,
      fun A u R' v w T T' k _ z z' => radius2 A u R' ((up 0 5 (by norm_num)).trans v) w _ T T' k z z' i.𝒟.symm,
      reduction_input_holds _ R hRConditions.2.1, height_step_of_bundles _ R hRConditions.2.2.2.1, discriminant_estimate_of_inputs _ R hRConditions.2.1, assemble_theta_level_estimates _ M R hRConditions.2.1 hLevelMR, fun s u k N T hTCondition v w o => ?_,
      fun x u n k k₁ _ _ α' ω e1 e2 z t t0 v1 v2 v3 hFirstRelation hSecondRelation => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_right ((S.C i.B.D).r M) hRConditions.1.2.1
      exact add_le_add hμ (Nat.mul_le_mul this this)
    · obtain ⟨k₀, _, _, m0⟩ := (degree_height_of_input a.h0 hRhoCondition).1
      have := numberField_sup_adjoin_range ⊥ fun j => Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base k₀ (m0 j)
      have m := mem_sup_adjoin_range ⊥ (fun _ : Unit => ρ) ()
      have le : ∀ k : ComplexSubfield, ρ ∈ k → ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range fun _ : Unit => ρ) ≤ k := fun k u =>
        sup_le bot_le (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun _ => u))
      have w := fun x (u : flagWeightsSatisfy (F^[2] R) x) => mem_field_of_fixed_by_aut a.G _ fun σ s => hRhoAction σ (s _ m) x u
      have hMemNextIterate := fun x (u : flagWeightsSatisfy (F R) x) => flagWeightsSatisfy_mono u (up 1 2 one_le_two)
      refine ⟨_, le, fun σ s => le (((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField
        fun q => SubfieldClass.ratCast_mem _ q) s, lv.1, hLevelConsequence, hg.is_galois_of_algebraic_alg_closed, w _ ?_, w _ (hMemNextIterate _ (nm.nm _ 3 R hRConditions.2.1 hLevelThreeR).ζ),
        w _ (hMemNextIterate _ (nm.nm _ M R hRConditions.2.1 hLevelMR).ζ), w _ (hMemNextIterate _ (nm.nm _ 3 R hRConditions.2.2.2.1 hLevelThreeR).ζ),
        fun σ s => mk g M lv i f R hRConditions σ fun x u => hRhoAction σ (s _ m) x (hMemNextIterate x u)⟩
      have := root_of_unity_bounded (n := 8 * M ^ 2) (by have := lv.1; positivity)
      rw [show Siegel2.ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = seq2 M by rw [seq2]; push_cast; rfl] at this
      exact flagWeightsSatisfy_mono this ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hMLeR 2)).trans hInitialBound)
    · obtain ⟨k, n, x, b1, b2, first_index_card_le_two_pow_T⟩ := hRhoCondition
      exact ⟨k, n, x, b1.trans hIterateBound, b2, first_index_card_le_two_pow_T.trans (Nat.cast_le.2 hIterateBound)⟩
    · obtain ⟨hModelRelation, hFieldDescent⟩ := ((a.G.f.hDyadicTheta _ _ _ _ _ _ _ _ _ f'.model f'.spec).2.2 σ (hRhoAction σ s _ z')).2 q q' c
      obtain ⟨hFixedFieldCondition, hFixedFieldConclusion⟩ := (hFieldDescent ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
        ((ZilberPink3.P.fiber_defined_by _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s').closure_subset2 subset_rfl)
      exact ⟨hFixedFieldCondition.1 m, hModelRelation, fun k => n (hFixedFieldConclusion k)⟩
    · obtain ⟨T, t1, t2, hTConclusion⟩ := li g M (lv.mono (by norm_num) le_rfl) _ _ _ R hRConditions.1 q u
      exact ⟨T, t1, t2, fun k _ v w => (hTConclusion k v w).imp_right fun o => o.trans ((iterate_bound_step (m := 0) inducedMap hRLower le_rfl).trans (up 1 5 (by norm_num)))⟩
    · refine (bounded_family_statement_holds g M hZPLevel i f _ hUpBound).2 _ _ (by omega) hKAddTwo cut s u k N T hTCondition v w (lt_of_le_of_lt ?_ o)
      rw [one_div]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (up 3 5 (by norm_num))) (by positivity)
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 (bs.model.ne _ u.1.2)
      let e := Fintype.equivFin (Fin μ ⊕ Fin ((S.C i.B.D).r M) × Fin ((S.C i.B.D).r M))
      obtain ⟨𝒢', g1, g2⟩ := eliminate_product_coordinates pr c e
      have hFiberEq : (StepFiber (MixedShimura2.siegelBlockMatrices g i.r) i.𝒟.θ 𝒢' fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = {T | (T, x.2) ∈ StepFiber f.toFamily2.X f.toFamily2.θ 𝒢 α} := by
        rw [show (fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = Sum.elim α (coordinateRatio ((S.C i.B.D).θ M x.2)) ∘ e.symm from funext fun j => by
          rw [Function.comp_apply, Function.comp_apply]
          rcases e.symm j with o | o
          exacts [e1 o, e2 o]]
        exact Set.ext fun T => and_congr (and_iff_left u.1.2).symm (g2 _ _ _ hc)
      have := hb g M hZPLevel _ _ _ _ hUpBound.1 _ (by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact (add_le_add hμ le_rfl).trans hFirstTerm) 𝒢'
        (fun G o => ⟨ZilberPink3.P.expansion_mono_bound (g1 G o).1 hLower hLower, (g1 G o).2⟩) k k₁ _ x.1 (hFiberEq.ge u) z t v1 v2 v3 hFirstRelation
        (hFiberEq ▸ hLevelEight g M lv _ _ _ hLevelConsequence _ _ _ _ bs _ (cut.closure_subset2 (Set.subset_univ _)) x u n) hSecondRelation
      rw [height_sum_elim] at this
      have := discrRootHeight_nonneg k
      have := ht_nonneg α'
      have := ht_nonneg ω
      exact le_trans ‹ht z ≤ _› (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((iterate_bound_step inducedMap (hIterateLower 2) le_rfl).trans (up 3 5 (by norm_num))))
        (by positivity))
  have hEOneLeIterate : E 1 (F^[5] R) ≤ F^[6] R := iterate_bound_step inducedMap (hIterateLower 5) le_rfl
  have hNestedELe : ∀ k ≤ 999, E k (E 1 (F^[5] R)) ≤ hxPolar F R := fun k o => (iterate_bound_step inducedMap (GrowthBounds.ScaleAtLeast65536.E (hIterateLower 5) 1) hEOneLeIterate o).trans (up 7 99 (by norm_num))
  refine (relationInput_bound_or_exists_galoisRelated_small a J hp A1 A2 hFinalCondition).imp (fun ⟨k, n, x, b1, b2, first_index_card_le_two_pow_T⟩ => ⟨k, n, x, b1, b2, first_index_card_le_two_pow_T.trans (pow_le_pow_right₀ ?_ (hNestedELe 1 (by norm_num)))⟩)
    fun ⟨σ, p', s, c, u⟩ => ⟨σ, p', s, c, u.imp (fun ⟨𝔫, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2⟩ => ⟨𝔫, n1, neg_one_zpow_mul_self3, hSubLe7, MixedShimura2.budget_mono2 hPeriod2 (hNestedELe 170 (by norm_num))⟩)
      fun ⟨U, Y, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2, hSizeBound⟩ => ⟨U, Y, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2, hSizeBound.trans (Nat.cast_le.2 (hEOneLeIterate.trans (up 6 99 (by norm_num))))⟩⟩
  linarith [(degree_height_of_input a.h0 A1).2.2, Nat.cast_nonneg (α := ℝ) d]
end ShimuraComponentBounds.Bridge
