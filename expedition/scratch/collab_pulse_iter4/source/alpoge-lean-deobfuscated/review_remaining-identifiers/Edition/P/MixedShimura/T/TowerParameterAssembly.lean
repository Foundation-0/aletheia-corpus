/- Reading edition
Collects elementary tower-function inequalities for parameters and combines conjugate
count and size closure statements with other inputs to derive a main assembled statement.
-/

import P.MixedShimura.M.MonomialHeightTransfer
import P.MixedShimura.F.FieldInvariantBoundFromLocalWeights
import P.SpecialSubvarieties.L.LevelIndexedStatementFramework

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField
open ZilberPink3 (logT layeredSizeAtMost HasBoundedPresentation ForAllBoundedModels2 RelationInput RankPresentation StepFiber HeightAlternativeFromEstimates)
open ZilberPink3.P (logHeight2 extendedDegree heightsBoundedBy degree_height_of_input input_of_height_bound ratio_heights_le_two_mul exists_root_of_pow_eq fiber_defined_by expansion_mono_bound proportional_normalized)
open GrowthBounds (E ScaleAtLeast65536 Le le_E_succ_of_Le le_E_one_of_Le le_E up E_comp)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def BoundedAlgebraicCoordinateOrbit : Prop := ForAllBoundedModels2 6 fun g r M 𝔲 D R => ∀ p ∈ siegelBlockMatrices g r, ∃ T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p, IsPlaneNorm M 𝔲 T ∧
  ∀ (k : ComplexSubfield) [NumberField k], Special2.seq2 M ∈ k → (∀ i, coordinateRatio (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (coordinateRatio (MixedShimura2.co M T) i)) ∧ (HasBoundedDuplicationModel k (coordinateRatio (MixedShimura2.co M T))).ncard ≤ E 9 R
def sizeBoundSupClosure : Prop := ∀ g r (𝔲 : Sub r) R, SpannedByBounded 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, IsParabolicInfinitesimal A) → SizeAtMost2 𝔩 N →
  SizeAtMost2 (modular_uniform_below_budget g 𝔲 ⊔ 𝔩) (N + R)

lemma size_params_mono {g r M R R' : ℕ} {𝔲 : Sub r} {D : AsympMonotone g r M 𝔲} (h : HasBoundedPresentation D R) (l : R ≤ R') : HasBoundedPresentation D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
lemma tower_exponent_bounds {R c : ℕ} (hR8 : ScaleAtLeast65536 R) (h : c ≤ E 130 R) : 2 * (c + 1) ≤ E 131 R ∧ E 130 R ≤ E 30 (E 131 R) ∧
    E 170 (E 1 (E 30 (E 131 R))) + R ≤ E 350 R ∧ E 1 (E 1 (E 30 (E 131 R))) ≤ E 350 R := by
  simp only [E_comp, Nat.reduceAdd]
  exact ⟨le_E_succ_of_Le hR8 (Le.mul Le.discriminant_estimates_le_bound (Le.add (Le.pairSub h) Le.discriminant_estimates_le_bound)), up le_rfl,
    up (le_E_succ_of_Le hR8 (Le.add (Le.pairSub le_rfl) (Le.pairSub (le_E _ _)))), up le_rfl⟩
lemma parameter_bounds_le_tower {U c M μ n B : ℕ} (hContains4 : ScaleAtLeast65536 U) (h1 : c ≤ U) (h2 : M ≤ U) (h3 : μ ≤ U) (h4 : n ≤ U)
    (hB : B = 2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U)) : B ^ 2 ≤ E 1 U ∧ 8 * M ^ 2 ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧
      μ + n * n ≤ E 1 U ∧ U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ E 1 U := by
  subst hB
  have h5 := le_refl U
  refine ⟨le_E_one_of_Le hContains4 ?_, le_E_one_of_Le hContains4 ?_, le_E_one_of_Le hContains4 ?_, le_E_one_of_Le hContains4 ?_, le_E_one_of_Le hContains4 ?_⟩ <;>
  repeat' first | exact Le.pairSub (by assumption) | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul | apply Le.pow

set_option maxHeartbeats 600000 in
attribute [local irreducible] GrowthBounds.E in
theorem main_assembly_from_count_and_size (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (gc : GaloisTransportExists) (wt : WeightedTensor) (h0 : GlobalSections2) (go : growthFunctionExists 8) (al : dimensionFormula 8) (hLevelEight : nonconstantCurveLift 8)
    (li : BoundedAlgebraicCoordinateOrbit) (size_bound_sup_closure_holds : sizeBoundSupClosure) : HeightAlternativeFromEstimates := by
  classical
  intro bounded_family_statement_holds hb radius2 g M lv r 𝔲 D R hRBounds μ hμ 𝒢 pr a d H t p hp A1 A2 hLow
  have M0 := lv.1
  have hLevelSeven : logT 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  have hMLeR : M ≤ R := (le_E 95 M).trans hRBounds.1.1
  have hR8 : ScaleAtLeast65536 R := lv.large_level.mono hMLeR
  have A := Siegel2.ValuationGaloisDescent.isAut_of G.f.fieldTag
  have hu : depth4 𝔲 := D.symm
  have cut := fiber_defined_by (siegelBlockMatrices g r) D.θ pr (le_E 131 R) (a := a) (K := ⊤) fun _ => trivial
  have hV' : F.Closed2 (siegelBlockMatrices g r) D.coordForm (StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a) := cut.closure_subset2 (Set.subset_univ _)
  let a' : Option (Fin μ) → ℂ := fun o => o.elim (Special2.seq2 M) a
  have hFixEx : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => by
    rw [ex_eq_thetaRoot_pow_four M0, map_zpow₀]; exact congrArg (· ^ (4 : ℤ)) (h none)
  have cf : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → ∀ q q', F.GaloisRelated (siegelBlockMatrices g r) D.θ σ q q' → q ∈ StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a →
      ¬ D.IsOptimalAt (StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a) q → q' ∈ StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a ∧ D.complexDimension2 (D.toFamily2 q') = D.complexDimension2 (D.toFamily2 q) ∧
        ¬ D.IsOptimalAt (StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a) q' := fun σ s q q' c m n => by
    obtain ⟨hFirstCond, hSum8⟩ := ((G.f.hDyadicTheta _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al g M lv r 𝔲 D).1).2.2 σ (hFixEx σ s)).2 q q' c
    obtain ⟨hFixedFieldCondition, hFixedFieldConclusion⟩ := (hSum8 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
      ((fiber_defined_by _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun i => s (some i)).closure_subset2 subset_rfl)
    exact ⟨hFixedFieldCondition.1 m, hFirstCond, fun k => n (hFixedFieldConclusion k)⟩
  obtain ⟨c, hCProperty, radius2⟩ := radius2 g M lv r R hRBounds.1
  obtain ⟨boundWitness, f1, f2, hBoundSpec⟩ := tower_exponent_bounds hR8 hCProperty
  have bounded_family_statement_holds := bounded_family_statement_holds g M hLevelSeven r 𝔲 D _ (size_params_mono hRBounds (le_E 131 R)) g r (2 * (c + 1)) _ le_rfl le_rfl (by omega) boundWitness cut
  have hb := hb g M hLevelSeven r 𝔲 D _ (size_params_mono hRBounds (le_E 131 R)) μ (hμ.trans (le_E 131 R)) 𝒢
    fun F h => ⟨expansion_mono_bound (pr F h).1 (le_E 131 R) (le_E 131 R), (pr F h).2⟩
  have pm : p ∈ siegelBlockMatrices g r := hp.1
  obtain ⟨T, hTProperty, nm, hn⟩ := li g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R hRBounds p pm
  have hENineLe : E 9 R ≤ E 30 (E 131 R) := (up le_rfl).trans f1
  have hRLe := (le_E 130 R).trans f1
  have hLiftBound := hCProperty.trans f1
  clear boundWitness f1 hCProperty cut
  generalize E 30 (E 131 R) = U at *
  have hContains4 := hR8.mono hRLe
  obtain ⟨q0, hQThreshold, hQBound, hQProperty, hQ8⟩ := parameter_bounds_le_tower hContains4 hLiftBound (hMLeR.trans hRLe) (hμ.trans hRLe) (hRBounds.2.1.trans hRLe) rfl
  have hLeEU := hRLe.trans (le_E 1 U)
  have bQ := hContains4.E 1
  generalize E 1 U = Q at *
  obtain ⟨B, hTwoLeB, hB, q0, hQ8⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |(U : ℝ)| * (U ^ 3 * (1 + 4 * |(U : ℝ)|) + U) ≤ B ∧ (B * 2 ^ 0) ^ 2 ≤ Q ∧
      U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ Q :=
    ⟨2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U), le_add_of_nonneg_right (by positivity), by rw [Nat.abs_cast]; linarith,
      by rw [pow_zero, mul_one]; exact_mod_cast q0, by exact_mod_cast hQ8⟩
  have hScaleLower10 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  have hRadiusBound := radius2 _ (hScaleLower10 0).2 Q hLeEU q0
  refine or_iff_not_imp_right.2 fun hNoWitness => ?_
  have hT := hTProperty.1
  have hThetaSeparated : NonzeroScalarProportional (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (mem_orbit_hull _ hTProperty)
  obtain ⟨hPairProperty, -, hPairBound⟩ := cf (RingEquiv.refl ℂ) (fun _ => rfl) p T ⟨pm, hT, hThetaSeparated⟩ hp hLow
  obtain ⟨dg, -, -⟩ := degree_height_of_input h0 A2
  obtain ⟨-, Ha, H0⟩ := degree_height_of_input h0 A1
  rw [← ratios_eq_of_proportional hThetaSeparated] at dg ⊢
  have hExProperty := exists_root_of_pow_eq h0 (n := 8 * M ^ 2) (by positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = Special2.seq2 M by rw [Special2.seq2]; push_cast; rfl] at hExProperty
  have hHeightLeH : ∀ o, logHeight2 (a' o) ≤ H := by
    rintro (_ | i)
    exacts [hExProperty.2.trans_le H0, Ha i]
  let ξ := Sum.elim a' (coordinateRatio (D.θ T))
  let η := coordinateRatio (MixedShimura2.co M T)
  have nb : NumberField (⊥ : ComplexSubfield) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, hGeneratorsMem⟩ : ∃ (k : ComplexSubfield) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
      Module.finrank ℚ k ≤ Q * d := by
    obtain ⟨k₀, _, d0, m0⟩ := hExProperty.1.elim dg
    have hXiMem : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, numberField_sup_adjoin_range ⊥ fun i => Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base k₀ (hXiMem i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hXiMem)))).trans (d0.trans (Nat.mul_le_mul_right d hQThreshold))⟩
  have hFixBot : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → IsInertiaOnAlgebraic O σ → ∀ a ∈ (⊥ : ComplexSubfield), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ mem_sup_adjoin_range ⊥ ξ i
  have hSpecialMem : Special2.seq2 M ∈ k := mk (.inl none)
  obtain ⟨hFieldProperty, hFieldBound⟩ := hn k hSpecialMem fun i => mk (.inr i)
  replace hFieldBound := hFieldBound.trans hENineLe
  obtain ⟨k₁, _, hFieldLe, hEtaMem, hFieldExtension⟩ : ∃ (k₁ : ComplexSubfield) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ U * Module.finrank ℚ k := ⟨_, numberField_sup_adjoin_range k hFieldProperty, le_sup_left, mem_sup_adjoin_range k η, finrank_sup_adjoin_le_of_orbit_bound A k hFieldProperty hFieldBound⟩
  obtain ⟨y, hYSpec⟩ : ∃ y, specializationData4 M T k₁ y := ⟨fun i => ⟨η i, hEtaMem i⟩, hT, hFieldLe hSpecialMem, fun _ => rfl⟩
  have hConjugateExclusion : ∀ (σ : ℂ ≃+* ℂ) T', (∀ o, σ (a' o) = a' o) → F.GaloisRelated (siegelBlockMatrices g r) (MixedShimura2.co M) σ T T' → ¬ hasSmallSubSpecial 𝔲 (E 170 Q) T' := by
    rintro σ T' hσ powAct ⟨𝔫, n1, hIdealCondition, hIdealProperty, hIdealBound⟩
    obtain ⟨s1, s2, hComparison⟩ := sup_admissible_and_rank_increase l hu n1 hIdealCondition
    refine hNoWitness ⟨σ, T', _, fun i => hσ (some i), hFixEx σ hσ, ⟨pm, powAct.2.1, proportional_of_coordinate_ratios_eq (fun z => D.discriminant_ne_zero_of_adjoint pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, hComparison hIdealProperty, budget_mono2 (size_bound_sup_closure_holds g r 𝔲 R hRBounds.2.2.2 𝔫 _ n1.2.1 hIdealBound) f2⟩
    rw [ratios_eq_of_galois_translate (gradedTranslate_theta_of_co D powAct), ratios_eq_of_proportional hThetaSeparated]; ext i; simp [coordinateRatio]
  obtain ⟨hConjugatesFinite, hConjugatesBound⟩ := orbit_finite_and_card_le_finrank ⊥ k mk
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Module.finrank ℚ k := ⟨_, rfl⟩
  have hOneLeDelta : 1 ≤ δ := hδ ▸ Module.finrank_pos
  let 𝒮 := (hConjugatesFinite.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (hConjugatesFinite.diff (t := {ξ})), hδ]; exact (Set.ncard_le_ncard Set.diff_subset hConjugatesFinite).trans hConjugatesBound
  let I := Nat.log 2 δ + 1
  have hDeltaLePow : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have hPowLeTwoDelta : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := exists_dyadic_scale_sum_le 𝒮 (fun i baseHom2 => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧
      F.GaloisRelated (siegelBlockMatrices g r) (MixedShimura2.co M) σ T T') ∧ Sum.elim a' (coordinateRatio (D.θ T')) = baseHom2 ∧ smallAdmissibleCorrespondence 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |(U : ℝ)| B I
    (by linarith) (abs_nonneg _) (fun i S _ hS => by
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun x hx x' hx' e => by
        obtain ⟨_, -, rfl, -⟩ := hS x hx
        obtain ⟨_, -, rfl, -⟩ := hS x' hx'
        exact congrArg _ e]
      refine left_independent_input_proof D hT (hScaleLower10 i).1 (fun s hs k N S a b c d => bounded_family_statement_holds s hs k N S a b c (by rwa [one_div])) _
        (Finset.forall_mem_image.2 fun x hx => ?_)
      obtain ⟨T', ⟨σ, hσ, powAct⟩, rfl, nb⟩ := hS x hx
      obtain ⟨v1, v2, v3⟩ := cf σ hσ T T' (gradedTranslate_theta_of_co D powAct) hPairProperty hPairBound
      exact ⟨T', v1, v2, v3, rfl, nb⟩)
    ((Nat.cast_le.2 cS).trans (hDeltaLePow.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have hYProperty := ht_nonneg y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have hYNonneg : 0 ≤ Y := by rw [hY]; positivity
  have ValuationGaloisDescent : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(hScaleLower10 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  obtain ⟨heightThreshold, hl⟩ : ∃ heightThreshold, heightThreshold = 3 * H + 1 := ⟨_, rfl⟩
  have e1 := IsUniformizerLike.field_invariant_le_log_sum_of_local_weights G.f.fieldTag ⊥ 1 one_pos hFixBot _ ξ k 𝒮 (fun t => heightThreshold + U ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk
    (Set.Finite.coe_toFinset _) fun baseHom2 h' k' _ hFieldInclusion hFieldCondition => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨hFirstCond, hSum8⟩ := hj fun a => σ₀ (ξ a)
      show LaurentPoly k' _ (heightThreshold + U ^ 3 * (ht y * (1 / (B * 2 ^ j fun a => σ₀ (ξ a)) ^ 2) + Y))
      generalize j _ = i at hFirstCond hSum8 ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (place_bound_of_conjugate_ne wt h0 k' (hFieldInclusion (mk (.inl o))) (hFieldCondition (.inl o)) ho (hHeightLeH o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (conjugate_place_bound_of_orbit_card A wt ⊥ k k' hk one_pos hFixBot hFieldProperty hFieldBound s0 hFieldInclusion hFieldCondition (t := ht y * (1 / (B * 2 ^ i) ^ 2) + Y) (by positivity)
        fun σ _ s2 k₃ _ hExtensionLe rho_inv_mul_rho base_ad_cube_mul_vec => ?_).mono (fun _ x => x) (add_le_add (by rw [Nat.cast_one, Real.log_one]; linarith) le_rfl)
      have s1 : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      obtain ⟨T', -, -, powAct⟩ := gc g r M M0 hg.is_galois_of_algebraic_alg_closed _ (hFixEx _ s1) T hT
      have e' : Sum.elim a' (coordinateRatio (D.θ T')) = fun a => σ₀ (ξ a) := funext (by
        rintro (o | i)
        exacts [(fx o).symm, (congrFun (ratios_eq_of_galois_translate (gradedTranslate_theta_of_co D powAct)) i).trans (s2 (.inr i))])
      have e'' : coordinateRatio (MixedShimura2.co M T') = fun a => σ (η a) := ratios_eq_of_galois_translate powAct
      have p1 : specializationData4 M T k₃ fun a => ⟨η a, rho_inv_mul_rho a⟩ := ⟨hT, hExtensionLe hSpecialMem, fun _ => rfl⟩
      have p2 : specializationData4 M T' k₃ fun a => ⟨_, base_ad_cube_mul_vec a⟩ := ⟨powAct.2.1, hExtensionLe hSpecialMem, fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, rho_inv_mul_rho a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (ht_eq h0 fun i => (hYSpec.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, rho_inv_mul_rho a⟩) = ht y)]
        exact add_le_add le_rfl (ValuationGaloisDescent i hFirstCond)
      rw [← e'']
      rcases hSum8 with rfl | hPolar
      · exact ((hRadiusBound 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (hConjugateExclusion _ _ s1 powAct)).mono (fun O x => ⟨x,
          .inl fun o => ne (e'.symm.trans (congrArg _ (ratios_eq_of_proportional ((D.sep T hT T' powAct.2.1).2 o))))⟩) le
      · exact ((radius2 _ (hScaleLower10 i).2 (R + ⌈(B * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2
          (Nat.le_add_left _ _))) 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => hPolar ⟨T', ⟨_, s1, powAct⟩, e', x⟩).mono
          (fun O x => x) le
  have hBPos : 0 < B := by linarith
  have e2 : LaurentPoly k (DiagonalTorsion M 𝔲 T) (U * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ U hFieldLe).2 hFieldExtension
    (((hRadiusBound 𝔲 T T k₁ y y hu hYSpec hYSpec).2.resolve_right (hConjugateExclusion (RingEquiv.refl ℂ) T (fun _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left hYProperty hBPos (by rw [pow_zero, mul_one]; nlinarith)) (ValuationGaloisDescent 0 (Nat.zero_le _))))
  have hHeightBound := hb k k₁ (fun i => ⟨a i, mk (.inl (some i))⟩) T hPairProperty y _ hSpecialMem (fun i => mk (.inr i)) hYSpec nm (fun Φ a1 a2 a3 hPhiCondition => by
    by_contra! x
    have := hLevelEight g M lv r 𝔲 D _ Φ hV' a1 a3 hPhiCondition (by rwa [a2])
    exact hPairBound (by rwa [a2] at this)) e2
  have ha : ht (k := k) (fun i => ⟨a i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (ht_eq h0 fun i => (b i).symm).trans_le c
  have hLogDiscrNonneg : 0 ≤ logRootDiscriminant2 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY, ← hδ] at e1 hHeightBound
  have hOneLeDelta2 : (1 : ℝ) ≤ δ := Nat.one_le_cast.2 hOneLeDelta
  have hDiscrBound := le_mul_pow_of_coupled_bounds (L := logRootDiscriminant2 k + H) (logTerm5 := Real.log 4 + Real.log (1 : ℕ) + H) (W := ((2 * B) ^ 2) ^ c) (c := c) (heightThreshold := heightThreshold) hYProperty
    (add_nonneg hLogDiscrNonneg H0) (Nat.cast_nonneg U) hBPos hOneLeDelta2 (by linarith) (by positivity) (Nat.cast_le.2 cS) sj hB
    (by rw [add_mul _ H, add_right_comm]; exact add_le_add e1 (le_mul_of_one_le_right H0 (one_le_pow₀ hOneLeDelta2)))
    (hHeightBound.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg U)))
  rw [hl] at hDiscrBound
  have hCombinedBound := height_le_pow_of_auxiliary_bounds H0 (by positivity) hQ8 (hδ ▸ hGeneratorsMem) hQBound hDiscrBound
  have hTwoLeSize : (2 : ℝ) ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hHLeSize : H ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  generalize d + H + 2 = X at hTwoLeSize hHLeSize hCombinedBound ⊢
  have hOneLeQ : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have hXLePow : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith) hOneLeQ).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeQ (by linarith)) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨m1, rho_inv_mul_rho⟩ := monomial_degree_height_bound h0 D.α (x := F.embed2 (MixedShimura2.co M) (none, cc none) T) ⟨k₁, inferInstance, le_rfl, fun i => hEtaMem (i, _)⟩
    (fun i => ((degree_height_of_input h0 ⟨k₁, inferInstance, y, le_rfl, hYSpec.2.2, hCombinedBound⟩).2.1 (i, _) :)) (by linarith)
    fun i => (hRBounds.2.2.1 i).trans hLeEU
  have base_ad_cube_mul_vec := ratio_heights_le_two_mul h0 m1 rho_inv_mul_rho
  rw [ratio_monomial_eq_of_orthogonal D (proportional_normalized n0)] at base_ad_cube_mul_vec
  obtain ⟨k₂, n₂, z, hFieldInput, hZProperty, hZBound⟩ := input_of_height_bound h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    exacts [(Ha i).trans (by nlinarith), base_ad_cube_mul_vec i]) (by positivity) (by simpa using hQProperty)
  exact ⟨k₂, n₂, z, hFieldInput, hZProperty, hZBound.trans ((ZilberPink3.P.discriminant_estimates_le_bound bQ hTwoLeSize (by linarith)).trans (pow_le_pow_right₀ (by linarith) hBoundSpec))⟩
end MixedShimura2.Special2
