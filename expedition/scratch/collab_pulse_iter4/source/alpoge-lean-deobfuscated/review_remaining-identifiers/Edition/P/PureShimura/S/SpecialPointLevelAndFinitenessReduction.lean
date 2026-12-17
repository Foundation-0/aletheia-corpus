/- Reading edition
Relates flat subalgebras and dimensions at special points and finds frame points of
bounded degree. It derives finiteness of special subvarieties from a polynomial level
bound plus many structural hypotheses.
-/

import P.PureShimura.C.CountingMaximalSpecialSubvarieties
import P.PureShimura.F.FiniteMaximalWeaklySpecialSubsets
import P.PureShimura.P.PolynomialBoundArithmeticForDescent
import P.PureShimura.P.PartnerSubalgebraMembership
import P.PureShimura.Z.ZilberPinkStructuralHypotheses
import P.PureShimura.S.SpecialPointDensityCriterion
import P.PureShimura.A.ArithmeticSaturationUnderSubgroups

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ZilberPinkStatement2
open Matrix Module PureShimura2.L PureShimura2.LinearGroup Set
open Siegel2.F (coordForm)
variable {D : Datum2} {U V W : RationalSubspace D.n} {x y : Vec2 D.n ℝ}

def SpecialPointLevelBound (S : Scheme2) (D : Datum2) : Prop := ∃ c : ℕ, ∀ y k, (S.C D).Support2 k y → D.IsSpecialPoint y → ∃ N, D.KernelTestBounds y N ∧ N ≤ (finrank ℚ k + 2) ^ c

theorem reduce_inf_le_of_dim_le (h : D.TorsionMatrixCompatibility U y) (h' : D.TorsionMatrixCompatibility V y) (l : V ≤ U) (m : D.hFinMod U y ≤ D.hFinMod V y) : project2 U ⊓ D.pp y ≤ project2 V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 l)) (by rw [finrank_inf_pp_eq_two_mul h, finrank_inf_pp_eq_two_mul h']; omega)).ge.trans inf_le_left
theorem le_flat_bound_of_dim_le (h : D.TorsionMatrixCompatibility U y) (t : D.IsMinimalLie V y) (l : V ≤ U) (m : D.hFinMod U y ≤ D.hFinMod V y) : V ≤ commutatorPreimage D U V := by
  have p := reduce_inf_le_of_dim_le h t.1 l m
  have i : ∀ v, v ∈ commutatorPreimage D U V ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ v ∈ V := fun v => by simp [commutatorPreimage, Submodule.mem_iInf]
  refine (t.2 (V ⊓ commutatorPreimage D U V) (fun a a1 b b1 => ⟨t.1.2.1 a a1.1 b b1.1, (i _).2 fun u c => ?_⟩) fun w a =>
    realSpan_inf.ge ⟨a.1, mem_real_span_iff_rho_add_central.2 fun φ => (i _).2 fun u c => ?_⟩).trans inf_le_right
  · rw [base_scale_input]
    exact add_mem (t.1.2.1 _ ((i a).1 a1.2 u c) b b1.1) (t.1.2.1 a a1.1 _ ((i b).1 b1.2 u c))
  · rw [← functional_comp_realMatrix_mulVec, ← ad_rat_cast_real]
    have n := ad_mulVec_mem_of_generators h.2.2 _ (h.2.2 u c)
    obtain ⟨a1, w, rfl : ad D.L ℝ y *ᵥ w = _⟩ := a
    have z : ad D.L ℝ (countable_algebraicClosure_rat u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ countable_algebraicClosure_rat u) *ᵥ y = 0 := by
      rw [ad_mul_vec_antisymm, mulVec_add, ad_sq_on_pp_eq_neg h.1 (x := ad D.L ℝ y *ᵥ countable_algebraicClosure_rat u) ⟨_, rfl⟩, add_neg_cancel, neg_zero]
    have j := base_scale_input (L := D.L) (countable_algebraicClosure_rat u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ countable_algebraicClosure_rat u) y w
    rw [z, ad_zero, zero_mulVec, zero_add] at j
    have k := p ⟨realSpan_isSub h.2.1 _ (add_mem (cast_mem_realSpan c) n) _ (realSpan_le_realSpan_iff.2 l a1), _, j.symm⟩
    rw [Lie.monoElt, ad_add, add_mulVec] at k
    exact mem_real_span_iff_rho_add_central.1 ((add_mem_cancel_right (realSpan_isSub t.1.2.1 _ (p ⟨n, _, rfl⟩) _ a1)).1 k) φ
theorem hTLe6 (overflow_le_bucket_capacity : F.SpecialLieStructure) (h : D.TorsionMatrixCompatibility U y) (t : D.IsMinimalLie V y) (l : V ≤ U) (m : D.hFinMod U y ≤ D.hFinMod V y) (h' : D.TorsionMatrixCompatibility U x)
    (t' : D.IsMinimalLie W x) (l' : W ≤ U) : W ≤ V := by
  have ir := bracket_mem_of_generators (L := D.L) (U := U) (V := V) (W := project2 V) fun u a v b =>
    cast_mem_realSpan ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (le_flat_bound_of_dim_le h t l m b) u) a)
  have n : D.TorsionMatrixCompatibility V x := ⟨h'.1, t.1.2.1, fun v b => by
    obtain ⟨a, a1, a2⟩ := (overflow_le_bucket_capacity D U x h').2.2.1
    have := mem_realSpan_centralizer_iff.1 a2 _ (cast_mem_realSpan (l b))
    rw [ad_mul_vec_antisymm, neg_eq_zero, ad_sub, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (cast_mem_realSpan b)⟩
  exact t'.2 V t.1.2.1 ((inf_le_inf_right _ (realSpan_le_realSpan_iff.2 l')).trans (reduce_inf_le_of_dim_le h' n l ((periodCoordinate_le_of_compatible h h'.1).trans (m.trans (periodCoordinate_le_of_compatible n h.1)))))
theorem orbit_image_eq {Γ : Subgroup (IntGL D.n)} {γ} (g : γ ∈ Γ) (S : Set (Vec2 D.n ℝ)) : orbitSet Γ (act2 γ '' S) = orbitSet Γ S := Subset.antisymm
  (by rintro _ ⟨δ, a, _, ⟨z, b, rfl⟩, rfl⟩; exact ⟨δ * γ, mul_mem a g, z, b, (PrimeFiltrationFamily.arithmeticAction_mul_apply _ _ _).symm⟩)
  (by rintro _ ⟨δ, a, z, b, rfl⟩; exact ⟨δ * γ⁻¹, mul_mem a (inv_mem g), _, ⟨z, b, rfl⟩, by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right]⟩)
theorem arith_action_mem_orbit {Γ : Subgroup (IntGL D.n)} {γ} (g : γ ∈ Γ) {S : Set (Vec2 D.n ℝ)} (h : x ∈ orbitSet Γ S) : act2 γ x ∈ orbitSet Γ S :=
  let ⟨δ, a, z, b, e⟩ := h; ⟨γ * δ, mul_mem g a, z, b, by rw [PrimeFiltrationFamily.arithmeticAction_mul_apply, e]⟩
theorem exists_torsion_compatible_of_mem_orbit (lv : F.CanonicalHeights2) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (h : D.TorsionMatrixCompatibility U y) (a : x ∈ orbitSet (D.level2 3) (D.subspaceSlice U y)) : ∃ V, D.TorsionMatrixCompatibility V x ∧
    orbitSet (D.level2 3) (D.subspaceSlice V x) = orbitSet (D.level2 3) (D.subspaceSlice U y) ∧ (D.IsMinimalLie U y → D.IsMinimalLie V x) ∧ ∀ N, D.PrimePowerOrbitLocalSpec U N → D.PrimePowerOrbitLocalSpec V N := by
  obtain ⟨γ, g, z, b, rfl⟩ := a
  have hGammaCondition := (((lv D 3).1 γ).1 g).1
  obtain ⟨c1, c2, -⟩ := PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 hGammaCondition (compatible_of_mem_slice h b)
  refine ⟨_, c1, by rw [← c2, orbit_image_eq g, PrimeFiltrationFamily.lie_domain_eq_of_admissible b.2], fun t => ?_, fun N => PrimeFiltrationFamily.projection_level_map_aut hGammaCondition⟩
  have := (map_arithmeticAction2 D D _ U z ((lv D 3).2 γ hGammaCondition) (compatible_of_mem_slice h b)).2.2.2.2 (((minLie D U y).2 t).1 z b)
  rwa [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at this
theorem special_of_frame_inclusion {t} (h : D.TorsionMatrixCompatibility U y) (a : D.IsAdmissibleExtension V y) (l : U ≤ V) (m : D.hFinMod V y ≤ D.hFinMod U y) (p : RationalSlTwoFrame D U t y) : D.IsSpecialPoint y := by
  refine (isSpecialPoint_iff_partner_inf_bot h.1).2 (eq_bot_iff.2 fun w b => neg_eq_zero.1 ?_)
  have c := (CoordinateAgreement.mem_partner_subalgebra_iff h.1).2 (p.2 _ p.1 (ad_mulVec_self _))
  have : ad D.L ℝ y *ᵥ w = 0 := ad_mulVec_mem_of_generators (W := ⊥) (U := U ⊓ D.partner y) (fun z e => p.2 z e.1 (mem_centralizer_iff2.1 c z e.2)) w
    (realSpan_inf.ge ⟨reduce_inf_le_of_dim_le (compatible_of_admissible a) h l m ⟨realSpan_le_realSpan_iff.2 (sInf_le a.2) b.1, b.2⟩, b.1⟩)
  rw [← ad_sq_on_pp_eq_neg h.1 b.2, this, mulVec_zero]

theorem exists_frame_point_bounded_degree (re : AdaptedPolynomialBasis) (hQuadProj : QuadraticProjectionBound) (m0 : FrobeniusNorm) (pt : DominatingRationalVectorExists) (t1 : HeightSizeComparisons) (t2 : hMulLe17) (hEstimate13 : hBetaLe5) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (C : D.ThetaFamilyData) (X : ℕ) :
    ∃ c : ℕ, ∀ y₀ k, C.Support2 k y₀ → ∃ γ ∈ D.level2 3, ∀ U, D.IsMinimalLie U (act2 γ y₀) → D.PrimePowerOrbitLocalSpec U X → ∃ y₁ ∈ D.subspaceSlice U (act2 γ y₀), ∃ t k₁,
      RationalSlTwoFrame D U t y₁ ∧ C.Support2 k₁ y₁ ∧ finrank ℚ k₁ ≤ finrank ℚ k * c := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose A hQuadProj using fun P => hQuadProj D P c c0
  choose κ hEstimate13 using fun P P' => hEstimate13 D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := CoordinateAgreement.exists_quadratic_killing_bound D t
  refine ⟨PP.sup fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P', fun y₀ k hk => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk.1
  replace hk := (zilber_pink_of_orthogonal_to_both D _ k y₀ hk).1 γ hγ
  refine ⟨γ, hγ, fun U hFlatY de => ?_⟩
  generalize act2 γ y₀ = y at *
  obtain ⟨v, hVSpec, hVRelation⟩ := hQuadProj P U y X hr hFlatY.1 de
  obtain ⟨y₁, w, hwSpec⟩ := t1 D t U y X v pt hFlatY.1 ⟨de.1, hVRelation⟩
  choose Q countable4 hQ using fun P' => hEstimate13 P P' y U X (B * ⌈A P * X ^ 2⌉₊ ^ 2) hr hFlatY de
  have tr := hB v ⌈A P * X ^ 2⌉₊ fun p q => by exact_mod_cast (hVSpec p q).trans (Nat.le_ceil _)
  obtain ⟨k₁, i₁, d₁⟩ := (zilber_pink_of_orthogonal_to_both D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (zilber_pink_of_orthogonal_to_both D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, hMulLeftLe⟩ := t2 D _ σ y u U _ y₁ mk hFlatY w hwSpec
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (hMulLeftLe ▸ tr) r'⟩, _,
      ((m0 D (correspondenceOfDatum C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  exact ⟨y₁, w, _, k₁, hwSpec, i₁, d₁.trans (Nat.mul_le_mul_left _ ((Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun P' _ => countable4 P')).trans (Finset.le_sup
      (f := fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P') hP)))⟩
theorem pow_add_le_mul_pow {a b d e : ℕ} (d0 : 0 < d) (c : ℕ) : (a * d ^ e + b) ^ c ≤ (a + b) ^ c * d ^ (e * c) := by
  rw [pow_mul, ← mul_pow, add_mul]
  exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos d0 e)) _) c

def FiniteSpecialSubvarieties (S : Scheme2) (D : Datum2) : Prop := ∀ V, Siegel2.F.Subvariety2 D.X (coordForm ((S.C D).θ 3)) V → {Q | MaximalSpecial D.SpecialSet2 V Q}.Finite
theorem finite_of_level_bound (n1 : Siegel2.F.hNPos4) (tensor2 : Siegel2.F.ModelDimensionFormula) (p2 : Siegel2.F.BinaryPolynomial2) (hStep16 : Siegel2.F.hErrorNonneg2) (a0 : maximalSpecialFinitenessCriterion) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties)
    (minLie : F.MinimalLieDomainProperties) (hBlock5 : F.BlockLieProducts) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (hSpecialDensity2 : F.SpecialPointCountabilityAndDensity) (hRegular36 : F.LocalFinitenessAndTranslateLifting) (t0 : F.LevelThreeSpecialSetDescription) (re : AdaptedPolynomialBasis) (hQuadProj : QuadraticProjectionBound) (al : ThetaAlgebraicityFromTorsion)
    (hAdaptedVal : AdaptedValuationEstimates) (sc : LevelThreeSpecialSetSpec) (w0 : G.SpecialClosureCountableCover) (ge : G.FinitenessStatement2) (m0 : FrobeniusNorm) (pt : DominatingRationalVectorExists) (t1 : HeightSizeComparisons) (t2 : hMulLe17) (hEstimate13 : hBetaLe5) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (all_statements_of_orthogonal_to_both : StepDescentProperty)
    (both_finiteness_of_orthogonality : relationAxioms) (S : Scheme2) (hcLe2 : SpecialPointLevelBound S D) : FiniteSpecialSubvarieties S D := fun V v => by
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨s1, s2⟩ := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  replace al := al D 3 _ _ _ three_pos dvd_rfl B
  obtain ⟨𝒰, f, ge⟩ := ge D 3 _ _ _ three_pos dvd_rfl B V v
  have f' := f.biUnion (t := fun U => {W | ∃ y, D.TorsionMatrixCompatibility U y ∧ W ≤ U ∧ D.IsMinimalLie W y ∧ D.hFinMod U y ≤ D.hFinMod W y}) fun U _ =>
    Set.Subsingleton.finite fun W ⟨x, a1, a2, a3, hMulLeftLe⟩ W' ⟨y, b1, b2, first_index_card_le_two_pow_T, hWPrimeSpec⟩ =>
      (hTLe6 overflow_le_bucket_capacity b1 first_index_card_le_two_pow_T b2 hWPrimeSpec a1 a3 a2).antisymm (hTLe6 overflow_le_bucket_capacity a1 a3 a2 hMulLeftLe b1 first_index_card_le_two_pow_T b2)
  choose! X hX using fun (W : RationalSubspace D.n) (h : ∃ y, D.TorsionMatrixCompatibility W y) => (overflow_le_bucket_capacity D W _ h.choose_spec).1
  choose c pd using exists_frame_point_bounded_degree re hQuadProj m0 pt t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both (S.C D)
  obtain ⟨M, hM⟩ := (f'.image fun W => X W + c (X W)).bddAbove
  obtain ⟨e, fl⟩ := CoordinateAgreement.kerFixedField (κ := Fin ((S.C D).r 3)) hζ
  obtain ⟨c₁, hcLe2⟩ := hcLe2
  obtain ⟨c₂, both_finiteness_of_orthogonality⟩ := both_finiteness_of_orthogonality D
  refine a0 _ _ _ _ _ _ _ _ _ B.model (sc S D) (hAdaptedVal D _ _ _ B) V v.1
    ⟨((e * M + 2) ^ c₁ + (M + 2)) ^ c₂, 1 * c₁ * c₂, fun Q q d x hx g => ?_⟩
  obtain ⟨U₂, y₂, hCoordData, e₂⟩ := (s1 Q).1 q.1.1
  have ws : G.uniformAuxiliaryCoordinateData D 3 Q := ⟨U₂, y₂, compatible_of_admissible hCoordData, e₂⟩
  obtain ⟨U, u, y, n, i⟩ := ge Q (optimal_of_maximal_special n1 (tensor2 _ _ _ _ _ B.model).1 (w0 D 3 _ _ _ three_pos dvd_rfl B).1 ⟨⟨ws, q.1.2⟩, by
    rintro _ ⟨⟨U, y, n, rfl⟩, t⟩ l
    obtain ⟨z, hZMem, hZCondition⟩ := closure_nonempty_iff.1 ⟨_, (hSpecialDensity2 D).2.2 U₂ y₂ hCoordData⟩
    obtain ⟨W, n', e', -⟩ := exists_torsion_compatible_of_mem_orbit lv minLie map_arithmeticAction2 n (l (e₂.ge (PrimeFiltrationFamily.subset_arithmetic_saturation _ _ hZMem)))
    obtain ⟨k1_2, k2⟩ := (hBlock5 D W z).2 n'
    rw [((hSpecialDensity2 D).2.1 z hZMem.1).1 hZCondition] at k2
    exact q.2 ⟨(s1 _).2 ⟨_, z, k1_2, by rw [← e', ((energyBounds D W z n').2.1 _ (compatible_of_admissible k1_2) fun w a =>
      ⟨a.1, realSpan_le_realSpan_iff.2 le_sup_left a.2⟩).2   (by omega)]⟩, t⟩ l⟩)
  obtain ⟨W, hWCondition, hWProperty, hWEq⟩ := (minLie D U y).1 n
  have hQEq : Q = orbitSet (D.level2 3) (D.subspaceSlice W y) := hWEq ▸ i.1.2.antisymm (i.2 ⟨ws, subset_rfl⟩)
  have hm : X W + c (X W) ≤ M := hM ⟨W, mem_biUnion u ⟨y, n, hWCondition, hWProperty, ((energyBounds D U y n).2.1 W hWProperty.1 hWEq.ge).1⟩, rfl⟩
  obtain ⟨d0, k, k1_2, k2, hKCondition, hKSpec⟩ := fl d _ g
  obtain ⟨γ, hγ, pd⟩ := pd (X W) x k ⟨(Siegel4.FiniteIndexZilberPink.closed_iff2.1 v.1).1 (q.1.2 hx), k1_2, k2, hKCondition⟩
  obtain ⟨W', n', e', hFlatY, de⟩ := exists_torsion_compatible_of_mem_orbit lv minLie map_arithmeticAction2 hWProperty.1 (arith_action_mem_orbit hγ (hQEq.le hx))
  replace hFlatY := hFlatY hWProperty
  replace de := de _ (hX W ⟨y, hWProperty.1⟩)
  obtain ⟨y₁, a1, t, k₁, a2, a3, hMulLeftLe⟩ := pd W' hFlatY de
  generalize act2 γ x = x' at *
  rw [← hQEq] at e'
  obtain ⟨δ, hδ, hDeltaSpec⟩ := (hRegular36 D U₂ y₂ (compatible_of_admissible hCoordData)).2 3 W' x' n' ((PrimeFiltrationFamily.subset_arithmetic_saturation _ _).trans (e'.trans e₂).le)
  obtain ⟨b1, b2, first_index_card_le_two_pow_T⟩ := PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 (((lv D 3).1 δ).1 hδ).1 (compatible_of_admissible hCoordData)
  rw [b2] at hDeltaSpec
  have le := ((minLie D W' x').2 hFlatY).2.2 _ _ b1 hDeltaSpec
  have hMatrixFamily := fun z (a : z ∈ D.subspaceSlice W' x') => ((hBlock5 D _ _).1 ⟨b1.1, b1.2.1, PrimeFiltrationFamily.arithmetic_action_mem_mapped_span hCoordData.2.2⟩).1 z (hDeltaSpec a)
  have m₃ := fun z (a : z ∈ D.subspaceSlice W' x') => (((energyBounds D _ _ b1).1 z (hDeltaSpec a)).2.trans first_index_card_le_two_pow_T).trans (al _ _ (compatible_of_admissible hCoordData)).2.symm
  rw [← e₂] at m₃
  obtain ⟨N₁, c1, c2⟩ := hcLe2 y₁ k₁ a3 (special_of_frame_inclusion (compatible_of_mem_slice n' a1) (hMatrixFamily _ a1) le (by
    rw [m₃ _ a1, ((energyBounds D _ _ n').1 _ a1).2, ← (al _ _ n').2, e']) a2)
  obtain ⟨p, p1, -, p2⟩ := gen p2 hStep16 B.model (sc S D) countable_and_isAlgClosed q.1.1
  obtain ⟨β, hβ, p₀, hStep16, rfl⟩ := e'.ge p1
  have e₀ : D.pointSpecialClosure p₀ = Q := ((s2 p₀ hStep16.1).1.2 ⟨q.1.1, e'.le (PrimeFiltrationFamily.subset_arithmetic_saturation _ _ hStep16)⟩).antisymm (p2.ge.trans
    ((s2 _ ((Siegel4.FiniteIndexZilberPink.closed_iff2.1 v.1).1 (q.1.2 p1))).1.2 ⟨(s2 p₀ hStep16.1).1.1.1, arith_action_mem_orbit hβ (s2 p₀ hStep16.1).1.1.2⟩))
  obtain ⟨N, hNCondition, hNSpec⟩ := both_finiteness_of_orthogonality W' p₀ y₁ _ N₁ (compatible_of_mem_slice n' hStep16) ((((minLie D W' x').2 hFlatY).1 p₀ hStep16).2 _ (admissible_minimal_subspace hStep16.1).2.1
    ((inf_le_inf_right _ (realSpan_le_realSpan_iff.2 le)).trans (reduce_inf_le_of_dim_le (compatible_of_admissible (hMatrixFamily _ hStep16)) (compatible_of_admissible (admissible_minimal_subspace hStep16.1)) (sInf_le (hMatrixFamily _ hStep16).2)
      (by rw [m₃ _ hStep16, ← e₀]; exact (s2 p₀ hStep16.1).2.1.le)))) ((PrimeFiltrationFamily.lie_domain_eq_of_admissible hStep16.2).ge a1) de c1
  refine ⟨N, hNSpec.trans (le_trans (Nat.pow_le_pow_left ?_ _) (pow_add_le_mul_pow d0 c₂)),
    e₀ ▸ ((s2 p₀ hStep16.1).2.2 N).2 (((all_statements_of_orthogonal_to_both D).2 p₀ hStep16.1).2 N hNCondition).2⟩
  have : N₁ ≤ (e * M + 2) ^ c₁ * d ^ (1 * c₁) := c2.trans (le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (hMulLeftLe.trans
    ((Nat.mul_le_mul hKSpec (show _ ≤ M by omega)).trans_eq (by ring))) 2) _) (pow_add_le_mul_pow d0 c₁))
  omega

open HasLocalProductExpansion in
theorem level2 (n1 : Siegel2.F.hNPos4) (hBoundInput6 : Siegel2.F.QuotientByGroupTransfer) (tensor2 : Siegel2.F.ModelDimensionFormula) (p2 : Siegel2.F.BinaryPolynomial2) (lv : F.CanonicalHeights2) (algRoot : CharacterizationStatement) (finiteIndex : ComponentBoundsTransfer) (ho : HolomorphicFunctionAxioms) (hOrderAux : AutomorphicClosedSetCriterion)
    (fr : HasLocalProductExpansion.AnalyticFrameCoordinates) (sp : HasLocalProductExpansion.HomogeneousHeightComparison) (hEquivLift : HoldsForArithmeticSubgroups) (S : Scheme2) (h : ∀ D, FiniteSpecialSubvarieties S D) : maximalAtypicalFinite := by
  suffices k : ∀ (D : Datum2) Γ, IsArithmeticSubgroup D.L D.y₀ Γ → ∀ V, Subvariety2 D.L D.y₀ Γ V → {Q | MaximalSpecial (IsSpecialSet D.L D.y₀ Γ) V Q}.Finite ∧
      ∀ T, IsSpecialSet D.L D.y₀ Γ T → T ⊆ V → ∃ Q, MaximalSpecial (IsSpecialSet D.L D.y₀ Γ) V Q ∧ T ⊆ Q from
    fun n L J Γ m ar => ⟨hEquivLift n L J Γ m ar, k ⟨n, L, J, m⟩ Γ ar⟩
  intro D Γ ar V v
  obtain ⟨Λ, g1, hLambdaCondition, le, hLambdaBound, nm, c, c', n0, n', -, sp, e⟩ := exists_auxiliaryLevel (D := D) n1 tensor2 p2 lv algRoot finiteIndex ho hOrderAux fr sp
    ((S.C D).base 3 three_pos dvd_rfl).1 ar
  have s : ∀ Q, IsSpecialSet D.L D.y₀ Λ Q → Siegel2.F.Subvariety2 D.X (adjugateTracePairing D Λ) Q := by
    rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
    obtain ⟨k1_2, k2⟩ := admissible_compatible_and_domain_eq (D := D) ⟨b.1, a, b.2⟩
    exact (congrArg (fun W => Siegel2.F.Subvariety2 D.X (adjugateTracePairing D Λ) (orbitSet Λ W)) k2).mpr (sp U x k1_2)
  have s2 : ∀ Q, IsSpecialSet D.L D.y₀ Γ Q ↔ ∃ T, IsSpecialSet D.L D.y₀ Λ T ∧ Q = Siegel2.F.hom_isSaturated (fun γ : Γ => act2 γ.1) ⊤ T := fun Q => by
    simpa only [saturation_eq_orbitSet (D := D)] using special_iff_saturation_of_subgroup (D := D) le Q
  have hActionResult := (hBoundInput6 _ _ (fun γ : Γ => act2 γ.1) ⊤ D.X (adjugateTracePairing D Λ) (adjugateTracePairing D Γ) _ (fun Q => ∃ T, _ ∧ Q = _) n' c'.act c'.finite_top c'.cl
    (fun T t γ g => Siegel4.FiniteIndexZilberPink.subvariety_image c'.act c'.finite_top g t) (fun _ => Iff.rfl)
    ⟨fun _ t => t, fun W w => ⟨W, ⟨w, subset_rfl⟩, fun _ t => t.2⟩⟩).1
  refine ⟨maximal_finite_of_coarser_family n1 n' c' s s2 (maximal_finite_of_image_transfer n1 n' c s
    (fun Q => by simpa only [saturation_eq_orbitSet (D := D)] using special_iff_saturation_of_subgroup (D := D) hLambdaBound Q) n0 ?_ (h D)) (e ▸ v.1), fun T => exists_maximal_special n1 hActionResult fun Q q => ?_⟩
  · rintro _ ⟨U, a, b, rfl⟩ γ
    obtain ⟨U', a', e⟩ := exists_sub_image_domain (D := D) lv (hLambdaCondition γ.2) a
    exact ⟨U', a', e ▸ b.image _, (action_image_saturation_of_normal nm (hLambdaCondition γ.2) _).trans (congrArg _ e)⟩
  · obtain ⟨T, t, rfl⟩ := (s2 Q).1 q
    exact c'.sub2 (s T t)
end PureShimura2.ZilberPinkStatement2
