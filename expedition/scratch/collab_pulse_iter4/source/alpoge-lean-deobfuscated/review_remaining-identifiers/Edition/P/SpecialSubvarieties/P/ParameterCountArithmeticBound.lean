/- Reading edition
Proves a numerical inequality bounding products of factorial, power, and cover-count terms
by a single tower exponent. It feeds the special set counting into an explicit bound.
-/

import P.SpecialSubvarieties.S.SpecialSetCountingByParameters
import P.SpecialSubvarieties.S.SiegelSetReductionBounds
import P.SpecialSubvarieties.S.SizeMonotonicityAndRefinement
import P.SpecialSubvarieties.C.ConjugateCountAndSpanSizeBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.extendedDegree
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum
open GrowthBounds (E Le)
open ZilberPink3.S (ad segmentProfile pow_le_of_le_max scale2)
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree

theorem composed_coordinate_bound_le_ack {Q n n' n'' M i x r w e c K z N B : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 Q) (hn : n ≤ Q) (h1 : n' ≤ Q) (h2 : n'' ≤ Q) (hM : M ≤ Q) (hi : i ≤ Q)
    (hr : r ≤ Q) (hx : x ≤ r * r + 1) (he : e ≤ Q) (hc : c ≤ Q) (hK : K ≤ Q) (hz : z ≤ i.factorial * (4 * M) ^ (x * i) * (M ^ n') ^ n')
    (hw : w ≤ Q * Q) (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))) + (2 * c + 2) * (n'' * n''))) :
    z * B + 1 ≤ (N + 2) ^ E 1 Q ∧ (w + 1) * (K * (i ^ x * (z * B))) + 1 ≤ (N + 2) ^ E 1 Q := by
  have A : ∀ {a}, a ≤ Q → Le 0 Q a := .pairSub
  have n1 : Le 0 Q 1 := .discriminant_estimates_le_bound
  have hZeroLeTwo : Le 0 Q 2 := .discriminant_estimates_le_bound
  have hZeroLeFour : Le 0 Q 4 := .discriminant_estimates_le_bound
  have hTwoLeX : Le 2 Q x := (ad (segmentProfile (A hr) (A hr)) n1).of_le2 hx
  have cg : Le 9 Q z := ((segmentProfile (segmentProfile (A hi).factorial3 (pow_le_of_le_max (segmentProfile hZeroLeFour (A hM)) (segmentProfile hTwoLeX (A hi)))) (pow_le_of_le_max (pow_le_of_le_max (A hM) (A h1)) (A h1))).of_le2 hz).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 Q _ := (ad (segmentProfile (ad hZeroLeTwo (A he)) (segmentProfile (segmentProfile c2 c2) (segmentProfile c2 c2))) (segmentProfile (ad (segmentProfile hZeroLeTwo (A hc)) hZeroLeTwo) (segmentProfile (A h2) (A h2)))).mono (by norm_num)
  have fin : ∀ a, Le 98 Q a → a * B + 1 ≤ (N + 2) ^ E 1 Q := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((scale2 _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (GrowthBounds.le_E_one_of_Le hR (h.add ce))))
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_ (fin _ ((segmentProfile (ad ((segmentProfile (A le_rfl) (A le_rfl)).of_le2 hw) n1)
    (segmentProfile (A hK) (segmentProfile (pow_le_of_le_max (A hi) hTwoLeX) cg))).mono (by norm_num)))⟩
  ring

theorem commutator_eq_two_mul (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (fx : GrowthBounds.IsTrivialOn) (prod_pow_bounds : Siegel2.N.SiegelReductionBound2) (hgZero2 : ZilberPink3.UniformThetaBoundsAndRelations) (ms : MixedShimura2.BoundedLieEquationsStatement)
    (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) : secondaryBranchAssembly := by
  intro F S hGrowth cn g M lv ⟨r, 𝔲, D, B⟩ f R hDegree15
  have inducedMap := hGrowth.inducedMap.1
  have hLevelSix : ZilberPink3.logT 6 g M := lv.mono (by norm_num) le_rfl
  have lt := lt_growth_self inducedMap R
  have ft' := level_bound_mono hDegree15 lt.le
  replace cn : ArithmeticComputability (stateAt (MixedShimura2.co (r := r) M) ((S.C B.D).θ M)) (F R) (F (F R)) := cn g M hLevelSix _ f _ ft'
  obtain ⟨⟨hDegree15, f1, f2, -⟩, s1, -, hAuxCondition, -⟩ := hDegree15
  dsimp only at hDegree15 f1 f2 s1 hAuxCondition
  have hg := (hgZero2 g M hLevelSix).good
  obtain ⟨m1, hUpperBound⟩ := (hgZero2 g M hLevelSix).pure.1.1.le
  have hR : GrowthBounds.ScaleAtLeast65536 R := s1.1
  have hRLower : 65536 ≤ R := hR
  have g1 : g ≤ R := (Nat.le_add_right _ _).trans hDegree15.2
  have r1 : r ≤ R := (Nat.le_add_left _ _).trans hDegree15.2
  have h3 : 3 ∣ M := lv.dvd_of_le three_pos (GrowthBounds.le_E_of_le _ (by omega))
  have hb := ((S.C B.D).base M lv.1 h3).1
  obtain ⟨e, e1, ms⟩ := ZilberPink3.S.extension_degree_bound_of_hyp prod_pow_bounds ms g M hLevelSix r R hDegree15
  obtain ⟨G, g2, hG⟩ := exists_finite_coset_representatives5 (r := r) (B := B) a x₀ lv.1 (dvd_trans ⟨2, rfl⟩ hg.grading_rep.2.1)
  have red : ∀ z ∈ B.X r, ∃ γ, MixedShimura2.FixesLowVectors γ ∧ ∃ δ ∈ B.D.level2 3, IsAdmissiblePoint2 (F R) (modularAction γ δ z) := fun z m =>
    let ⟨γ, u, v⟩ := MixedShimura2.ParabolicLieAlgebraBounds.exists_low_fixing_reduction a.G.f.hLTwo a.l.hML2 a.l.hOptimalInput a.l.hSymmetricInput prod_pow_bounds m.1
    let ⟨δ, u', v'⟩ := (hGrowth.red _ R s1).1 _ m.2
    ⟨γ, u, δ, u', v, v'⟩
  have q0 : R ≤ F^[3] R := iterate_mono_count (m := 0) inducedMap (by norm_num) R
  have hFRLeIterThree : F R ≤ F^[3] R := iterate_mono_count (m := 1) inducedMap (by norm_num) R
  have hFFRLeIterThree : F (F R) ≤ F^[3] R := iterate_mono_count (m := 2) inducedMap (by norm_num) R
  have hFELeIterThree : F (E 9 (F R)) ≤ F^[3] R := apply_le_iterate_succ5 inducedMap (iterate_bound_step (m := 1) inducedMap (hR.mono lt.le) le_rfl)
  have hELeFR : ∀ k ≤ 999, E k R ≤ F R := fun k l => iterate_bound_step (m := 0) inducedMap hR le_rfl l
  have up : E 1 (F^[3] R) ≤ PureShimuraBounds2.hxPolar F R := (iterate_bound_step inducedMap (hR.mono q0) le_rfl).trans (iterate_mono_count (n := 99) inducedMap (by norm_num) R)
  have hRCondition := (hGrowth.nm.nm _ M R s1 ⟨lv.1, h3, m1.trans hDegree15.1⟩).r
  refine ⟨?_, fun N => ?_⟩
  · obtain ⟨𝔥, T, t1, t2, hTSpec⟩ := MixedShimura2.ParabolicLieAlgebraBounds.kernel_test_bounds_grid a.G a.l D hR g1 r1
    have c := ((hELeFR 9 (by norm_num)).trans hFRLeIterThree).trans ((GrowthBounds.le_E 1 _).trans up)
    have hyPos : B.D.y₀ ∈ B.D.X := N.HeightCounting.hyPos
    refine ⟨(𝔥, ⊤), (T, B.D.y₀), ⟨t1, MixedShimura3.L.paired_point_mem_domain ⟨t1.1, hyPos⟩, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩, ⟨MixedShimura2.budget_mono2 t2 c, 1,
      le_trans (by omega) ((GrowthBounds.le_E 9 R).trans c), one_pos, fun v => ⟨v, trivial, fun _ _ => by simp⟩⟩, Set.ext fun z => ⟨fun m => ?_, ?_⟩⟩
    · obtain ⟨γ, u, T', v, w⟩ := hTSpec.le m.1
      exact ⟨γ, u, 1, one_mem _, (T', z.2), ⟨v, MixedShimura3.L.paired_point_mem_domain ⟨v.1, m.2⟩, L.mem_realSpan_top⟩, Prod.ext w (arithmetic_action_one4 _).symm⟩
    · rintro ⟨γ, u, δ, v, y, w, rfl⟩
      exact ⟨MixedShimura2.arithmeticAction_mem_of_terms a.G a.l (MixedShimura2.fixes_low_of_mem_level_group a.l u) w.1.1, HasLocalProductExpansion.arithmeticAction_mem_of_terms x₀.lv v (MixedShimura3.L.mem_domain_of_paired_point w.1.1 w.2.1).2⟩
  obtain ⟨𝒩, n1, hNeighborhoodSpec⟩ := exists_finite_dimension_cover (b := F R) x₀ ms (fun y q => growth_property_of_reduction a prod_pow_bounds algebraic_height_properties g r B _ (g1.trans lt.le) ft'.2 y q.1 q.2)
    (hGrowth.red _ _ (isBoundedDatum_mono5 hAuxCondition (lt.le.trans (GrowthBounds.le_E 9 _)))).2.1 N
  have nu := fun w (hw : w ≤ F^[3] R * F^[3] R) => composed_coordinate_bound_le_ack (i := Fintype.card (Siegel2.LayeredIndex g M)) (x := Fintype.card (MixedShimura2.UpperIndex r)) (hR.mono q0)
    (hDegree15.2.trans q0) (s1.2.1.1.trans q0) (hAuxCondition.2.1.1.trans q0) ((m1.trans hDegree15.1).trans q0)
    (le_trans (by simpa [two_mul] using hUpperBound.trans hDegree15.1) q0) (r1.trans q0) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp)))
    ((e1.trans (hELeFR 29 (by norm_num))).trans hFRLeIterThree) hFELeIterThree hFFRLeIterThree (g2.trans_eq (by rw [Fintype.card_prod])) hw n1
  replace up := Nat.pow_le_pow_right (n := N + 2) (Nat.succ_pos _) up
  refine ⟨(card_special_sets_le a x₀ hg hb trace_mul_neg l1 red hG hNeighborhoodSpec).trans ((Nat.le_succ _).trans ((nu 0 (Nat.zero_le _)).1.trans up)), fun Z h1 h2 c => ?_⟩
  have hSubSpec := (f.spec.sub Z h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, hKSpec⟩, -⟩, hPSpec⟩ := ZilberPink3.S.exists_low_degree_vanishing_poly fx f.model f.spec (mem_algebraicClosure_iff.2 f.alg) h1 rfl
    (special_count_bound a x₀ hg hb trace_mul_neg l1 red hG hNeighborhoodSpec exists_singleton_norm_lower_bound cn D (fun i => (f2 i).trans_lt lt) (by omega) hSubSpec.1 h2) c
  rw [Fintype.card_fun (α := MixedShimura2.UpperIndex r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((GrowthBounds.negStep.ring_krull_dim_le_of_trdeg_le fx f.model hSubSpec).trans (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul (f1.trans q0) (hRCondition.trans hFRLeIterThree)))).2.trans up), hKSpec⟩, fun _ => trivial⟩, hPSpec⟩
end ShimuraComponentBounds.extendedDegree
