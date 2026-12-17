/- Reading edition
Combines factorization, counting, relation, level and descent tree inputs for a growth
function to prove the lifted finiteness count with a nested tower of wrapped growth
bounds.
-/

import P.SpecialSubvarieties.S.SizeMonotonicityAndRefinement

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds
open MixedShimura3 PureShimura2 MixedShimura3.MixedDatum
open PureShimuraBounds2 (ScaleAtLeast65536 MonotoneWithAckermannLowerBound hxPolar)
open GrowthBounds (E)
attribute [local irreducible] GrowthBounds.E

theorem parameter_bound_factorial_smul (h0 : MixedShimura2.Special2.GlobalSections2) (l1 : SpecialSubvarietyAxioms) (hFinite39 : BoundedComplexityFiniteness) (pt : MixedArithmeticStatement) (exists_galois_lift : FinitenessFromHeightBounds) (all : ZilberPink3.BoundedFormProperty) {Φ : ℕ → ℕ} {S : Scheme2} (inducedMap : MonotoneWithAckermannLowerBound Φ) (fac : embeddingFactorizationBound Φ S)
    (bounded_family_statement_holds : LiftedCountingEstimates Φ S) (deg : LiftedRelationBounds Φ S) (assemble_relation_input_bundle : torsionLevelFromDescentBounds Φ S) (descent_tree_of_inputs : LiftedDescentTree Φ S) : LiftedFinitenessCount (hxPolar (PureShimuraBounds2.integerLogHeight (hxPolar Φ))) S := by
  intro g M lv a _ R hR
  obtain ⟨f, cn⟩ := fac g M lv a
  have g1 := ground_iterate99 inducedMap
  have g2 := groundRelation_iterate g1
  have hGrowth := (ZilberPink3.P.level_bound_large lv hR.1.1).1
  have lF := fun x => (lt_growth_self inducedMap x).le
  obtain ⟨b, hb⟩ : ∃ b, b = Φ R := ⟨_, rfl⟩
  have hRLeB : R ≤ b := (lF R).trans hb.ge
  have hSpecialB : ScaleAtLeast65536 b := hGrowth.trans hRLeB
  have hELePhi : E 1 b ≤ Φ b := iterate_bound_step (m := 0) inducedMap hSpecialB le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = PureShimuraBounds2.integerLogHeight (hxPolar Φ) (Φ b) := ⟨_, rfl⟩
  have hPhiLeC : Φ b ≤ c := (lt_growth_self g2 _).le.trans hc.ge
  have cc := ((lF b).trans hPhiLeC).trans (lt_growth_self g1 c).le
  have fb := level_bound_mono hR hRLeB
  have pu : ∀ {μ κ : Type} {x y} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}, ZilberPink3.RankPresentation x 𝒢 → x ≤ y → ZilberPink3.RankPresentation y 𝒢 :=
    fun h l P u => ⟨ZilberPink3.P.expansion_mono_bound (h P u).1 l l, (h P u).2⟩
  have p := exists_galois_lift Φ f.toFamily2 _ c inducedMap (hSpecialB.trans (lF b)) hPhiLeC (cn b fb) (hc ▸ pt Φ f.toFamily2 _ inducedMap (hSpecialB.trans (lF b)) (cn b fb) (descent_tree_of_inputs g M lv a f b fb))
    (fun p m d t u => let ⟨N, n1, neg_one_zpow_mul_self3⟩ := assemble_relation_input_bundle g M (lv.mono (by norm_num) le_rfl) a f b fb p m d t u
      ⟨N, n1.trans (pow_le_pow_right₀ (by linarith [(ZilberPink3.P.degree_height_of_input h0 u).2.2, Nat.cast_nonneg (α := ℝ) d]) hPhiLeC), neg_one_zpow_mul_self3⟩)
    fun R' l => (bounded_family_statement_holds g M (lv.mono (by norm_num) le_rfl) a f R' (level_bound_mono fb ((lF b).trans l))).1
  have hMono : ∀ Z N N', N ≤ N' → f.toFamily2.KernelTestBounds Z N → f.toFamily2.KernelTestBounds Z N' := fun Z N N' l ⟨k, x, u, v, w⟩ =>
    ⟨k, x, u, ⟨MixedShimura2.budget_mono2 v.1 l, v.2.imp fun _ q => ⟨q.1.trans l, q.2⟩⟩, w⟩
  obtain ⟨d0, d1⟩ := deg g M (lv.mono (by norm_num) le_rfl) a f R hR
  rw [← hb] at d0 d1
  have h := all _ _ _ _ _ _ _ _ _ b _ f.model f.spec hSpecialB ((cn R hR).1.trans hb.ge) cc (hMono _ _ _ cc d0)
    (fun Z ⟨k, x, u, _, w⟩ => let ⟨N, v⟩ := (hFinite39 g a.r a.B).1 k x (((l1 g a.r a.B).2 k x).1 u).1; ⟨N, k, x, u, v, w⟩) hMono (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) cc
      refine ⟨(d1 N).1.trans u, fun Z x y i => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, hk1, hk2⟩, p2⟩, hP⟩ := (d1 N).2 Z x y i
      exact ⟨P, p1, ⟨⟨k, hk1.trans u, hk2⟩, p2⟩, hP⟩) fun μ m 𝒢 u => p μ (m.trans hELePhi) 𝒢 (pu u hELePhi)
  intro μ hμ 𝒢 h𝒢 x d H ha
  obtain ⟨ω, a1, a2⟩ := h μ (hμ.trans hRLeB) 𝒢 (pu h𝒢 hRLeB) x d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ (by linarith [(ZilberPink3.P.degree_height_of_input h0 ha).2.2, Nat.cast_nonneg (α := ℝ) d]) ?_), a2⟩
  have v1 : ∀ y, hxPolar Φ y ≤ PureShimuraBounds2.integerLogHeight (hxPolar Φ) y := fun y => iterate_le_tower_bound (m := 99) inducedMap (by omega)
  have v0 : ∀ y, Φ y ≤ PureShimuraBounds2.integerLogHeight (hxPolar Φ) y := fun y => iterate_le_tower_bound (m := 1) inducedMap (by omega)
  have w := iterate_bound_step (k := 3) g2 (hSpecialB.trans cc) ((v1 c).trans (apply_le_iterate_succ5 g2 (hc.le.trans (apply_le_iterate_succ5 g2 ((v0 b).trans (apply_le_iterate_succ5 (m := 1) (R := R) g2
    (hb.le.trans (v0 R))))))))
  exact w.trans (iterate_mono_count (n := 99) g2 (by norm_num) R)
end ShimuraComponentBounds
