/- Reading edition
Shows closed sets are finite zero loci, that saturations of invariant closed sets under
finite subsets remain closed for automorphic forms, and assembles a further finiteness
statement.
-/

import P.PureShimura.O.OptimalMaximalSubvarietyStatements
import P.PureShimura.F.FewOptimalPointsAndClosedPullbacks
import P.PureShimura.G.GaloisOrbitProjectiveEquivalence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords.Ingredients
open Matrix Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace
open Siegel4.FiniteIndexZilberPink (closed_iff2)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix)
open PureShimura2.L (hgZero2 cast_integral_matrix_one)

theorem closed_eq_finite_zero_locus {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (n : Siegel2.F.NoetherianClosedSystem X 𝓕) (h : Siegel2.F.Closed2 X 𝓕 W) :
    ∃ T ⊆ 𝓕, T.Finite ∧ W = {τ ∈ X | ∀ f ∈ T, f τ = 0} := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨_, ⟨T, t, f, rfl⟩, m⟩ := n.wf {Y | ∃ T ⊆ S, T.Finite ∧ Y = {τ ∈ X | ∀ f ∈ T, f τ = 0}} ⟨_, ∅, empty_subset _, finite_empty, rfl⟩
    fun _ ⟨T, t, _, e⟩ => ⟨T, t.trans s, e⟩
  exact ⟨T, t.trans s, f, Subset.antisymm (fun _ u => ⟨u.1, fun g a => u.2 g (t a)⟩) fun τ u => ⟨u.1, fun g a =>
    (m ⟨insert g T, insert_subset a t, f.insert g, rfl⟩ (fun _ w => ⟨w.1, fun g' a' => w.2 g' (mem_insert_of_mem _ a')⟩) u).2 g (mem_insert ..)⟩⟩
theorem closed_saturation_of_invariant (v : Environment) {E : Datum2} {Δ} (a : IsArithmeticSubgroup E.L E.y₀ Δ) {R} (c : Siegel2.F.Closed2 E.X E.polynomialGrowthFunctions R) (i : orbitSet (E.level2 3) R = R)
    {S : Set (IntGL E.n)} (s : S ⊆ Δ) : Siegel2.F.Closed2 E.X (adjugateTracePairing E Δ) (orbitSet Δ {z ∈ R | ∀ g ∈ S, act2 g z ∈ R}) := by
  obtain ⟨le, Λ, -, f1, hSpec, nm⟩ := (v.finiteIndex E).2 Δ a
  obtain ⟨T, t1, t2⟩ := exists_finite_coset_representatives2 (Λ := Λ) (H := Δ) ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) f1.2.1⟩
  obtain ⟨c1, c2⟩ := closed_iff2.1 c
  refine ((grading_rep v a).cl _).2 ⟨closed_iff2.2 ⟨fun _ ⟨g, u, z, w, e⟩ => e ▸ arithmeticAction_mem_of_terms v.lv (le u) (c1 w.1), fun τ u n => ?_⟩,
    orbit_eq_saturation.2 fun γ u _ ⟨g, u', z, w, e⟩ => ⟨_, mul_mem u u', z, w, by rw [e, HasLocalProductExpansion.arithmeticAction_mul_apply]⟩⟩
  choose! f g1 g2 hComp10 using fun t (w : t ∈ T) => show ∃ f ∈ hFinMod E, f (act2 t τ) ≠ 0 ∧ ∀ z ∈ R, (∀ g ∈ S, act2 g z ∈ R) → f z = 0 by
    have m := arithmeticAction_mem_of_terms v.lv (le (t1 t w)) u
    by_cases o : act2 t τ ∈ R
    · obtain ⟨g, p, q⟩ : ∃ g ∈ S, act2 g (act2 t τ) ∉ R := by_contra fun z => n ⟨_, inv_mem (t1 t w), _,
        ⟨o, fun g p => by_contra fun q => z ⟨g, p, q⟩⟩, (HasLocalProductExpansion.arithmetic_action_inv_apply2 t τ).symm⟩
      obtain ⟨f, b, b', d⟩ := c2 _ (arithmeticAction_mem_of_terms v.lv (le (s p)) m) q
      exact ⟨_, comp_aut_mem_holomorphic_growth v.ho (a.1 g (s p)) b, b', fun z _ k => d _ (k g p)⟩
    · exact (c2 _ m o).imp fun f b => ⟨b.1, b.2.1, fun z k _ => b.2.2 z k⟩
  refine ⟨fun z => ∏ t ∈ T, f t (act2 t z), prod_mem_subring (R := hFinMod E) fun t w => comp_aut_mem_holomorphic_growth v.ho (a.1 t (t1 t w)) (g1 t w), Finset.prod_ne_zero_iff.2 g2, ?_⟩
  rintro _ ⟨g, w, z, k, rfl⟩
  obtain ⟨t, p, l, q, e⟩ := t2 _ (inv_mem w)
  refine Finset.prod_eq_zero p ?_
  rw [← HasLocalProductExpansion.arithmeticAction_mul_apply, show t * g = l⁻¹ by rw [← inv_inv g, e, _root_.mul_inv_rev, mul_inv_cancel_left]]
  refine hComp10 t p _ (orbit_eq_saturation.1 i _ (hSpec.1 (inv_mem q)) z k.1) fun g' p' => ?_
  rw [← HasLocalProductExpansion.arithmeticAction_mul_apply, ← inv_mul_cancel_right (g' * l⁻¹) g', HasLocalProductExpansion.arithmeticAction_mul_apply]
  exact orbit_eq_saturation.1 i _ (hSpec.1 (nm _ (le (s p')) _ (inv_mem q))) _ (k.2 g' p')

theorem finiteness_of_closed_saturation : TranslateComplexityReduction := fun v hv D Γ κ _ θ 𝒯 ar B N ι _ γ s => by
  obtain ⟨μ, hu⟩ := hull2 (X := D.X) (θ := θ) N
  suffices ∀ r, ∃ C, ∀ y : Fin r → _, (∀ l, y l ∈ D.X) → ∀ Z, Z = {p ∈ D.X | DegreeDependent θ N (Fin.cons p y : Fin (r + 1) → _)} →
      DefinedByLowDegreeForms D.L D.y₀ Γ C (orbitSet Γ (Z ∩ ⋂ q ∈ s, act2 (γ q).1 '' Z)) by
    choose C c using this
    refine ⟨(Finset.range (μ + 1)).sup C, fun Z z => ?_⟩
    obtain ⟨r, l, y, a, b⟩ := hu Z z
    exact (c r y a Z b).imp fun T t => ⟨fun f u => (t.1 f u).imp fun k w =>
      ⟨w.1.trans (Finset.le_sup (f := C) (Finset.mem_range.2 (Nat.lt_succ_of_le l))), w.2⟩, t.2⟩
  intro r
  obtain ⟨P, π, p1, p2⟩ := scale2 v D r
  obtain ⟨E, e, h⟩ := posDef_succ_smul_sub_of_form_le P D
  have a3 := fun D => isArithmeticSubgroup_of_bounds v.lv ((v.finiteIndex D).1 3 three_pos)
  obtain ⟨Δ, g, a⟩ := exists_product_arithmetic_subgroup h v (a3 P) ar
  obtain ⟨R, c, i, m⟩ : ∃ R, Siegel2.F.Closed2 E.X E.polynomialGrowthFunctions R ∧ orbitSet (E.level2 3) R = R ∧ ∀ x ∈ P.X, ∀ p,
      hJT e x p ∈ R ↔ p ∈ D.X ∧ DegreeDependent θ N (Fin.cons p fun l => π l x : Fin (r + 1) → _) := by
    obtain ⟨c, i⟩ := ((grading_rep v (a3 E)).cl _).1 (closed_preimage_degenerate (δ := N) v B (grading_rep v (a3 E)) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
      (Fin.cases (projections_compatible v h).2 fun l => (p1 l).comp (projections_compatible v h).1))
    refine ⟨_, c, i, fun x w p => and_congr ((concat_mem_domain_iff h x p).trans (and_iff_right w)) (iff_of_eq (congrArg (DegreeDependent θ N) (funext fun l => ?_)))⟩
    cases l using Fin.cases
    exacts [concat_right_part (e := e) x p, congrArg (π _) (concat_left_part (e := e) x p)]
  obtain ⟨T, t1, t2, hTSpec⟩ := closed_eq_finite_zero_locus (grading_rep v a).n (closed_saturation_of_invariant v a c i (S := (fun q => pair2 e 1 (γ q).1⁻¹) '' s)
    (forall_mem_image.2 fun q _ => (g _).2 ⟨1, one_mem _, _, inv_mem (γ q).2, rfl⟩))
  choose! k k1_2 using fun f (u : f ∈ T) => t1 u
  obtain ⟨C, hC⟩ := (t2.image k).bddAbove
  refine ⟨C, fun y u Z z => ?_⟩
  obtain ⟨x, w, rfl⟩ := p2 y u
  obtain ⟨Φ, hPhiProp, hPhiSpec, hPhiCond⟩ := hv D
  have hValNeZero : EntrywiseAnalyticAt.blockMinGram P x ≠ 0 := fun o => by
    obtain ⟨_, _, q⟩ := (v.nu P).1
    exact (q x w).not_gt (by simp [o])
  have hAtOneEqOne : P.idx5 (hgZero2 ℂ 1) x = 1 := by
    have := (spliceComm v.fr (isAut_unipotent_real v.lv (one_mem (P.level2 1))) w).2 (EntrywiseAnalyticAt.tensor2 P x)
    rw [HasLocalProductExpansion.arithmeticAction_one_apply, show EntrywiseAnalyticAt.tensor2 P x * domainActionMatrix P 1 = _ from (congrArg _ cast_integral_matrix_one).trans (mul_one _)] at this
    exact (left_eq_mul₀ (norm_ne_zero_iff.1 hValNeZero)).1 this
  choose! F f1 f2 using fun f (u : f ∈ T) => (hPhiCond Γ (grading_rep v ar).g1 (k f)).2 (fun p => f (hJT e x p))
    (growth_restrict_right_slice h v.ch ((v.hOrderAux E Δ (grading_rep v a).g1).1 (t1 u)) w).1 (fun β m p q => by
      have := (k1_2 f u).2.1 _ ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) _ ((concat_mem_domain_iff h x p).2 ⟨w, q⟩)
      rwa [action_pair_concat, HasLocalProductExpansion.arithmeticAction_one_apply, domainActionMatrix, pair_map_intCast, point_map_block_diag_concat h v.ch w q, hAtOneEqOne, one_mul] at this) ((k1_2 f u).2.2.elim fun C o => ⟨C / EntrywiseAnalyticAt.blockMinGram P x ^ k f, fun p q => by
      have := o _ ((concat_mem_domain_iff h x p).2 ⟨w, q⟩)
      rw [EntrywiseAnalyticAt.blockMinGram, EntrywiseAnalyticAt.tensor2, co_base_concat h v.ch w q, show -star (hJT e _ _) = _ from map_concat_comp _ _ fun t : ℂ => -star t, e2_concat h, point_map_block_diag_concat h v.ch w q, norm_mul,
        mul_pow, mul_comm (_ ^ k f), ← mul_assoc] at this
      exact (le_div_iff₀ (pow_pos ((norm_nonneg _).lt_of_ne' hValNeZero) _)).2 this⟩)
  replace m : ∀ p, p ∈ Z ↔ hJT e x p ∈ R := fun p => by rw [z]; exact (m x w p).symm
  refine ⟨F '' T, forall_mem_image.2 fun f u => ⟨_, hC ⟨f, u, rfl⟩, f1 f u⟩, Set.ext fun p => Iff.trans ?_ ((Set.ext_iff.1 hTSpec (hJT e x p)).trans
    ((and_congr_left' ((concat_mem_domain_iff h x p).trans (and_iff_right w))).trans (and_congr_right fun q => ⟨fun o => forall_mem_image.2 fun f u G b => ?_,
      fun o f u => (f2 f u p q).symm.trans (o _ ⟨f, u, rfl⟩ _ (hPhiProp p q))⟩)))⟩
  · refine ⟨fun ⟨β, o, p', q, r⟩ => ⟨_, (g _).2 ⟨1, one_mem _, β, o, rfl⟩, hJT e x p', ⟨(m _).1 q.1, forall_mem_image.2 fun j l => ?_⟩, by
      rw [action_pair_concat, HasLocalProductExpansion.arithmeticAction_one_apply, r]⟩, fun ⟨δ, o, z', q, r⟩ => ?_⟩
    · obtain ⟨t, l', rfl⟩ := mem_iInter₂.1 q.2 j l
      rwa [action_pair_concat, HasLocalProductExpansion.arithmeticAction_one_apply, HasLocalProductExpansion.arithmetic_action_inv_apply2, ← m]
    obtain ⟨α, hAlpha, β, hBeta, rfl⟩ := (g δ).1 o
    obtain ⟨x', p', rfl⟩ := exists_concat_eq e z'
    rw [action_pair_concat, concat_inj_iff] at r
    have n : ∀ t, hJT e x' t ∈ R → t ∈ Z := fun t l => (m t).2 (by
      simpa only [action_pair_concat, HasLocalProductExpansion.arithmeticAction_one_apply, ← r.1] using orbit_eq_saturation.1 i _ ((level_three_isProduct h v _).2 ⟨α, hAlpha, 1, one_mem _, rfl⟩) _ l)
    exact ⟨β, hBeta, p', ⟨n _ q.1, mem_iInter₂.2 fun j l => ⟨_, n _ (by simpa only [action_pair_concat, HasLocalProductExpansion.arithmeticAction_one_apply] using q.2 _ ⟨j, l, rfl⟩),
      HasLocalProductExpansion.arithmetic_action_inv_apply2 (γ j).1⁻¹ p'⟩⟩, r.2⟩
  · obtain ⟨t, -, l⟩ := hPhiSpec p G b
    rw [l Γ _ _ (f1 f u), f2 f u p q, o f u, mul_zero]

end PureShimura2.FiniteCoords.Ingredients
