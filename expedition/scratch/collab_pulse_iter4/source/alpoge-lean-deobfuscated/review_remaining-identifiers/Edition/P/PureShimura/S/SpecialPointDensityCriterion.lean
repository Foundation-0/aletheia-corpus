/- Reading edition
Characterizes special domain points by a trivial intersection condition with centralizer
data and uses exponential flows plus a strict derivative computation to show special
points are countable and dense.
-/

import P.PureShimura.S.SliceDimensionAndCompatibilityBounds
import P.PureShimura.E.ExponentialAdjointAutomorphisms

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.L
open Matrix Module
open Filter Topology
open NormedSpace (exp)
variable {D : Datum2} {U : RationalSubspace D.n} {x y : Vec2 D.n ℝ}

theorem compatible_lieCenter (h : D.TorsionMatrixCompatibility U y) : D.TorsionMatrixCompatibility (D.lieCenter U) y :=
  ⟨h.1, fun z a w b => mem_centralizer_iff2.2 fun x c => by rw [base_scale_input, mem_centralizer_iff2.1 a x c, mem_centralizer_iff2.1 b x c, ad_zero, zero_mulVec,
    mulVec_zero, add_zero], fun z a => mem_realSpan_centralizer_iff.2 fun x c => by
      rw [base_scale_input, mem_realSpan_centralizer_iff.1 (cast_mem_realSpan a) x c, mulVec_zero, add_zero, ad_mul_vec_antisymm x, ad_neg, neg_mulVec,
        mem_realSpan_centralizer_iff.1 (cast_mem_realSpan a) _ (ad_mulVec_mem_of_generators h.2.2 x c), neg_zero]⟩
theorem ad_eq_zero_of_shift_bot (h : D.shiftDerivation U = ⊥) : ∀ x ∈ project2 U, ∀ z ∈ project2 U, ad D.L ℝ x *ᵥ z = 0 :=
  fun x a z b => mem_realSpan_centralizer_iff.1 (realSpan_le_realSpan_iff.2 (fun w c => mem_centralizer_iff2.2 fun v e =>
    h.le (Submodule.subset_span ⟨v, e, w, c, rfl⟩)) b) x a
theorem isSpecialPoint_iff_partner_inf_bot (h : y ∈ D.X) : D.IsSpecialPoint y ↔ project2 (D.partner y) ⊓ D.pp y = ⊥ := by
  have M := admissible_minimal_subspace h
  refine ⟨fun c => eq_bot_iff.2 fun w a => neg_eq_zero.1 (by
    rw [← ad_sq_on_pp_eq_neg h a.2, ad_eq_zero_of_shift_bot c.2 y M.2.2 w a.1, mulVec_zero]), fun c => ⟨h, Submodule.span_eq_bot.2 ?_⟩⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  refine mem_centralizer_iff2.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ project2 U}) ⟨(compatible_lieCenter (compatible_of_admissible M)).2.1, mem_realSpan_centralizer_iff.2 fun w e => ?_⟩ b) x a
  rw [ad_mul_vec_antisymm, neg_eq_zero]
  exact c.le ⟨ad_mulVec_mem_of_generators (compatible_of_admissible M).2.2 w e, w, rfl⟩

section
open scoped Matrix.Norms.Operator
theorem exp_mulVec_mem_of_invariant {n : ℕ} {V : Submodule ℝ (Vec2 n ℝ)} {A : SquareMatrix n ℝ} (h : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, exp A *ᵥ v ∈ V := by
  let S : Subalgebra ℝ (SquareMatrix n ℝ) := ⟨⟨⟨⟨{A | ∀ v ∈ V, A *ᵥ v ∈ V}, fun a b v c => by
    rw [← mulVec_mulVec]; exact a _ (b v c)⟩, fun v c => (one_mulVec v).symm ▸ c⟩, fun a b v c =>
    (add_mulVec _ _ v).symm ▸ add_mem (a v c) (b v c), fun v _ => (zero_mulVec v).symm ▸ zero_mem V⟩, fun r v c => by
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r c⟩
  exact NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional h
theorem hasStrictFDerivAt_exp_action {n : ℕ} (a : Vec2 n ℝ →ₗ[ℝ] SquareMatrix n ℝ) (P : SquareMatrix n ℝ) (y : Vec2 n ℝ) : ∃ f : Vec2 n ℝ →L[ℝ] Vec2 n ℝ,
    (∀ v, f v = P *ᵥ v + a v *ᵥ y) ∧ HasStrictFDerivAt (fun v => exp (a v) *ᵥ (y + P *ᵥ v)) f 0 := by
  let B : SquareMatrix n ℝ →L[ℝ] Vec2 n ℝ →L[ℝ] Vec2 n ℝ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt exp (1 : SquareMatrix n ℝ →L[ℝ] SquareMatrix n ℝ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  exact ⟨_, fun v => by simp [B, add_comm]; rfl, ((B.hasStrictFDerivAt.comp 0 (h1.comp 0
    a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply ((B P).hasStrictFDerivAt.const_add y) :)⟩
end

theorem eventually_exists_annihilated_point {V : Submodule ℝ (Vec2 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) {O} (o : O ∈ 𝓝 y) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ x ∈ O, x ∈ D.X ∧ x ∈ V ∧ ad D.L ℝ t *ᵥ x = 0 := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := hasStrictFDerivAt_exp_action (adLinear D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  obtain ⟨g, -, g2⟩ := hasStrictFDerivAt_exp_action (adLinear D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) 0 y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← ad_eq_ad_linear, zero_mulVec, add_zero, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, ad_mul_vec_antisymm (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2 g2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  have e0 : exp (ad D.L ℝ (ad D.L ℝ y *ᵥ 0)) = 1 := by rw [mulVec_zero, ad_zero, NormedSpace.exp_zero]
  simp only [map_zero, e0, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, ad_zero,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine ((ContinuousAt.comp (f := V.subtypeL) (x := 0) g2.continuousAt V.subtypeL.continuous.continuousAt).eventually_mem
    (by simpa [ad_zero] using o)).mono fun v a => ?_
  have k := exp_mulVec_mem_of_invariant (s _ (s y m v v.2))
  refine ⟨_, a, exp_ad_mem_hermitianDomain _ h, k y m, ?_⟩
  rw [hπ _ (by exact k _ (add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))))]
  refine ((exp_ad_intertwines_ad _).monoElt _ _).symm.trans ?_
  rw [ad_mul_vec_antisymm (_ + _), mulVec_add, mulVec_add, ad_mulVec_self, ad_sq_on_pp_eq_neg (x := ad D.L ℝ y *ᵥ _) h ⟨_, rfl⟩]
  simp

theorem special_points_countable_dense (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) : F.SpecialPointCountabilityAndDensity := by
  refine fun D => ⟨?_, fun y h => (isSpecialPoint_iff_partner_inf_bot h).trans (by
    rw [← Submodule.finrank_eq_zero, finrank_inf_pp_eq_two_mul (compatible_of_admissible (admissible_minimal_subspace h)), Datum2.sd]; omega), fun U y h =>
      mem_closure_iff_nhds.2 fun O o => ?_⟩
  · have : Countable (RationalSubspace D.n) := Function.Surjective.countable
      (f := fun s : Finset (Vec2 D.n ℚ) => Submodule.span ℚ (s : Set (Vec2 D.n ℚ))) fun U => IsNoetherian.noetherian U
    refine Set.MapsTo.countable_of_injOn (Set.mapsTo_univ D.partner _) (fun x a y b e => ?_) Set.countable_univ
    obtain ⟨c, c1, c2⟩ := exists_rep_mem_iff_invariant hc co b.1 a.1
    have M := admissible_minimal_subspace b.1
    exact sub_eq_zero.1 ((c2 ⊥ (fun _ _ z k => (congrArg _ k).trans (mulVec_zero _)) fun z k =>
      (congrArg _ k).trans (mulVec_zero _)).2 (((isSpecialPoint_iff_partner_inf_bot b.1).1 b).le ⟨(c2 _ (realSpan_isSub M.2.1) (realSpan_isSub M.2.1 y M.2.2)).1
        (sub_mem (e ▸ (admissible_minimal_subspace a.1).2.2) M.2.2), c1⟩))
  have c : Continuous (ad D.L ℝ) := (adLinear D.L ℝ).continuous_of_finiteDimensional
  obtain ⟨p, p1, q, hqEv, hProd⟩ := eventually_prod_iff.1 (nhds_prod_eq.ge ((((c.comp continuous_fst).add (continuous_const.add
    ((c.comp continuous_snd).pow 2))).matrix_det.continuousAt (x := (y, y))).eventually_ne (det_ne_zero_of_right_inverse
      (A := ad D.L ℝ y + (1 + ad D.L ℝ y ^ 2)) (B := 1 + ad D.L ℝ y ^ 2 - ad D.L ℝ y) (by
        linear_combination (norm := noncomm_ring) ad D.L ℝ y * (connectedComponentIn_subset _ _ h.1).1))))
  have d : y ∈ closure (countable_algebraicClosure_rat '' (U : Set (Vec2 D.n ℚ))) := by
    refine Submodule.span_induction (fun _ a => subset_closure a) (subset_closure ⟨0, U.zero_mem,
      funext fun _ => Rat.cast_zero⟩) (fun _ _ _ _ a b => map_mem_closure₂ continuous_add a b ?_)
      (fun t _ _ a => map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_) h.2.2
    · rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, add_mem a b, ratCast_add u v⟩
    · rintro _ ⟨t, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, U.smul_mem t b, funext fun _ => Rat.cast_mul _ _⟩
  have f := eventually_exists_annihilated_point h.1 (realSpan_isSub h.2.1) h.2.2 (inter_mem o hqEv)
  rw [nhds_subtype_eq_comap, eventually_comap] at f
  obtain ⟨_, ⟨t1, t2⟩, t, hTMem, rfl⟩ := mem_closure_iff_nhds.1 d _ (p1.and f)
  obtain ⟨x, ⟨x0, x1⟩, hxSpec, hxEqn, hxBound⟩ := t2 ⟨_, cast_mem_realSpan hTMem⟩ rfl
  refine ⟨x, x0, ⟨hxSpec, sub_mem hxEqn h.2.2⟩, (isSpecialPoint_iff_partner_inf_bot hxSpec).2 (eq_bot_iff.2 fun w a => eq_zero_of_mulVec_eq_zero (hProd t1 x1) ?_)⟩
  have z : ∀ w, w ∈ project2 (Submodule.comap (ad D.L ℚ t).mulVecLin ⊥) ↔ ad D.L ℝ (countable_algebraicClosure_rat t) *ᵥ w = 0 := fun w => by
    rw [mem_realSpan_comap_iff, ad_rat_cast_real, eq_bot_iff.2 (realSpan_le_iff.2 fun v (e : v = 0) => e ▸ funext fun _ => Rat.cast_zero),
      Submodule.mem_bot]
  show (ad D.L ℝ (countable_algebraicClosure_rat t) + (1 + ad D.L ℝ x ^ 2)) *ᵥ w = 0
  rw [add_mulVec, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, ad_sq_on_pp_eq_neg hxSpec a.2, add_neg_cancel, add_zero]
  refine (z w).1 (realSpan_le_realSpan_iff.2 (sInf_le (s := {U | D.Sub U ∧ x ∈ project2 U}) ⟨fun u b v e => ?_, (z x).2 hxBound⟩) a.1)
  replace b : ad D.L ℚ t *ᵥ u = 0 := b
  replace e : ad D.L ℚ t *ᵥ v = 0 := e
  show ad D.L ℚ t *ᵥ ad D.L ℚ u *ᵥ v = 0
  rw [base_scale_input, b, e, ad_zero, zero_mulVec, mulVec_zero, add_zero]

end PureShimura2.L
