/- Reading edition
Shows that the exponential of a −i eigenvector gives an invertible automorphism. Cayley
translates respect invariant subalgebras, which combines into a bijective convex bounded
parametrization of the domain.
-/

import P.PureShimura.C.ComplexStructureEigenspaces

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : Datum2} {y b : Vec2 D.n ℝ} {w : Vec2 D.n ℂ}

theorem e2_isAut_and_inverse (h : y ∈ periodPoints2 D.L) (e : D.complexAdjoint y *ᵥ w = -I • w) : harm D.L (D.e2 w) ∧ D.e2 w * quadraticExp (-ad D.L ℂ w) = 1 := by
  have k := ad_iad_mulVec_commutator (L := D.L) (permutationTags y) w
  rw [show iSmulAd D.L (permutationTags y) *ᵥ w = w by rw [iSmulAd, smul_mulVec, show ad D.L ℂ (permutationTags y) *ᵥ w = _ from e, smul_smul]; simp] at k
  have c := tripotent_of_mem_period h
  unfold IsNilpotentCube at c
  have := (weight_relations (H := -iSmulAd D.L (permutationTags y)) (W := ad D.L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  exact ⟨isAut_exp_of_ad_cube_zero this, truncExp_mul_truncExp_neg this⟩
theorem cayley_sub_mem_iff (h : y ∈ periodPoints2 D.L) (m : b ∈ shiftedVertexProduct D.L y) {U : Submodule ℝ (Vec2 D.n ℝ)} (s : Lie.Sub D.L U)
    (t : ∀ x ∈ U, ad D.L ℝ y *ᵥ x ∈ U) : twistedBlock D.L y b - y ∈ U ↔ b ∈ U := by
  refine ⟨fun d => ?_, fun d => ?_⟩
  · let V := Submodule.span ℂ (permutationTags '' (U : Set (Vec2 D.n ℝ)))
    have k : ∀ z, (∀ x ∈ U, ad D.L ℝ z *ᵥ x ∈ U) → ∀ v ∈ V, D.pm z *ᵥ v ∈ V := fun z a v q => by
      have : ∀ v ∈ V, D.complexAdjoint z *ᵥ v ∈ V := (Submodule.span_le (p := V.comap (D.complexAdjoint z).mulVecLin)).2
        (Set.image_subset_iff.2 fun x c => Submodule.subset_span ⟨_, a x c, (complexAdjoint_complexify z x).symm⟩)
      rw [Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact V.smul_mem _ (sub_mem (V.smul_mem _ (this v q)) (this _ (this v q)))
    have hKAtY := k y t
    have hKBlock := k (twistedBlock D.L y b) fun x c => by
      rw [← sub_add_cancel (twistedBlock D.L y b) y, ad_add, add_mulVec]; exact add_mem (s _ d x c) (t x c)
    have u := (projector_mix_det_ne_zero h m).isUnit
    obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (D.pm (twistedBlock D.L y b) * D.pm y +
      (1 - D.pm (twistedBlock D.L y b)) * (1 - D.pm y)).mulVecLin.restrict (p := V) (q := V) fun v q => by
        rw [mulVecLin_apply, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
        exact add_mem (hKBlock _ (hKAtY v q)) (sub_mem (sub_mem q (hKAtY v q)) (hKBlock _ (sub_mem q (hKAtY v q)))))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (congrArg Subtype.val e)))
      ⟨_, hKBlock _ (Submodule.subset_span ⟨_, neg_mem d, rfl⟩)⟩
    replace q : _ *ᵥ v.1 = D.pm (twistedBlock D.L y b) *ᵥ permutationTags (-(twistedBlock D.L y b - y)) := congrArg Subtype.val q
    rw [neg_sub, complexify_eq_linear, map_sub, mulVec_sub, ← complexify_eq_linear, ← complexify_eq_linear, (projectors_on_eigenvector (D := D) (y := twistedBlock D.L y b)
      ((ad_mulVec_self _).trans (zero_smul ℂ _).symm)).1, mul_zero, mul_zero, sub_zero, mul_zero, zero_smul, sub_zero] at q
    rw [← residue_re_eq y b, ← coord_cayley_eq_residue h m, Datum2.co, ← q, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec]
    refine Submodule.span_induction (p := fun v _ => ∀ c : ℂ, (fun i => ((c • v) i).re) ∈ U) ?_ (fun c => ?_) (fun v v' _ _ a a' c => ?_)
      (fun c' v _ a c => ?_) v.2 I
    · rintro _ ⟨x, a, rfl⟩ c
      exact Set.mem_of_eq_of_mem (funext fun i => by simp [permutationTags]) (U.smul_mem c.re a)
    · exact Set.mem_of_eq_of_mem (funext fun i => by simp) U.zero_mem
    · rw [smul_add]; exact add_mem (a c) (a' c)
    · rw [smul_smul]; exact a _
  · obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (1 - ad D.L ℝ b).mulVecLin.restrict (p := U) (q := U) fun v q => by
        rw [mulVecLin_apply, sub_mulVec, one_mulVec]; exact sub_mem q (s b d v q))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_one_sub_ad m)) (congrArg Subtype.val e)))
      ⟨_, U.smul_mem (-2) (t b d)⟩
    replace q : (1 - ad D.L ℝ b) *ᵥ v.1 = (-2 : ℝ) • ad D.L ℝ y *ᵥ b := congrArg Subtype.val q
    rw [← (cayley_eq_iff (y' := v.1 + y) m).2 (by rw [mulVec_add, q, sub_mulVec, add_mulVec, ad_mul_vec_antisymm b]; module), add_sub_cancel_right]
    exact v.2

theorem cayley_param_bijection : Lie.Comparison2 := fun n L J h => by
  let D : Datum2 := ⟨n, L, J, h⟩
  have x : J ∈ D.X := mem_connectedComponentIn h
  rw [lie_ball_eq_shifted (D := D) h]
  refine ⟨⟨fun b m => (hermitianDomain_complexModel_eq_image h).1.ge ⟨b, m, rfl⟩, fun b m b' m' e => ?_, (hermitianDomain_complexModel_eq_image h).1.le⟩, convex_cayleyDomain,
    (isCompact_closedCayleyDomain h).isBounded.subset fun b m => ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, (hermitianDomain_complexModel_eq_image h).2, ?_, fun y m => ?_,
    fun b m => ?_⟩
  · rw [← residue_re_eq (D := D) J b, ← coord_cayley_eq_residue h m, show twistedBlock D.L J b = twistedBlock D.L J b' from e, coord_cayley_eq_residue h m', residue_re_eq]
  · have := finrank_inf_pp_eq_two_mul (D := D) (U := ⊤) ⟨x, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
    rw [Datum2.hFinMod, show project2 ⊤ = ⊤ from eq_top_iff.2 fun _ _ => mem_realSpan_top, top_inf_eq] at this
    exact (lie_domain_chart_structure D J x).2.1 ▸ this
  · obtain ⟨b, q, rfl⟩ := (hermitianDomain_complexModel_eq_image h).1.le m
    obtain ⟨Y, p, e, -⟩ := cayley_eq_exp_ad h q
    exact ⟨Y, (mem_lie_pp_iff (D := D)).2 p, ⟨IsUnit.of_mul_eq_one _ (exp_mul_exp_neg2 _), exp_ad_intertwines_ad Y⟩, e⟩
  obtain ⟨a, i⟩ := e2_isAut_and_inverse (D := D) h (residue_eigen_negI m.1)
  obtain ⟨t1, t2⟩ := cayley_coordinate_relation x m
  refine ⟨⟨IsUnit.of_mul_eq_one _ i, a⟩, fun B f => ⟨t1, ?_, (rank_mul_eq_right_of_isUnit_det _ (of B)
    (isUnit_det_of_right_inverse i)).trans f.2.2⟩, fun U => cayley_sub_mem_iff (D := D) h m⟩
  ext k j
  have u : Upper L (permutationTags J) fun k => B k j := (upperProj_eq D J ▸ (upperProj_fixed_iff_eigen_I (D := D) h).2 (funext fun k => by
    rw [Datum2.complexAdjoint, ad_complexify]; exact congrFun₂ f.2.1 k j) :)
  have := (upperProj_fixed_iff_eigen_I (mem_periods_of_mem_domain t1)).1 ((congrArg (· *ᵥ _) (upperProj_eq D _)).trans
    ((Upper.target_matches (tripotent_of_mem_period (mem_periods_of_mem_domain t1)) (a.finalCost i (tripotent_of_mem_period h)) (upperProj_eq D _ ▸ t2 :) _).2 (a.up i u)))
  rw [Datum2.complexAdjoint, ad_complexify] at this
  exact congrFun this k


end PureShimura2.L
