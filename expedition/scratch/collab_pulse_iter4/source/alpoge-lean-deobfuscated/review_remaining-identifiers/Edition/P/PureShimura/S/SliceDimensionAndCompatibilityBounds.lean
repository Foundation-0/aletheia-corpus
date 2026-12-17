/- Reading edition
Embeds real tangent vectors into complex coordinates, proves negativity of a twisted
Killing form, and combines dimension monotonicity with slice inclusions to establish the
energy valuation bounds.
-/

import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.P.PeriodDomainChartSpecifications

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.L
open Matrix Module
open Complex Filter Topology
variable {D : Datum2} {U : RationalSubspace D.n} {x y b : Vec2 D.n ℝ}

variable (D y) in
def realToComplexEmbedding : Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℂ where
  toFun := Lie.residue_partition_sum_mem D.L y
  map_add' a b := funext fun i => by simp [Lie.residue_partition_sum_mem, Lie.monoElt, permutationTags, mulVec_add]; ring
  map_smul' t a := funext fun i => by simp [Lie.residue_partition_sum_mem, Lie.monoElt, permutationTags, mulVec_smul]; ring
theorem embedding_re_eq (b : Vec2 D.n ℝ) (i) : (Lie.residue_partition_sum_mem D.L y b i).re = b i := by
  simp [Lie.residue_partition_sum_mem, permutationTags]
theorem embedding_injective2 : Function.Injective (Lie.residue_partition_sum_mem D.L y) :=
  fun a b e => funext fun i => by rw [← embedding_re_eq (y := y) a, e, embedding_re_eq]
theorem complexAdjoint_mulVec_re_im (u v : Vec2 D.n ℝ) : D.complexAdjoint y *ᵥ (permutationTags u + I • permutationTags v) = permutationTags (ad D.L ℝ y *ᵥ u) + I • permutationTags (ad D.L ℝ y *ᵥ v) := by
  rw [mulVec_add, mulVec_smul, Datum2.complexAdjoint, ad_complexify, ← complexify_mulVec2, ← complexify_mulVec2]
theorem pm_fixes_embedded_vector (h : y ∈ D.X) (a : b ∈ D.pp y) : D.pm y *ᵥ Lie.residue_partition_sum_mem D.L y b = Lie.residue_partition_sum_mem D.L y b := by
  rw [Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, Lie.residue_partition_sum_mem, Lie.monoElt, complexAdjoint_mulVec_re_im, complexAdjoint_mulVec_re_im, ad_sq_on_pp_eq_neg h a,
    mulVec_neg]
  exact funext fun i => Complex.ext (by simp [permutationTags]; ring) (by simp [permutationTags]; ring)
theorem exists_nearby_point_in_direction (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) (ch : N.BoundedFrobeniusPrime) (h : y ∈ D.X) {O} (hO : O ∈ 𝓝[D.X] y) (a : b ∈ D.pp y) :
    ∃ x ∈ O, x ∈ D.X ∧ ∀ W, Lie.Sub D.L W → (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨k1_2, -, -, -, -, -, k2⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  have e : D.co y y = (0 : ℝ) • realToComplexEmbedding D y b := by
    rw [Datum2.co, show D.pm y *ᵥ permutationTags y = 0 by rw [Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec,
      Datum2.complexAdjoint, ad_mulVec_self, mulVec_zero, smul_zero, sub_zero, smul_zero], mulVec_zero, smul_zero, zero_smul]
  have t : Tendsto (fun t : ℝ => t • realToComplexEmbedding D y b) (𝓝[≠] 0) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] D.co y y) :=
    tendsto_nhdsWithin_iff.2 ⟨e ▸ ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds,
      .of_forall fun t => map_smul (realToComplexEmbedding D y) t b ▸ pm_fixes_embedded_vector h ((D.pp y).smul_mem t a)⟩
  obtain ⟨t, ⟨x, ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux⟩, cubic_constant_bound_le_n⟩, t0⟩ := ((t.eventually_mem ((((ch D).1 y h).2 y h).2.2.2 _
    (inter_mem hO self_mem_nhdsWithin))).and self_mem_nhdsWithin).exists
  obtain ⟨c, c1, rfl⟩ := k1_2.surjOn ((co D y h).1.ge scaled_C_zero_add_beta_le_C_zero_aux)
  obtain rfl := embedding_injective2 ((((co D y h).2.2 c c1).1.symm.trans cubic_constant_bound_le_n).trans (map_smul (realToComplexEmbedding D y) t b).symm)
  exact ⟨_, x1, scaled_C_zero_add_beta_le_C_zero_aux, fun W w w' => ((k2 _ c1).2.2 W w w').trans (W.smul_mem_iff t0)⟩
theorem twisted_killing_form_neg (h : y ∈ D.X) {w : Vec2 D.n ℝ} (w0 : w ≠ 0) :
    w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ (w + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w) < 0 := by
  have := (connectedComponentIn_subset _ _ h).2.dotProduct_mulVec_pos w0
  rwa [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two,
    ← mulVec_mulVec] at this
theorem periodCoordinate_le_of_compatible (h : D.TorsionMatrixCompatibility U y) (a : x ∈ D.X) : D.hFinMod U x ≤ D.hFinMod U y := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ y).mulVecLin.restrict
    fun z c => ⟨ad_mulVec_mem_of_generators h.2.2 z c.1, z, rfl⟩) ((injective_iff_map_eq_zero _).2 fun z e => Subtype.ext
      (by_contra fun z0 => ?_)))
  have h1 := twisted_killing_form_neg h.1 z0
  have h2 := twisted_killing_form_neg a z0
  rw [show ad D.L ℝ y *ᵥ z.1 = 0 from congrArg Subtype.val e, mulVec_zero, smul_zero, add_zero] at h1
  rw [ad_sq_on_pp_eq_neg a z.2.2, two_smul, add_neg_cancel_left, mulVec_neg, dotProduct_neg] at h2
  linarith
theorem compatible_of_mem_slice (h : D.TorsionMatrixCompatibility U y) (a : x ∈ D.subspaceSlice U y) : D.TorsionMatrixCompatibility U x := ⟨a.1, h.2.1, fun z c => by
  rw [← sub_add_cancel x y, ad_add, add_mulVec]
  exact add_mem (realSpan_isSub h.2.1 _ a.2 _ (cast_mem_realSpan c)) (h.2.2 z c)⟩
theorem slice_subset_of_le (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) {V : RationalSubspace D.n} (h : D.TorsionMatrixCompatibility U y) (h' : D.TorsionMatrixCompatibility V y) (l : project2 U ⊓ D.pp y ≤ project2 V) :
    D.subspaceSlice U y ⊆ D.subspaceSlice V y := by
  intro x a
  obtain ⟨b, hBMem, hMemIff⟩ := exists_rep_mem_iff_invariant hc co h.1 a.1
  exact ⟨a.1, (hMemIff _ (realSpan_isSub h'.2.1) (ad_mulVec_mem_of_generators h'.2.2)).2 (l ⟨(hMemIff _ (realSpan_isSub h.2.1) (ad_mulVec_mem_of_generators h.2.2)).1 a.2, hBMem⟩)⟩

theorem energy_valuation_bounds_hold (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) (ch : N.BoundedFrobeniusPrime) : F.SubvarietyBasicProperties := by
  refine fun D U y h => ⟨fun x a => ⟨compatible_of_mem_slice h a, (periodCoordinate_le_of_compatible h a.1).antisymm (periodCoordinate_le_of_compatible (compatible_of_mem_slice h a) h.1)⟩, fun V h' s => ?_,
    fun O 𝒳 hOpen hFamily f k s => ?_⟩
  · have l : project2 U ⊓ D.pp y ≤ project2 V ⊓ D.pp y := fun b a => by
      obtain ⟨x, -, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := exists_nearby_point_in_direction hc co ch h.1 univ_mem a.2
      exact ⟨(scaled_C_zero_add_beta_le_C_zero_aux _ (realSpan_isSub h'.2.1) (ad_mulVec_mem_of_generators h'.2.2)).1 (s ⟨x1, (scaled_C_zero_add_beta_le_C_zero_aux _ (realSpan_isSub h.2.1) (ad_mulVec_mem_of_generators h.2.2)).2 a.1⟩).2, a.2⟩
    exact ⟨Nat.div_le_div_right (Submodule.finrank_mono l), fun c => s.antisymm (slice_subset_of_le hc co h' h
      ((Submodule.eq_of_le_of_finrank_le l (by rw [finrank_inf_pp_eq_two_mul h, finrank_inf_pp_eq_two_mul h']; omega)).ge.trans inf_le_left))⟩
  classical
  choose! V z k1_2 k2 using k
  have n : ∀ S ∈ 𝒳, y ∈ S → D.TorsionMatrixCompatibility (V S) y ∧ S = D.subspaceSlice (V S) y := fun S a c =>
    have m := (k2 S a).le c
    ⟨compatible_of_mem_slice (k1_2 S a) m, (k2 S a).trans (Set.ext fun x => and_congr_right' (by
      rw [← sub_add_sub_cancel x y, Submodule.add_mem_iff_left _ m.2]))⟩
  have e : ∀ᶠ x in 𝓝 y, ∀ S ∈ 𝒳, x ∈ S → y ∈ S := (eventually_all_finite f).2 fun S a => by
    by_cases c : y ∈ S
    · exact .of_forall fun _ _ => c
    · exact (((project2 (V S)).closed_of_finiteDimensional.preimage (continuous_sub_right (z S))).isOpen_compl.eventually_mem
        fun m => c ((k2 S a).ge ⟨h.1, m⟩)).mono fun x m m' => (m ((k2 S a).le m').2).elim
  obtain ⟨S, a, c⟩ := Finset.mem_image.1 (Subspace.top_mem_of_biUnion_eq_univ (s := (f.toFinset.filter (y ∈ ·)).image
    fun S => (project2 (V S)).comap (project2 U ⊓ D.pp y).subtype) (Set.eq_univ_of_forall fun b => by
      obtain ⟨x, ⟨x0, cubic_constant_bound_le_n⟩, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := exists_nearby_point_in_direction hc co ch h.1 (mem_nhdsWithin_of_mem_nhds (inter_mem (hOpen.mem_nhds hFamily) e)) b.2.2
      obtain ⟨S, a, c⟩ := s ⟨x0, x1, (scaled_C_zero_add_beta_le_C_zero_aux _ (realSpan_isSub h.2.1) (ad_mulVec_mem_of_generators h.2.2)).2 b.2.1⟩
      obtain ⟨n1, hCoverMem⟩ := n S a (cubic_constant_bound_le_n S a c)
      exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨f.mem_toFinset.2 a, cubic_constant_bound_le_n S a c⟩),
        (scaled_C_zero_add_beta_le_C_zero_aux _ (realSpan_isSub n1.2.1) (ad_mulVec_mem_of_generators n1.2.2)).1 (hCoverMem.le c).2⟩))
  rw [Finset.mem_filter, f.mem_toFinset] at a
  exact ⟨S, a.1, (slice_subset_of_le hc co h (n S a.1 a.2).1 (Submodule.comap_subtype_eq_top.1 c)).trans (n S a.1 a.2).2.ge⟩

end PureShimura2.L
