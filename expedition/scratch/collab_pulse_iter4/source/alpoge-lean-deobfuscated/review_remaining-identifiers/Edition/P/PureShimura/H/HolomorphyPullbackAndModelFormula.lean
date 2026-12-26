/- Reading edition
Shows intertwining maps preserve the identity component and pull back holomorphic
functions in both directions, then combines these with transitivity to establish the model
formula and paired flag transfer.
-/

import P.PureShimura.L.LieIntertwinerTransport

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.A
open Matrix Complex PureShimura2.L
open W (isLieEmbeddingWithBasepoint FrameworkConditions)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram tensor2 ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (base_point_mem_domain channelSide rebased_domain_eq)
open Z.Lattice5 (map_ofReal_mul8 exists_inverse_pair_moving_base)

section
variable {n : ℕ} {L L' : LieLattice2 n} {g g' h : SquareMatrix n ℝ} {a a' : Vec2 n ℝ} {m : a ∈ periodPoints2 L} {m' : a' ∈ periodPoints2 L'} (i : Is L L' g g')
  (b : g *ᵥ a ∈ PureShimura2.hermitianDomain2 L' a')
include i b
lemma Is.hZero5 (r : hasFamilySizeWithAdvice ⟨n, L, a, m⟩ h) : hasFamilySizeWithAdvice ⟨n, L', a', m'⟩ (g * (h * g')) :=
  have j := (i.symm.mul (isIntertwiner_of_aut r)).mul i
  ⟨⟨isUnit_det_of_right_inverse j.e, j.h⟩, fun y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact i.hermitianDomain2 b m (r.2 _ (i.symm.hermitianDomain2 (i.eq_of_comp_equiv_symm_eq b m m') m' hy))⟩
lemma Is.fourPermutations (r : h ∈ FrameworkConditions ⟨n, L, a, m⟩) : g * (h * g') ∈ FrameworkConditions ⟨n, L', a', m'⟩ :=
  (isPreconnected_connectedComponentIn.image (fun h => g * (h * g')) (continuous_const.matrix_mul
    (continuous_id.matrix_mul continuous_const)).continuousOn).subset_connectedComponentIn
    ⟨1, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨h, r⟩), (congrArg _ (one_mul _)).trans i.e⟩
    (by rintro _ ⟨_, c, rfl⟩; exact i.hZero5 b (connectedComponentIn_subset {g | hasFamilySizeWithAdvice ⟨n, L, a, m⟩ g} 1 c)) ⟨h, r, rfl⟩
lemma Is.exists_iterated_contraction : ∃ h₀ G G', hasFamilySizeWithAdvice ⟨n, L', a', m'⟩ h₀ ∧ Is L L' G G' ∧ a' = G *ᵥ a ∧ g = h₀ * G := by
  obtain ⟨h₀, k, r, r', e, z⟩ := exists_inverse_pair_moving_base (D := ⟨n, L', a', m'⟩) b
  have j : Is L' L' h₀ k := ⟨e, r.1.2⟩
  exact ⟨h₀, _, _, r, i.mul j.symm, by rw [← mulVec_mulVec, ← show h₀ *ᵥ a' = _ from z, j.mulVec_mulVec_cancel2], by rw [← mul_assoc, e, one_mul]⟩
lemma Is.compVec (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) {f : Vec2 n ℝ → ℂ} (k : Datum2.IsHolomorphicAtIdentity ⟨n, L', a', m'⟩ f) : Datum2.IsHolomorphicAtIdentity ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  obtain ⟨h₀, G, G', r, j, e, rfl⟩ := i.exists_iterated_contraction (m' := m') b
  simpa only [mulVec_mulVec] using j.holomorphic (m := m) e (holomorphic_comp_aut height_bound_of_offdiag r k)
lemma Is.holomorphic_iff_chart (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (f : Vec2 n ℝ → ℂ) : Datum2.IsHolomorphicAtIdentity ⟨n, L', a', m'⟩ f ↔ Datum2.IsHolomorphicAtIdentity ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) :=
  ⟨i.compVec b height_bound_of_offdiag, fun k => by simpa only [i.symm.mulVec_mulVec_cancel2] using i.symm.compVec (m := m') (i.eq_of_comp_equiv_symm_eq b m m') height_bound_of_offdiag k⟩
end

theorem translateWitt (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : HasPairedFlagTransfer := by
  rintro ⟨n, L, a, m⟩ ⟨n', L', a', m'⟩ g ⟨h1, rfl : n = n', h2, b⟩
  have i : Is L L' g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_fin_fun ℝ).symm))))), h2⟩
  have b' := i.eq_of_comp_equiv_symm_eq b m m'
  refine ⟨Set.InvOn.bijOn (f' := (g⁻¹ *ᵥ ·)) ⟨fun x _ => i.mulVec_mulVec_cancel2 x, fun x _ => i.symm.mulVec_mulVec_cancel2 x⟩ (fun x => i.hermitianDomain2 b m) fun x => i.symm.hermitianDomain2 b' m',
    i.hPolar, i.co, i.holomorphic_iff_chart b height_bound_of_offdiag, ?_⟩
  obtain ⟨h₀, G, G', r, j, e, eg⟩ := i.exists_iterated_contraction (m' := m') b
  have mG : ∀ x ∈ hermitianDomain2 L a, G *ᵥ x ∈ hermitianDomain2 L' a' := fun x => j.hermitianDomain2 (by rw [← e]; exact mem_connectedComponentIn m') m
  have hMulVecEq : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  have hPeriodTransform : ∀ h x, realScaledPeriod ⟨n, L', a', m'⟩ (G * h * G') (G *ᵥ x) = realScaledPeriod ⟨n, L, a, m⟩ h x := fun h x =>
    (congrArg (Datum2.idx5 _ · _) (j.map_conj_eq h)).trans (j.idx5 e _ x)
  have hMatrixMapTransform : ∀ y x, Datum2.idx5 ⟨n, L', a', m'⟩ (tensor2 _ (G *ᵥ y)) (G *ᵥ x) = Datum2.idx5 ⟨n, L, a, m⟩ (tensor2 _ y) x := fun y x =>
    (congrArg (Datum2.idx5 _ · _) (j.tensor2 e y)).trans (j.idx5 e _ x)
  have hPeriodMem : (fun x => realScaledPeriod ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)) ∈ Datum2.polynomialGrowthFunctions ⟨n, L, a, m⟩ := by
    have := hPeriodTransform (G' * h₀ * G)
    simp only [← mul_assoc, j.e, one_mul] at this
    simp only [mul_assoc, j.e, mul_one] at this
    simp only [this]
    exact EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn _
  have hNormGramEq : ∀ x ∈ hermitianDomain2 L a, ‖realScaledPeriod ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖ ^ 2 * blockMinGram ⟨n, L', a', m'⟩ (g *ᵥ x) = blockMinGram ⟨n, L, a, m⟩ x :=
    fun x hx => by rw [hMulVecEq]; exact (norm_sq_scaledPeriod_mul_gram r (mG x hx)).trans (congrArg norm (hMatrixMapTransform x x))
  obtain ⟨C, c, s, -⟩ := (cn ⟨n, L, a, m⟩).2.2.2.2
  obtain ⟨_, _, s', -⟩ := (cn ⟨n, L', a', m'⟩).2.2.2.2
  have n0 : ∀ x ∈ hermitianDomain2 L a, realScaledPeriod ⟨n, L', a', m'⟩ h₀ (G *ᵥ x) ≠ 0 := fun x hx z => (s x hx).1.ne (by rw [← hNormGramEq x hx, z]; simp)
  refine ⟨_, hPeriodMem, ⟨?_, 1 + |C|, c, fun x hx => ?_⟩, fun x hx => ⟨hNormGramEq x hx, fun y hy => ?_⟩, fun h₁ h hRel => ⟨?_, ?_, fun hCond x hx => ?_⟩⟩
  · simpa only [pow_one, one_div] using EntrywiseAnalyticAt.P.holomorphic_div_pow (f := fun _ => 1) ⟨fun _ => 1, differentiableOn_const 1, fun _ _ => rfl⟩ hPeriodMem.1 n0 1
  · have p := norm_pos_iff.2 (n0 x hx)
    have q := (s x hx).2.2.2.1
    have o : 1 ≤ (1 + ‖x‖) ^ c := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
    replace q := q.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) ((hNormGramEq x hx).symm.trans_le
      (mul_le_of_le_one_right (sq_nonneg _) (s' _ (i.hermitianDomain2 b m hx)).2.1)) (s x hx).1.le (by positivity))
    rw [← div_le_iff₀ (pow_pos p 2), one_div, ← inv_pow] at q
    rw [norm_inv]
    nlinarith [sq_nonneg (‖realScaledPeriod ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖⁻¹ - 1), inv_pos.2 p]
  · rw [hMulVecEq, hMulVecEq]
    exact (point_map_tensor_equivariant r (mG x hx) (mG y hy)).trans (hMatrixMapTransform y x)
  all_goals
    have e1 : h = g * (h₁ * g⁻¹) := by rw [← mul_assoc, ← show h * g = g * h₁ from hRel, mul_assoc, i.e, mul_one]
    have e2 : h₁ = g⁻¹ * (h * g) := by rw [show h * g = g * h₁ from hRel, ← mul_assoc, i.e', one_mul]
  · exact ⟨fun k => e2 ▸ i.symm.hZero5 b' k, fun k => e1 ▸ i.hZero5 b k⟩
  · exact ⟨fun k => e2 ▸ i.symm.fourPermutations b' k, fun k => e1 ▸ i.fourPermutations b k⟩
  have r1 := j.hZero5 (m := m) (m' := m') (mG a (mem_connectedComponentIn m)) (e2 ▸ i.symm.hZero5 b' hCond)
  have t := point_map_mul_real r1 (mG x hx) (h₀.map ofReal)
  rw [← mulVec_mulVec, ← mulVec_mulVec, j.mulVec_mulVec_cancel2, ← map_ofReal_mul8, ← mul_assoc G, hPeriodTransform, ← mul_assoc, ← mul_assoc, ← eg,
    ← show h * g = g * h₁ from hRel, eg, mul_assoc, mul_assoc, j.e, mul_one, map_ofReal_mul8] at t
  rw [hMulVecEq]
  exact (point_map_mul_real r (mG x hx) _).symm.trans t

theorem model_dimension_formula (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : ModelDimensionFormula := fun D y hy => by
  obtain ⟨g, g', r, r', e, z⟩ := exists_inverse_pair_moving_base hy
  refine ⟨fun f => ?_, ?_, fun x hx => ⟨point_map_tensor_symm x y, fun c => ?_, ?_, fun g a => point_map_tensor_equivariant a hx hy⟩, fun θ x hx => ?_⟩
  · have := Is.holomorphic_iff_chart (g := 1) (g' := 1) (m := EntrywiseAnalyticAt.P.point2 hy) (m' := D.mem) ⟨one_mul 1, by simp⟩ (by rwa [one_mulVec]) height_bound_of_offdiag f
    simp only [one_mulVec] at this
    rw [isHolomorphicInChart, ← rebased_domain_eq hy]
    exact this
  · have k := point_map_tensor_equivariant r base_point_mem_domain base_point_mem_domain
    have k' := congrArg ofReal (norm_sq_scaledPeriod_mul_gram r base_point_mem_domain)
    rw [z, point_map_basepoint_one cn base_point_mem_domain, mul_assoc, star_def, mul_conj'] at k
    rw [z, show blockMinGram D D.y₀ = 1 from (congrArg norm (point_map_basepoint_one cn base_point_mem_domain)).trans norm_one, ofReal_mul, ofReal_pow, ofReal_one] at k'
    exact (eq_inv_of_mul_eq_one_left k).trans (eq_inv_of_mul_eq_one_right k').symm
  · have k := point_map_tensor_equivariant r (r'.2 x hx) base_point_mem_domain
    rw [z, mulVec_mulVec, e, one_mulVec, c, zero_mul, zero_mul, point_map_basepoint_one cn (r'.2 x hx)] at k
    exact zero_ne_one k
  · have k : ∀ x y, domainSeparation D y x = -((x - y) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ (x - y)) + 2 * ((ad D.L ℝ y *ᵥ x) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ ad D.L ℝ y *ᵥ x) :=
      fun x y => by
      rw [show ad D.L ℝ y *ᵥ x = ad D.L ℝ y *ᵥ (x - y) by rw [mulVec_sub, ad_mulVec_self, sub_zero], killing_ad_mulVec_left, domainSeparation, hPolar, Datum2.twistedKillingForm, neg_mulVec,
        ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_neg,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [k, k, ad_mul_vec_antisymm y x, ← neg_sub x y]
    simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have a : hasFamilySizeWithAdvice D (NormedSpace.exp (θ • ad D.L ℝ y)) := ad_smul θ y ▸ exp_ad_preserves_domain D _
  have c : (NormedSpace.exp (θ • ad D.L ℝ y)).map ofReal = NormedSpace.exp ((θ : ℂ) • D.complexAdjoint y) := by
    rw [N.LocalExponentialSurjectivity.map_ofReal_exp, Datum2.complexAdjoint, ad_complexify]
    exact congrArg _ (Matrix.ext fun _ _ => ofReal_mul _ _)
  have f : NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ y = y := funext fun j => ofReal_injective (congrFun (show permutationTags _ = permutationTags y by
    rw [complexify_mulVec2, c, exp_mulVec_of_eigenvector (a := 0) (by rw [smul_mulVec, Datum2.complexAdjoint, ad_mulVec_self, smul_zero, zero_smul]), exp_zero, one_smul]) j)
  have := (isIntertwiner_of_aut a).co (m := D.mem) (m' := D.mem) y x
  rw [f, c] at this
  refine this.trans (exp_mulVec_of_eigenvector ?_)
  rw [smul_mulVec, show D.complexAdjoint y *ᵥ D.co y x = _ from N.ComplexStructureProjections.mulVec_eq_neg_I_of_minusProj_fixed (N.ComplexStructureProjections.ResidueVector hy) (((bounded_frobenius_prime_holds D).1 y hy).2 x hx).1, smul_smul, mul_neg]

end PureShimura2.SubdataAndModularForms.A
