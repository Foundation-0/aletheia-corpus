/- Reading edition
Proves the root space decomposition for self-centralizing tori and bounds sums, products,
dot products, adjoint matrices and brackets along a scale chain to control weight vectors.
-/

import P.SpecialPoints.N.NumberFieldIntegralityStatements
import P.SpecialPoints.I.IteratedScalesAndCoordinateBounds
import P.PureShimura.T.TorusEigenbasesAndDiagonalTorsion

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.RootSpaces
open PureShimura2 Matrix AlgebraicHeight K K.P PureShimura2.L PureShimura2.LT PureShimura2.LT.A PureShimura2.Lattice3.TorusWeightDecomposition PureShimura2.normProduct.RealRootApproximation Submodule
open PureShimura2.Lie (RationalSlTwoFrame monoElt)
open PureShimura2.Top (TriBits)
variable {D : Datum2} {𝔱 : RationalSubspace D.n} {F G : Sc} {R n r j : ℕ} {L : LieLattice2 n} {E E₀ : TriBits}

theorem dist_sq_le_of_segment (c : D.lieCenter 𝔱 = 𝔱) (a) : a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 :=
  (SetLike.ext_iff.1 c a).symm.trans (L.mem_centralizer_iff2.trans (forall₂_congr fun b _ => by rw [ad_mul_vec_antisymm, neg_eq_zero]))
theorem root_space_decomposition : RootSpaceDecomposition := fun D 𝔱 y h c => by
  classical
  have a := dist_sq_le_of_segment c
  obtain ⟨I, _, β, χ, e, s⟩ := exists_simultaneous_eigenbasis h a
  refine ⟨fun x => ⟨fun k => mem_of_bilinear_eq_zero a fun t u => (k t u).trans (zero_smul _ _), fun k t u => (bilinear_eq_zero_of_mem a (cast_mem_complexSpan_iff.2 u) k).trans
    (zero_smul ℂ x).symm⟩, fun x _ => mem_of_basis_support_mem β fun j _ => subset_span ⟨fun t => if u : t ∈ 𝔱 then χ ⟨_, cast_mem_complexSpan_iff.2 u⟩ j else 0, fun t u => by
      simp only [dif_pos u]; exact e ⟨_, cast_mem_complexSpan_iff.2 u⟩ j⟩, fun l x w d => ⟨fun t u => (fiberPerm (t := countable_algebraicClosure_rat t) (connectedComponentIn_subset _ _ h.1)
    (ofReal_injective2 ((ofReal_ad_mulVec _ _).trans ((bilinear_eq_zero_of_mem a (ofReal_mem_rationalSpan_iff.2 h.2.2) (cast_mem_complexSpan_iff.2 u)).trans (funext fun _ => rfl))))).1 d (w t u), fun m x' w' => ?_⟩⟩
  obtain ⟨j, p, q⟩ : ∃ j, β.repr x j ≠ 0 ∧ β j ∉ degreeBlock 𝔱 := by
    by_contra! k
    exact m (mem_of_basis_support_mem β k)
  have k : ∀ z, (∀ t ∈ 𝔱, ad D.L ℂ (permutationTags (countable_algebraicClosure_rat t)) *ᵥ z = l t • z) → ∃ r : ℂ, r • β j = z := fun z b => mem_span_singleton.1
    (mem_of_basis_support_mem β fun i o => by_contra fun v => ((s j).resolve_left q i fun o => v (o ▸ mem_span_singleton_self _)).elim fun t g => g (by
      have f : ∀ (t : degreeBlock 𝔱) i, (β.coord i ∘ₗ (B D.L).flip (β i)) t = χ t i := fun t i => by simp [e]
      rw [← f, ← f]
      exact degreeBlock_le_iff2 (V := LinearMap.eqLocus _ _).2 (fun u d => (f ⟨_, cast_mem_complexSpan_iff.2 d⟩ j).trans (((eigenvalue_eq_of_repr_ne_zero β (e ⟨_, cast_mem_complexSpan_iff.2 d⟩) (w u d) p).trans
        (eigenvalue_eq_of_repr_ne_zero β (e ⟨_, cast_mem_complexSpan_iff.2 d⟩) (b u d) o).symm).trans (f ⟨_, cast_mem_complexSpan_iff.2 d⟩ i).symm)) t.2))
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (k x w) (k x' w')
  exact ⟨v / u, by rw [smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul d)]⟩

section
variable {s : K.Sc} {x y : ℂ} {v w : Vec2 n ℂ}
theorem up {i : ℕ} (h : flagWeightsSatisfy (s.affineLineGrading i) x) (l : i ≤ j := by omega) : flagWeightsSatisfy (s.affineLineGrading j) x := alg_bound_mono h (s.up l)
theorem segmentProfile (h : flagWeightsSatisfy (s.affineLineGrading j) x) (h' : flagWeightsSatisfy (s.affineLineGrading j) y) : flagWeightsSatisfy (s.affineLineGrading (j + 1)) (x * y) := alg_bound_mono (bounded_mul6 h h' (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods j))) (s.intStep j 4)
theorem bracket2 (h : flagWeightsSatisfy (s.affineLineGrading j) x) (h' : flagWeightsSatisfy (s.affineLineGrading j) y) : flagWeightsSatisfy (s.affineLineGrading (j + 1)) (x + y) := alg_bound_mono (bounded_add4 h h' (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods j))) (s.intStep j 4)
variable (c : Small2 L (s.affineLineGrading 0))
include c
theorem det_eq_sum_vandermonde_div (h : IsIrreducibleClosed (s.affineLineGrading j) v) (h' : IsIrreducibleClosed (s.affineLineGrading j) w) : flagWeightsSatisfy (s.affineLineGrading (j + 2)) (∑ k, v k * w k) :=
  alg_bound_mono (bounded_sum4 (((Finset.card_fin n).trans_le c.1).trans s.up) fun k _ => segmentProfile (h k) (h' k)) (s.intStep _ 4)
theorem ad_bounded_of_bounded (h : IsIrreducibleClosed (s.affineLineGrading j) v) : Condition (s.affineLineGrading (j + 2)) (ad L ℂ v) := fun p q => by
  rw [ad, Matrix.sum_apply]
  exact det_eq_sum_vandermonde_div c h fun k => up (of_int_cast_abs_le (c.2 k p q) (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods 0)))
theorem hBEstimate2 (h : IsIrreducibleClosed (s.affineLineGrading j) v) (h' : IsIrreducibleClosed (s.affineLineGrading j) w) : IsIrreducibleClosed (s.affineLineGrading (j + 4)) (B L v w) := fun p => det_eq_sum_vandermonde_div c (ad_bounded_of_bounded c h p) fun k => up (h' k)
end
theorem fin (h : DominatesIterates F G) (b : ScaleAtLeast65536 R) (j : ℕ) (l : j ≤ 99 := by omega) : (scaleOfGrowthBound h.1 b).affineLineGrading j ≤ G R := ((scaleOfGrowthBound h.1 b).up l).trans (h.2 R)

theorem weight_vector_bound_of_inputs (h : DominatesIterates F G) (lin : BoundedLinearSystemSolutions F) (jet_row_reconstruction_of_inputs : jetRowReconstruction F) : EigenvectorHeightBound G := fun D R 𝔱 y l x E ⟨b, c⟩ a z u m w => by
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  let s := scaleOfGrowthBound h.1 b
  have cd : ∀ j, Fintype.card (Fin D.n) ≤ s.affineLineGrading j := fun j => ((Fintype.card_fin _).trans_le c.1).trans (s.up j.zero_le)
  have q : ∀ t, IsIrreducibleClosed R t → Condition (s.affineLineGrading 2) (ad D.L ℂ (permutationTags (countable_algebraicClosure_rat t))) := fun t v => ad_bounded_of_bounded (s := s) (j := 0) c fun k => height_bound_map (Rat.castHom ℂ) (v k)
  have p : ∀ t ∈ 𝔱, IsIrreducibleClosed R t → flagWeightsSatisfy (s.affineLineGrading 3) (l t) := fun t o v => (s.succ_of_scale_by_q 2).symm ▸ (jet_row_reconstruction_of_inputs _ _ (s.exists_model_with_given_periods 2) (cd 2)).2 _ _ x (q t v) x0 (w t o).1
  refine ⟨fun t o v => alg_bound_mono (p t o v) (fin h b 3), ?_⟩
  let M : Matrix ({t // t ∈ 𝔱 ∧ IsIrreducibleClosed R t} × Fin D.n) (Fin D.n) ℂ := of fun i k => ad D.L ℂ (permutationTags (countable_algebraicClosure_rat i.1.1)) i.2 k +
    l i.1.1 * (if i.2 = k then -1 else 0 : ℤ)
  have e : ∀ v, M *ᵥ v = 0 ↔ ∀ t ∈ 𝔱, IsIrreducibleClosed R t → ad D.L ℂ (permutationTags (countable_algebraicClosure_rat t)) *ᵥ v = l t • v := fun v => by
    simp [M, funext_iff, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_neg_eq_zero]
  obtain ⟨v, ⟨v1, v2, v3⟩, v0⟩ : ∃ v ∈ {y | M *ᵥ y = 0 ∧ IsIrreducibleClosed (F (s.affineLineGrading 5)) y ∧ ∀ j, y j ∈ E}, v ≠ 0 := by
    by_contra! k
    exact x0 ((span_eq_bot.2 k).le (((lin _ _ _ M 0 E (s.exists_model_with_given_periods 5) (cd 5) (fun i k => bracket2 (up (q _ i.1.2.2 _ _)) (segmentProfile (p _ i.1.2.1 i.1.2.2)
      (of_int_cast_abs_le (by split_ifs <;> simp [eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods 3) (k := 1)]) (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods 3))))) fun _ => bounded_zero3 (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods 5))).1 fun i => ⟨zero_mem _,
      fun k => add_mem (ad_entry_mem_field (fun _ => SubfieldClass.ratCast_mem E _) _ _) (mul_mem (w _ i.1.2.1).2 (intCast_mem E _))⟩).1 x
      ((e x).2 fun t o _ => (w t o).1)))
  have k : ∀ t ∈ span ℚ {x ∈ 𝔱 | IsIrreducibleClosed R x}, ∃ c : ℂ, B D.L (hLowBound3 _ t) x = c • x ∧ B D.L (hLowBound3 _ t) v = c • v := fun t o => by
    induction o using span_induction with
    | mem t o => exact ⟨_, ratToComplex_eq_ofReal t ▸ (w t o.1).1, ratToComplex_eq_ofReal t ▸ (e v).1 v1 t o.1 o.2⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ f g =>
      obtain ⟨⟨c, f⟩, d, g⟩ := And.intro f g
      exact ⟨c + d, by simp [f, g, add_smul]⟩
    | smul d _ _ f =>
      obtain ⟨c, f⟩ := f
      exact ⟨d * c, by simp only [map_smul, ← Rat.cast_smul_eq_qsmul ℂ d (hLowBound3 _ _), LinearMap.smul_apply, f, smul_smul, and_self]⟩
  obtain ⟨d, rfl⟩ := ((root_space_decomposition D 𝔱 y a z).2.2 l x (fun t o => (w t o).1) x0).2 m v fun t o => by
    obtain ⟨c, f, g⟩ := k t (u o)
    rw [ratToComplex_eq_ofReal] at f g
    exact smul_left_injective ℂ x0 (f.symm.trans (w t o).1) ▸ g
  exact ⟨d, left_ne_zero_of_smul v0, fun i => alg_bound_mono (v2 i) ((s.succ_of_scale_by_q 5).ge.trans (fin h b 6)), v3⟩

theorem exists_rescaled_frame {J U} {A : IntSquareMatrix r} (P : RationalSlTwoFrame L J E A U) {s : Fin r → ℂ} (s0 : ∀ i, s i ≠ 0)
    (m : ∀ i k, (s i • P.e i) k ∈ E₀ ∧ ((s i)⁻¹ • P.f i) k ∈ E₀) :
    ∃ P' : RationalSlTwoFrame L J E₀ A U, P'.μ = P.μ ∧ ∀ i, P'.e i = s i • P.e i ∧ P'.f i = (s i)⁻¹ • P.f i := by
  have b : ∀ (c d : ℂ) x y, monoElt L ℂ (c • x) (d • y) = (c * d) • monoElt L ℂ x y := fun c d x y => by
    rw [monoElt, ad_smul, smul_mulVec, mulVec_smul, smul_smul, monoElt]
  have h : ∀ i, monoElt L ℂ (s i • P.e i) ((s i)⁻¹ • P.f i) = monoElt L ℂ (P.e i) (P.f i) := fun i => by
    rw [b, mul_inv_cancel₀ (s0 i), one_smul]
  refine ⟨⟨fun i => s i • P.e i, fun i => (s i)⁻¹ • P.f i, fun i => star (s i) * P.c i * s i, P.μ, P.isActiveSlot, fun i =>
    ⟨smul_ne_zero (s0 i) (P.mem i).1, m i, ?_⟩, fun i k => ⟨?_, fun d => ?_⟩, fun σ i => ?_, fun σ i k => ?_, ?_,
    fun W a u σ i k => ?_⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rw [star_smul, (P.mem i).2.2, mul_smul, smul_inv_smul₀ (s0 i), mul_smul]
  · rw [h, monoElt, mulVec_smul, smul_comm (A i k)]; exact congrArg _ (P.rel i k).1
  · rw [b, (P.rel i k).2 d, smul_zero]
  · rw [galois_smul, monoElt, mulVec_smul, smul_comm _ (σ _)]; exact congrArg _ (P.third_joint_of_generation_and_bounds σ i)
  · rw [h, h, P.tor]
  · simpa only [galois_smul, fun (W : Submodule ℂ (Vec2 n ℂ)) (σ : IsIntegralAutomorph) i => W.smul_mem_iff (x := σ ∘ P.e i) ((map_ne_zero σ).2 (s0 i))]
      using P.gen
  · rw [galois_smul, b]
    exact W.smul_mem _ (P.defectIdeal W a (fun i => ⟨(W.smul_mem_iff (s0 i)).1 (u i).1, (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (u i).2⟩) σ i k)

theorem rep (h : DominatesIterates F G) (progression2 : EigenvectorHeightBound F) : boundedFrameRescaling G := fun D R J E r A U P 𝔱 E₀ c a z u v w => by
  let s := scaleOfGrowthBound h.1 c.1
  have t := degree_blockSum_ge P
  have : ∀ i, ∃ d : ℂ, d ≠ 0 ∧ ∀ k, (flagWeightsSatisfy (G R) ((d • P.e i) k) ∧ flagWeightsSatisfy (G R) ((d⁻¹ • P.f i) k)) ∧ (d • P.e i) k ∈ E₀ ∧ (d⁻¹ • P.f i) k ∈ E₀ :=
    fun i => by
    choose! l l1 routing_lower_bound using fun a m => w a m i
    obtain ⟨r1, -, r2⟩ := root_space_decomposition D 𝔱 J a z
    have hEigen : ∀ a ∈ 𝔱, B D.L (permutationTags (countable_algebraicClosure_rat a)) (P.f i) = -l a • P.f i := fun a m => by
      have := congrArg (S powAct) (routing_lower_bound a m)
      rw [← bracket_apply, galoisMap_bracket, conjMap_ofReal, galoisMap_smul, t.isFormula_set_eq, map_smul, sq_sub_mem_ideal, (r2 l _ routing_lower_bound (t.e0 i)).1 a m, smul_comm (-l a)] at this
      exact smul_right_injective _ (t.coe_coeff_ne_zero i) this
    have e0 : P.e i ∉ degreeBlock 𝔱 := fun m => smul_ne_zero two_ne_zero (t.e0 i) ((t.bracket_h_e_self i).symm.trans (bilinear_eq_zero_of_mem (dist_sq_le_of_segment z) ((r1 _).1 fun a m => by
      rw [← bracket_apply, map_log_jacobian_det, hEigen a m, bracket_apply (permutationTags _), routing_lower_bound a m]; simp) m))
    have hNotMem : P.f i ∉ degreeBlock 𝔱 := fun m => e0 (by rw [← conjMap_conjMap (P.e i), t.isFormula_set_eq]; exact galois_mem_rationalSpan powAct _ (smul_mem _ _ m))
    obtain ⟨-, d, d0, d1, d2⟩ := progression2 D R 𝔱 J l _ E₀ c a z u e0 fun a m => ⟨routing_lower_bound a m, l1 a m⟩
    obtain ⟨-, d', hBoundD, hMemD, hEqD⟩ := progression2 D R 𝔱 J (-l) _ E₀ c a z u hNotMem fun a m => ⟨hEigen a m, neg_mem (l1 a m)⟩
    replace d1 : IsIrreducibleClosed (s.affineLineGrading 1) (d • P.e i) := d1
    replace hMemD : IsIrreducibleClosed (s.affineLineGrading 1) (d' • P.f i) := hMemD
    obtain ⟨j, o⟩ := Function.ne_iff.1 (t.e0 i)
    have q : ∀ k, (d⁻¹ • P.f i) k = ((d • P.e i) j + (d • P.e i) j) * (B D.L (B D.L (d • P.e i) (d' • P.f i)) (d • P.e i) j)⁻¹ *
        (d' • P.f i) k := fun k => by
      replace o : P.e i j ≠ 0 := o
      simp only [map_smul, LinearMap.smul_apply, t.bracket_h_e_self, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    refine ⟨d, d0, fun k => ⟨⟨alg_bound_mono (d1 k) (fin h c.1 1), ?_⟩, d2 k, ?_⟩⟩ <;> rw [q]
    · exact alg_bound_mono (segmentProfile (segmentProfile (up (bracket2 (d1 j) (d1 j))) (bounded_inv (hBEstimate2 c.2 (hBEstimate2 c.2 d1 hMemD) (fun k => up (d1 k)) j))) (up (hMemD k)))
        (fin h c.1 _)
    · exact mul_mem (mul_mem (add_mem (d2 j) (d2 j)) (inv_mem (Support2.monoElt (Support2.monoElt d2 hEqD) d2 j))) (hEqD k)
  choose d d0 d1 using this
  obtain ⟨P', p, q⟩ := exists_rescaled_frame P d0 fun i k => (d1 i k).2
  exact ⟨P', ⟨le_trans v (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, alg_bound_mono a.2 (fin h c.1 0)⟩), fun i =>
    ⟨(q i).1 ▸ fun k => (d1 i k).1.1, (q i).2 ▸ fun k => (d1 i k).1.2⟩⟩, p, fun i => ⟨_, (q i).1, by
      rw [(q i).2, smul_inv_smul₀ (d0 i)]⟩⟩
end PureShimuraBounds2.LatticeExpressionJoinBound.RootSpaces
