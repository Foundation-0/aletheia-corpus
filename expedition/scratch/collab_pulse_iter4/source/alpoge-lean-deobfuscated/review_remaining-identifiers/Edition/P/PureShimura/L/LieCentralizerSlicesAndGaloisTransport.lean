/- Reading edition
Studies centralizers of Lie subalgebras on slices, their behaviour under automorphisms and
Killing-form invariance, Galois transport of points, and counts translates landing in a
bounded region by a polynomial bound.
-/

import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements
import P.PureShimura.R.RoutingSymmetryAndKillingCasts
import P.PureShimura.C.CellProjectionsAndSlTwoFrames
import P.PureShimura.K.KillingOrthogonalComplementsAndProjections

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
open Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.HeightBoundedSubspaces PureShimura2.LinearGroup.EffectiveHeightBounds4 PureShimura2.LinearGroup.CoordinateAgreement
open Siegel2 (intMatrixToReal2)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 count2)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : Datum2} {U V : RationalSubspace D.n} {x x' y : Vec2 D.n ℝ} {t : Vec2 D.n ℤ} {γ : IntGL D.n} {natSmulCancels : D.ThetaFamilyData} {σ : ℂ ≃+* ℂ} {u v : ℕ → SquareMatrix D.n ℤ}

theorem lie_domain_eq_of_admissible (h : x ∈ D.subspaceSlice V y) : D.subspaceSlice V x = D.subspaceSlice V y := by
  exact Set.ext fun z => and_congr_right' ⟨fun a => sub_add_sub_cancel z x y ▸ add_mem a h.2,
    fun a => sub_sub_sub_cancel_right z x y ▸ sub_mem a h.2⟩
theorem lie_center_map_aut (h : IsAut2 D.L D.y₀ γ) : (D.lieCenter U).map (castMap2 γ).mulVecLin = D.lieCenter (U.map (castMap2 γ).mulVecLin) := by
  have i : ∀ a, hgZero2 ℚ γ *ᵥ a = 0 ↔ a = 0 := fun a => ⟨fun e => by
    rw [← one_mulVec a, ← (cast_integral_matrix_inv_products γ).2, ← mulVec_mulVec, e, mulVec_zero], fun e => by rw [e, mulVec_zero]⟩
  have k : ∀ z, hgZero2 ℚ γ *ᵥ z ∈ D.lieCenter (U.map (castMap2 γ).mulVecLin) ↔ z ∈ D.lieCenter U := fun z => by
    rw [mem_centralizer_iff2, mem_centralizer_iff2]
    exact Set.forall_mem_image.trans (forall₂_congr fun a _ => (congrArg (· = 0) (harm.monoElt (cast_matrix_intertwines_ad h) a z)).to_iff.symm.trans (i _))
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun z m => (k z).2 m) fun z m => ?_
  have e : hgZero2 ℚ γ *ᵥ hgZero2 ℚ γ⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec]
  exact ⟨_, (k _).1 (e.symm ▸ m), e⟩
theorem centralizer_symm (h : V ≤ D.lieCenter U) : U ≤ D.lieCenter V := by
  exact fun a m => mem_centralizer_iff2.2 fun b k => by rw [ad_mul_vec_antisymm, mem_centralizer_iff2.1 (h k) a m, neg_zero]
theorem ad_eq_on_subspace (h : x ∈ D.subspaceSlice (D.lieCenter U) y) : ∀ w ∈ project2 U, ad D.L ℝ x *ᵥ w = ad D.L ℝ y *ᵥ w := by
  intro w m
  rw [← sub_eq_zero, ← sub_mulVec, ← ad_sub, ad_mul_vec_antisymm, mem_realSpan_centralizer_iff.1 h.2 w m, neg_zero]
theorem hConv2 (hFlatY : D.IsMinimalLie U y) (h : x ∈ D.subspaceSlice (D.lieCenter U) y) : D.IsMinimalLie U x := by
  exact ⟨⟨h.1, hFlatY.1.2.1, fun a m => ad_eq_on_subspace h _ (cast_mem_realSpan m) ▸ hFlatY.1.2.2 a m⟩, fun W s l => hFlatY.2 W s fun w m => l ⟨m.1,
    -(ad D.L ℝ y *ᵥ w), by rw [mulVecLin_apply, mulVec_neg, ad_eq_on_subspace h _ (ad_mulVec_mem_of_generators hFlatY.1.2.2 w m.1), ad_sq_on_pp_eq_neg hFlatY.1.1 m.2, neg_neg]⟩⟩
theorem killing_form_invariant_aut (g : IsAut2 D.L D.y₀ γ) : bounded_generated_field_properties D (γ.1 *ᵥ t) (γ.1 *ᵥ t) = bounded_generated_field_properties D t t := by
  conv_rhs => rw [bounded_generated_field_properties, ← cast_matrix_preserves_killing g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem finite_translate_set_bound (smul_of_isIntegral : QuadraticProjectionBound) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (exists_iterated_contraction : BoundedSymplecticDiagonalization) (scaleChain : BlockStatementFamily) (bs : IntertwinerEntryBound)
    (P P' : IntGL D.n) {c : ℝ} (hc : 0 < c) : ∃ k : ℕ, ∀ y U (B : ℕ), D.IntegralChangeOfBasis P c y → D.IsMinimalLie U y → D.PrimePowerOrbitLocalSpec U B →
    ∃ S : Finset (Vec2 D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.subspaceSlice (D.lieCenter U) y, ∀ γ ∈ D.level2 3, LinearGroup.RationalSlTwoFrame D (D.lieCenter U) t x →
      |bounded_generated_field_properties D t t| ≤ B → D.IntegralChangeOfBasis P' c (act2 γ x) → act2 γ x ∈ S := by
  obtain ⟨a, ha⟩ := scaleChain D
  obtain ⟨C1, h1⟩ := exists_cell_projection_bound smul_of_isIntegral P hc
  obtain ⟨hTwoLeC, h2⟩ := exists_cell_projection_bound smul_of_isIntegral P' hc
  obtain ⟨crossBound, h3⟩ := bs D P P' c hc
  obtain ⟨linearBound, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := exists_eval_le_pow ((2 * (C hTwoLeC * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈linearBound⌉₊ * (.X + 1) + C ⌈crossBound⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U B r hFlatY d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, hCapacity3, -⟩ := overflow_le_bucket_capacity D U y hFlatY.1
  obtain ⟨s, v, hVCondition, -⟩ := h1 U y B r hFlatY.1 d
  obtain ⟨N, nb, hNSpec⟩ := (ha (D.lieCenter U) _ ((ha U _ s).2 ⊥ (show (⊥ : RationalSubspace D.n) ≤ _ from bot_le)).2).1 y hCapacity3
  obtain ⟨S, S1, hSSpec⟩ := count2 (hTwoLeC * N ^ 2 + ⌈linearBound⌉₊ * (B + 1) + ⌈crossBound⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : Vec2 D.n ℝ) => ∃ V t, D.TorsionMatrixCompatibility V p ∧ D.IsCellProjection V N (of fun i j => d (0, i, j)) ∧
      LinearGroup.RationalSlTwoFrame D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - intMatrixToReal2 (of fun i j => d (2, i, j)) *ᵥ y ∈ project2 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, hMulLeftLe, hSpec⟩ ⟨V', t', b1, b2, first_index_card_le_two_pow_T, hCondPrime, hSpecPrime⟩
    obtain rfl := le_antisymm (le_of_basis_mem a2 a1 fun _ => (b2.2 _).1) (le_of_basis_mem b2 b1 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_injective D.mem
      (by rw [ad_cast_int, ad_cast_int, hMulLeftLe, hCondPrime] : ad D.L ℚ (matrixCentralizer t) = ad D.L ℚ (matrixCentralizer t'))) i)
    refine frame_point_unique energyBounds b1 ⟨a1.1, ((project2 V).smul_mem_iff (projection_zero_of_neg_eigenvector hVCondition).ne').1 ?_⟩ a3 first_index_card_le_two_pow_T
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem hSpec hSpecPrime)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g ((energyBounds D _ y hCapacity3).1 x m).1).1
  obtain ⟨-, v', hVPrimeCondition, b1⟩ := h2 _ _ N r' o' (PrimeFiltrationFamily.projection_level_map_aut g hNSpec)
  have p' := sl_two_frame_map g pi
  have b2 := h4 _ _ _ _ (B + 1 : ℕ) r' r' (fiberPerm (ad_mulVec_centralizer_eq_zero p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← killing_eq_trace_ad_mul, ← bounded_generated_field_properties, killing_form_invariant_aut g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have first_index_card_le_two_pow_T := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [intMatrixToReal_mul3, intMatrixToReal_mul3, transpose_mul, mul_assoc, twisted_killing_transpose_conj g, ← mul_assoc, transpose_mul_killingForm_comm hVCondition (hConv2 hFlatY m).1, ← mul_assoc]
    refine congrArg (· * _) (matrix_ext_of_dot_mul_vec fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, PrimeFiltrationFamily.twisted_killing_pairing_eq, PrimeFiltrationFamily.twisted_killing_pairing_eq, PrimeFiltrationFamily.involution_eq_on_centralizer (overflow_le_bucket_capacity D _ y hCapacity3).2.2.2.1 m.2
      (realSpan_le_realSpan_iff.2 (centralizer_symm le_rfl) (weight_polynomial_matrix_bound hVCondition b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact hAux12 hVCondition hFlatY.1)
  refine hSSpec (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', hVPrimeCondition, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(b1 i j).trans (Nat.cast_le.2 (by omega)), (slotOf (b2 i j)).trans (Nat.cast_le.2 (by omega)),
      (slotOf (first_index_card_le_two_pow_T i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := auxNode hFlatY.1 (weight_polynomial_matrix_bound hVCondition (y - u)) fun z k => (two_pow_mono hVCondition _ k).trans (mul_eq_zero_of_right _ ((killing_symm _ _).trans
      (((exists_iterated_contraction D).2 y hFlatY.1.1).2.2 U ((minLie D U y).2 hFlatY).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, hStep16 hVCondition hFlatY.1 hu] at e
    change (B : ℝ) • intMatrixToReal2 γ.1 *ᵥ x - intMatrixToReal2 (γ.1 * v) *ᵥ y ∈ _
    rw [intMatrixToReal_mul3, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact PrimeFiltrationFamily.arithmetic_action_mem_mapped_span (Submodule.smul_mem _ _ (add_mem m.2 hz))

theorem galois_transport_preserves_norm (m0 : FrobeniusNorm) (hIgnore : Transfer4) (pc : hasSizeBound) (reduction_main2 : ChartVariationExists) (mv : natSmulCancels.GaloisCompatibleData σ x x' v) (intCast_mulVec_eq : IsModularlyIntertwined v V V) (p : LinearGroup.RationalSlTwoFrame D V t x) :
    ∃ t', LinearGroup.RationalSlTwoFrame D V t' x' ∧ bounded_generated_field_properties D t' t' = bounded_generated_field_properties D t t := by
  have hx := (natSmulCancels.wf _ _ _ _ mv).2.1
  obtain ⟨v', hvRel, -⟩ := (m0 D (correspondenceOfDatum natSmulCancels) σ x x' v mv).1
  obtain ⟨l1, hPairSpec, -⟩ := hIgnore D v v' hvRel
  have hd := fun a h => reduction_main2 D (correspondenceOfDatum natSmulCancels) σ x x' v a (pc D D natSmulCancels natSmulCancels) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (ad_mulVec_self _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', ⟨(l1 _ _ lt).2.2.2.1 V V intCast_mulVec_eq p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : IsModularlyIntertwined v (Submodule.span ℚ {matrixCentralizer t}) (Submodule.span ℚ {matrixCentralizer t'}) := hPairSpec _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (can_route_symm hvRel) _ _ ((k D v' v (can_route_symm hvRel) V V ((k D v v' hvRel V V intCast_mulVec_eq).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' hvRel _ _ d1).2.2.2.1).1).1
    have d3 : IsModularlyIntertwined v (V ⊓ D.lieCenter (Submodule.span ℚ {matrixCentralizer t})) (V ⊓ D.lieCenter (Submodule.span ℚ {matrixCentralizer t'}) ⊓ D.lieCenter (D.partner x')) :=
      hPairSpec _ _ fun b hb => by
        have e := mem_centralizer_span_singleton_iff.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 V V intCast_mulVec_eq hb.1, mem_centralizer_span_singleton_iff.2 ?_⟩, (mem_partner_subalgebra_iff hx).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have hInfEqLeft := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' hvRel _ _ d3).1)
    exact (mem_partner_subalgebra_iff hx).1 (hInfEqLeft.ge ⟨ha, mem_centralizer_span_singleton_iff.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [killing_cast_int, killing_cast_int] at this
    exact_mod_cast this.symm

variable (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) (c1 : PointMorphisms) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (bracket_coroot_sum : SelfCorrespondencePreservesLeafSpace)
include overflow_le_bucket_capacity minLie c2 m0 c1 height_bound_of_offdiag bracket_coroot_sum
theorem exists_galois_lift_on_slice (m : natSmulCancels.GaloisCompatibleData σ y y u) (hFlatY : D.IsMinimalLie U y) (h : x ∈ D.subspaceSlice (D.lieCenter U) y) : ∃ x' ∈ D.subspaceSlice (D.lieCenter U) y, ∃ v v',
    natSmulCancels.GaloisCompatibleData σ x x' v ∧ LocalCompatibility2 D v v' ∧ IsModularlyIntertwined v' U U ∧ ∀ w ∈ hStab2 U, smooth_hypersurfaces_result v *ᵥ w = smooth_hypersurfaces_result u *ᵥ w := by
  obtain ⟨W, le, slotDegree, e⟩ := (minLie D _ y).1 (overflow_le_bucket_capacity D U y hFlatY.1).2.2.2.1
  obtain ⟨W', -, a1, a2, -, a3⟩ := height_bound_of_offdiag D (correspondenceOfDatum natSmulCancels) σ y y u W (c1 D natSmulCancels) m slotDegree
  obtain ⟨u', hUPrimeSpec, -⟩ := (m0 D (correspondenceOfDatum natSmulCancels) σ y y u m).1
  obtain rfl : W = W' := by
    have b := (k D u u' hUPrimeSpec _ _ ((k D u u' hUPrimeSpec W W' a1).2.1 W W (bracket_coroot_sum D natSmulCancels σ y u W m slotDegree)).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x', hx, v, mv, hMulLeftLe⟩ := a3 x (e.ge h)
  obtain ⟨v', hvRel, -⟩ := (m0 D (correspondenceOfDatum natSmulCancels) σ x x' v mv).1
  have hInvU := bracket_coroot_sum D natSmulCancels σ y u U m hFlatY
  have z : ∀ w ∈ hStab2 U, smooth_hypersurfaces_result v *ᵥ w = smooth_hypersurfaces_result u *ᵥ w := fun w s => by
    rw [← sub_eq_zero, ← sub_mulVec, ← limMatrix_sub]
    refine mul_le' (W := ⊥) (fun a ha => (dvd_mulVec_iff_limMatrix_zero (hvRel.c.sub2 hUPrimeSpec.c)).1 fun N p i => ?_) w s
    obtain ⟨γ, hγ, e1, e2⟩ := hMulLeftLe N p
    obtain ⟨b, hb, hBApprox⟩ := hInvU N p a ha
    rw [show (v N - u N) *ᵥ a = v N *ᵥ a - (γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) - (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, intCastVec_injective ((LinearGroup.int_cast_mulVec_rat γ.1 b).trans ((c2 D W y γ hγ slotDegree e1).2 _ (centralizer_symm le hb)))]; abel]
    exact dvd_sub (dvd_add (dvd_mulVec_sub e2 a i) (by
      rw [mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (hBApprox j).mul_left _)) (hBApprox i)
  exact ⟨x', e.le hx, v, v', mv, hvRel, ((k D v v' hvRel U U ((mapsSubspace_iff_baseChange hvRel.c).2 fun w s =>
    z w s ▸ (mapsSubspace_iff_baseChange hUPrimeSpec.c).1 hInvU w s)).2.2.2.2 le_rfl).1, z⟩
include lv energyBounds map_arithmeticAction2
theorem dvd_sub_mulVec (m : natSmulCancels.GaloisCompatibleData σ y y u) (m' : natSmulCancels.GaloisCompatibleData σ x x v) (hFlatY : D.IsMinimalLie U y) (h : x ∈ D.subspaceSlice (D.lieCenter U) y) :
    ∀ N : ℕ, 0 < N → ∀ a, matrixCentralizer a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - v N) *ᵥ a) i := by
  obtain ⟨x', hx, w, w', hWCondition, ww, hWPrimeCondition, z⟩ := exists_galois_lift_on_slice overflow_le_bucket_capacity minLie c2 m0 c1 height_bound_of_offdiag bracket_coroot_sum m hFlatY h
  obtain ⟨β, hβ, e, s⟩ := (m0 D (correspondenceOfDatum natSmulCancels) σ x x' w hWCondition).2.1 1 (one_mem _) x v ((PrimeFiltrationFamily.arithmeticAction_one_apply x).symm ▸ m')
  have hInvU : IsCoherentSeq u := (natSmulCancels.wf _ _ _ _ m).2.2.2.1
  have intCast_mulVec_eq : IsCoherentSeq v := (natSmulCancels.wf _ _ _ _ m').2.2.2.1
  replace s : smooth_hypersurfaces_result v = ratMatrixToAlgebra (castMap2 β) * smooth_hypersurfaces_result w := (limMatrix_eq_of_congr (by simpa only [Units.val_one, mul_one] using s)).trans
    ((limMatrix_mul _ _).trans (congrArg (· * _) (preservesLie_complexify _)))
  have g := (((lv D 3).1 β).1 hβ).1
  have hCapacity3 := (overflow_le_bucket_capacity D U y hFlatY.1).2.2.2.1
  have b : U.map (castMap2 β).mulVecLin = U := Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun a ha => by
    have := (mapsSubspace_iff_baseChange intCast_mulVec_eq).1 (bracket_coroot_sum D natSmulCancels σ x v U m' (hConv2 hFlatY h)) _ ((mapsSubspace_iff_baseChange ww.symm.c).1 hWPrimeCondition _ (ratEmbed_mem_baseChange_iff.2 ha))
    rwa [s, ← mulVec_mulVec, ww.nonsing_inv_mul_eq_one, ratEmbed_mulVec, ratEmbed_mem_baseChange_iff] at this) (Submodule.equivMapOfInjective _
      (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (cast_integral_matrix_inv_products β).1)) U).finrank_eq.le
  obtain ⟨W, le, slotDegree, e'⟩ := (minLie D _ y).1 hCapacity3
  have f := (c2 D W y β hβ slotDegree (by
    rw [e', ← lie_domain_eq_of_admissible hx, (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g ((energyBounds D _ y hCapacity3).1 x' hx).1).2.1, lie_center_map_aut g, b, ← e, lie_domain_eq_of_admissible h, lie_domain_eq_of_admissible hx])).2
  refine fun N p a ha => (dvd_mulVec_iff_limMatrix_zero (hInvU.sub2 intCast_mulVec_eq)).2 ?_ N p
  rw [limMatrix_sub, sub_mulVec, s, ← mulVec_mulVec, z _ (ratEmbed_mem_baseChange_iff.2 ha), sub_eq_zero]
  exact sector_and_auxiliary_inputs fun φ => ((dual_comp_ratEmbed_mulVec φ _ _).trans (f _ (centralizer_symm le ((mapsSubspace_iff_baseChange hInvU).1 (bracket_coroot_sum D natSmulCancels σ y u U m hFlatY) _ (ratEmbed_mem_baseChange_iff.2 ha) φ)))).symm

theorem galois_slice_assembly (re : AdaptedPolynomialBasis) (smul_of_isIntegral : QuadraticProjectionBound) (exists_iterated_contraction : BoundedSymplecticDiagonalization) (scaleChain : BlockStatementFamily) (bs : IntertwinerEntryBound) (hIgnore : Transfer4) (pc : hasSizeBound) (reduction_main2 : ChartVariationExists) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (S : Scheme2) :
    schemeStabilizerBound S := by
  classical
  intro D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose κ hEstimate13 using fun P P' => finite_translate_set_bound (D := D) smul_of_isIntegral lv overflow_le_bucket_capacity energyBounds minLie map_arithmeticAction2 exists_iterated_contraction scaleChain bs P P' c0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  obtain ⟨e, he⟩ := exists_eval_le_pow (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y k₀ U t x B hk hFlatY de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have hActionCondition := (map_arithmeticAction2 D D _ U y ((lv D 3).2 γ g) hFlatY.1).2.2.2.2 hFlatY
  rw [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at hActionCondition
  choose Q countable4 hQ using fun P' => hEstimate13 P P' _ _ B hr hActionCondition (PrimeFiltrationFamily.projection_level_map_aut g de)
  obtain ⟨k₁, i₁, d₁⟩ := (zilber_pink_of_orthogonal_to_both D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (zilber_pink_of_orthogonal_to_both D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, hvRel, intCast_mulVec_eq, -⟩ := exists_galois_lift_on_slice overflow_le_bucket_capacity minLie c2 m0 c1 height_bound_of_offdiag bracket_coroot_sum m hFlatY h
    obtain ⟨t', p, q⟩ := galois_transport_preserves_norm m0 hIgnore pc reduction_main2 mv (k D v' v hvRel.symm U U intCast_mulVec_eq).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (PrimeFiltrationFamily.arithmetic_action_mem_domain g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' _ _ (lie_center_map_aut g ▸ (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g (overflow_le_bucket_capacity D U y hFlatY.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (lie_center_map_aut g ▸ sl_two_frame_map g p) (by rwa [killing_form_invariant_aut g, q]) r⟩, _, PrimeFiltrationFamily.arithmeticAction_mul_apply β γ x' ▸
        ((m0 D (correspondenceOfDatum _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (countable4 P').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h'))))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => dvd_sub_mulVec lv overflow_le_bucket_capacity energyBounds minLie map_arithmeticAction2 c2 m0 c1 height_bound_of_offdiag bracket_coroot_sum m m' hFlatY h⟩

end PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
