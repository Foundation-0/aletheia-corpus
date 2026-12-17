/- Reading edition
Shows centralizers reverse inclusion, studies flat subalgebras through special points and
trace equalities for projections, and combines these with many auxiliary inputs to derive
a conditional implication for each scheme.
-/

import P.PureShimura.D.DualDetectionAndTransferPredicate

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.EffectivePrimeBound
open Matrix Finset PureShimura2.hasTranslationInvariantSize PureShimura2.L PureShimura2.BinaryPolynomial2.A Filter Topology
variable {D : Datum2} {U V : RationalSubspace D.n} {x y : Vec2 D.n ℝ}
theorem centralizer_antitone (h : U ≤ V) : D.lieCenter V ≤ D.lieCenter U := le_centralizer_symm (h.trans (le_centralizer_symm le_rfl))
theorem auxNode (overflow_le_bucket_capacity : F.SpecialLieStructure) (h : D.TorsionMatrixCompatibility U y) {e} (n : ∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) : ∃ a ∈ U, e - a ∈ D.lieCenter U := by
  obtain ⟨N, hPos13, hNSpec⟩ := (overflow_le_bucket_capacity D U y h).1
  obtain ⟨d, A, -, d0, q, -⟩ := LinearGroup.exists_common_denominator_vec e e
  obtain ⟨b, m, o⟩ := hNSpec A
  have k := U.smul_mem (N * d : ℚ)⁻¹ m
  refine ⟨_, k, mem_centralizer_iff2.2 fun u p => PrimeFiltrationFamily.trace_form_nondegenerate h (mulVec_sub _ e _ ▸ sub_mem (n u p) (h.2.1 u p _ k)) fun u' p' => ?_⟩
  rw [killing_ad_mulVec_left, ← inv_smul_smul₀ (a := (N * d : ℚ)) (by positivity) e, ← smul_sub, mul_smul, ← q, smul_dotProduct, o _ (h.2.1 u p u' p'),
    smul_zero, neg_zero]
theorem exists_special_point_flat (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity) (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) (Y : y ∈ D.X) : ∃ U x, D.IsMinimalLie U y ∧ x ∈ D.subspaceSlice U y ∧ D.IsSpecialPoint x ∧
    D.partner x ≤ D.partner y ∧ U ≤ D.partner y ∧ D.partner y ≤ U ⊔ D.partner x ∧ D.partner y ≤ traceOrthogonalCenter y ⊔ U ∧ ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.lieCenter (D.lieCenter (D.partner y)) → (∀ s ∈ D.lieCenter (D.partner y) ⊓ D.lieCenter (D.lieCenter (D.partner y)), e ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ s = 0) → e ∈ U := by
  have A := admissible_minimal_subspace Y
  obtain ⟨U, le, t, w⟩ := (minLie D _ y).1 (compatible_of_admissible A)
  obtain ⟨x, m, c⟩ := Set.Nonempty.of_closure ⟨y, (frameworkInput D).2.2 _ y A⟩
  have lx : D.partner x ≤ D.partner y := sInf_le ⟨A.2.1, sub_add_cancel x y ▸ add_mem m.2 A.2.2⟩
  rw [← w] at m
  obtain ⟨s1, s2, mulVec_eq_zero_of_det_ne_zero⟩ := (exists_iterated_contraction D).2 y Y
  have o : ∀ a ∈ U, ∀ c ∈ D.lieCenter U, a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ c = 0 := fun a p c q => Rat.cast_eq_zero.1
    ((PrimeFiltrationFamily.killing_pairing_rat_cast_real a c).symm.trans (mulVec_eq_zero_of_det_ne_zero U ((minLie D U y).2 t).2.1 _ (cast_mem_realSpan p) _ (cast_mem_realSpan q)))
  have hAdPreserve : ∀ a ∈ D.partner y, ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := fun a p => by
    have k : ∀ {a}, a ∈ ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := by simp
    exact k.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ project2 U}) ⟨fun a p b q => k.2 fun u r => by
      rw [base_scale_input, ad_mul_vec_antisymm a]
      exact add_mem (k.1 q _ (k.1 p u r)) (neg_mem (k.1 p _ (k.1 q u r))), mem_real_span_iff_rho_add_central.2 fun φ => k.2 fun u r => by
        rw [ad_mul_vec_antisymm, ← functional_comp_ad_mulVec]; exact neg_mem (mem_real_span_iff_rho_add_central.1 (t.1.2.2 u r) φ)⟩ p)
  have hAdSupMem : ∀ a ∈ U ⊔ D.partner x, ∀ b ∈ U ⊔ D.partner x, ad D.L ℚ a *ᵥ b ∈ U := fun a p b q => by
    obtain ⟨u, z, a, p', rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, q', b, r, rfl⟩ := Submodule.mem_sup.1 q
    rw [ad_add, add_mulVec, mulVec_add (ad D.L ℚ a), mem_centralizer_iff2.1 (le_lieCenter_of_derivation_bot c.2 r) a p', add_zero, ad_mul_vec_antisymm a]
    exact add_mem (hAdPreserve _ (sup_le le lx q) u z) (neg_mem (hAdPreserve _ (lx p') v q'))
  have l1 : D.partner y ≤ U ⊔ D.partner x := sInf_le ⟨fun a p b q => Submodule.mem_sup_left (hAdSupMem a p b q), by
    rw [realSpan_sup]
    simpa using Submodule.add_mem_sup (neg_mem m.2) (admissible_minimal_subspace c.1).2.2⟩
  have routing_lower_bound : D.partner y ≤ traceOrthogonalCenter y ⊔ U := fun a p => by
    obtain ⟨u, q, r⟩ := auxNode overflow_le_bucket_capacity t.1 (hAdPreserve a p)
    have k := sub_mem p (le q)
    refine sub_add_cancel a u ▸ Submodule.add_mem_sup ⟨k, mem_centralizer_iff2.2 fun b s => PrimeFiltrationFamily.trace_form_nondegenerate t.1 (hAdSupMem b (l1 s) _ (l1 k)) fun v z => ?_⟩ q
    rw [killing_ad_mulVec_left, killing_symm, ad_mul_vec_antisymm, o _ (neg_mem (hAdPreserve b s v z)) _ r, neg_zero]
  refine ⟨U, x, t, m, c, lx, le, l1, routing_lower_bound, fun e n k z => ?_⟩
  obtain ⟨u, q, r⟩ := auxNode overflow_le_bucket_capacity t.1 n
  have hSubMem := sub_mem k (le_centralizer_symm le_rfl (le q))
  have hDiffMem2 : e - u ∈ D.lieCenter (D.partner y) := le_centralizer_symm (routing_lower_bound.trans (sup_le (inf_le_right.trans (le_centralizer_symm inf_le_left)) (le_centralizer_symm inf_le_right))) ⟨hSubMem, r⟩
  have := s2 _ ((s1 _).1 hDiffMem2) ((PrimeFiltrationFamily.killing_pairing_rat_cast_real _ _).trans (by rw [sub_dotProduct, z _ ⟨hDiffMem2, hSubMem⟩, o u q _ r]; simp)).ge
  exact sub_eq_zero.1 (_root_.funext fun i => Rat.cast_eq_zero.1 (congrFun this i) : e - u = 0) ▸ q
variable {l : ℕ} [Fact l.Prime] (size2 : LogarithmExistence) (P : Place2 l) (t1 : StabilizerFixesCentralizerModLevel) (hAuxInput13 : LinearGroup.SelfCorrespondencePreservesLeafSpace) {S : Scheme2} {σ : IsIntegralAutomorph} {g g' : SquareMatrix D.n ℚ_[l]} {X X' : Vec2 D.n ℚ_[l]}
include size2 t1 hAuxInput13
theorem hNormSmul (r : BoundedRepresentation (S.C D) y σ g X) (t : D.IsMinimalLie U y) (φ : ℂ →ₗ[ℚ] ℚ) : (∀ u ∈ U, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) ∈ U) ∧
    φ ∘ P.j ∘ X ∈ D.lieCenter (D.lieCenter (D.partner y)) := by
  have d := degree4 size2 P r.2
  have e : ∀ u, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) = _ := fun u => (ad_mul_vec_antisymm _ _).trans (congrArg _ (dual_comp_ad_mulVec_cast (φ ∘ₗ P.j.toRatAlgHom.toLinearMap) X u).symm)
  obtain ⟨u, m, s⟩ := r.1
  exact ⟨fun a p => e a ▸ neg_mem (mem_span_iff_functionals.1 (d.int d (B := 1) (fun a p => ⟨s.isActiveSlot (hAuxInput13 D _ σ y u U m t) a p, by simp⟩)
    (Submodule.subset_span ⟨a, p, rfl⟩)).1 _), mem_centralizer_iff2.2 fun a p => by rw [e, d.mulVec_eq_zero_of_fixed (r.1.perm_apply_eq_of_fixes_torsion t1 a p), comp_zero_vec, neg_zero]⟩
theorem trace_height_bound (pl : CoordinateDenominatorBound) (powAct : GaloisTransportOfLieDomains) (lv : F.CanonicalHeights2) (c2 : F.hTwoLeC) (finiteness_branch_of_auxiliary_results : F.FieldEmbeddingTransfer) (m0 : LinearGroup.FrobeniusNorm) (r : BoundedRepresentation (S.C D) y σ g X) (r' : BoundedRepresentation (S.C D) x σ g' X')
    (t : D.IsMinimalLie U y) (m : x ∈ D.subspaceSlice U y) {s} (s1 : s ∈ D.lieCenter U) (s2 : s ∈ D.lieCenter (D.partner y)) (mulVec_eq_zero_of_det_ne_zero : s ∈ D.lieCenter (D.partner x)) {π} (p : IsSelfAdjointProjection π)
    (c : ∀ Z, Commute Z (ad D.L ℂ (ratCastVec ℂ s)) → Commute π Z) : (ad D.L ℂ (P.j ∘ X) * π).trace = (ad D.L ℂ (P.j ∘ X') * π).trace := by
  obtain ⟨v, hWitness⟩ := (pl l).2 P (.refl ℂ)
  obtain ⟨F, _, e, he⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), ∀ a, ‖e a‖ = v.ν a :=
    ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, fun _ => rfl⟩
  have hCont := (AddMonoidHomClass.isometry_of_norm (e.comp P.j) fun a => (he _).trans (hWitness a)).continuous
  have n1 : ‖(l : F)‖ < 1 := by rw [← map_natCast e, he]; exact nu_lt_one v
  have := charZero_of_injective_ringHom e.injective
  have cm : ∀ G : SquareMatrix D.n ℚ_[l], harm D.L G → G *ᵥ ratCastVec _ s = ratCastVec _ s → π * G.map P.j = G.map P.j * π := fun G h f => c _ (by
    have := congrArg (·.map P.j) (h (ratCastVec _ s))
    simp only [f, Matrix.map_mul, map_ad, comp_ratCastVec] at this
    exact this)
  have cF : ∀ G : SquareMatrix D.n ℚ_[l], π * G.map P.j = G.map P.j * π → π.map e * G.map (e.comp P.j) = G.map (e.comp P.j) * π.map e := fun G h =>
    (Matrix.map_mul.symm.trans (congrArg (·.map e) h)).trans Matrix.map_mul
  have i : π.map e * π.map e = π.map e := by rw [← Matrix.map_mul, p.1]
  have d1 : ∀ γ ∈ D.level2 3, intToPadic l γ.1 *ᵥ ratCastVec _ s = ratCastVec _ s → (cut2 (π.map e) ((intToPadic l γ.1).map (e.comp P.j))).det = 1 := fun γ h f => by
    obtain ⟨a, b⟩ := ((lv D 3).1 γ).1 h
    have z : (intToPadic l γ.1).map P.j = γ.1.map Int.cast := Matrix.ext fun _ _ => map_intCast P.j _
    rw [← map_one e, ← det_eq_one2 b (killing_det_ne_zero D.mem) (cast_matrix_preserves_killing a) p.1 (z ▸ cm _ (cast_matrix_intertwines_ad a) f) p.2, map_det2, ← z]; rfl
  have f := r.1.perm_apply_eq_of_fixes_torsion t1 s s2
  have f' := r'.1.perm_apply_eq_of_fixes_torsion t1 s mulVec_eq_zero_of_det_ne_zero
  have a := cF _ (cm _ r.1.smooth_hypersurfaces_result f)
  have a' := cF _ (cm _ r'.1.smooth_hypersurfaces_result f')
  obtain ⟨u, k, T⟩ := r.1
  obtain ⟨u', k', T'⟩ := r'.1
  obtain ⟨U', -, b1, b2, -, first_index_card_le_two_pow_T⟩ := (powAct S D σ y y u k).2.2 U t
  have hPair9 := (finiteness_branch_of_auxiliary_results D _ σ y y u U _ k ((finiteness_branch_of_auxiliary_results D _ σ y y u U U k (hAuxInput13 D _ σ y u U k t)).2.1 U' b1)).1
  obtain rfl : U = U' := (Submodule.eq_of_le_of_finrank_le inf_le_left hPair9).symm.trans (Submodule.eq_of_le_of_finrank_le inf_le_right (b2.trans_le hPair9))
  obtain ⟨x', -, v, hv, hExists⟩ := first_index_card_le_two_pow_T x m
  choose! γ g1 g2 hComp10 using hExists
  obtain ⟨β, hBeta, -, hBetaSpec⟩ := (m0 D (LinearGroup.correspondenceOfDatum (S.C D)) σ x x u' k').2.1 1 (one_mem _) x' v (by rwa [PrimeFiltrationFamily.arithmeticAction_one_apply])
  obtain ⟨w, kw, hwInv⟩ := (S.C D).inv _ _ _ _ k
  obtain ⟨h, hSpec2⟩ := exists_adicLimit (l := l) ((S.C D).wf _ _ _ _ kw).2.2.2.1
  have hg : h * g = 1 := tendsto_nhds_unique ((hSpec2.mul T).of_congruent (u' := fun _ => 1) hwInv)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  have hGammaLimit : base3 (fun N => (γ N).1) (intToPadic l β.1 * g' * h) := ((base3.mul (u := fun _ => β.1) tendsto_const_nhds T').mul hSpec2).of_congruent fun N hPos13 =>
    LinearGroup.CoordinateAgreement.congr_iff_limMatrix_eq.2 (by
      have := LinearGroup.CoordinateAgreement.congr_iff_limMatrix_eq.1 (hwInv N hPos13)
      rw [map_mul, map_one, mul_eq_one_comm] at this
      rw [map_mul, ← LinearGroup.CoordinateAgreement.congr_iff_limMatrix_eq.1 (hBetaSpec N hPos13), Units.val_one, mul_one, LinearGroup.CoordinateAgreement.congr_iff_limMatrix_eq.1 (hComp10 N hPos13), map_mul, mul_assoc, this, mul_one])
  have fγ : ∀ k, intToPadic l (γ (l ^ k)).1 *ᵥ ratCastVec _ s = ratCastVec _ s := fun k => by
    conv_rhs => rw [← (c2 D U y _ (g1 _ (hIgnore (l := l) k)) t (g2 _ (hIgnore (l := l) k))).2 s s1, ← cast_mulVec_cast3]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have hLimitEq2 := tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hGammaLimit) (tendsto_const_nhds.congr fun k => (fγ k).symm)
  have hLimitEq := tendsto_nhds_unique ((((continuous_const.add (((continuous_id.matrix_map hCont).sub continuous_const).matrix_mul
    continuous_const)).matrix_det).tendsto _).comp hGammaLimit) (tendsto_const_nhds.congr fun k => (d1 _ (g1 _ (hIgnore (l := l) k)) (fγ k)).symm)
  have q : intToPadic l β.1 * g' * h * g = intToPadic l β.1 * g' := by rw [mul_assoc, hg, mul_one]
  have := congrArg (fun G : SquareMatrix D.n ℚ_[l] => (cut2 (π.map e) (G.map (e.comp P.j))).det) q
  rw [Matrix.map_mul, cutOut_mul i a, det_mul, show (cut2 (π.map e) ((intToPadic l β.1 * g' * h).map (e.comp P.j))).det = 1 from hLimitEq,
    Matrix.map_mul, cutOut_mul i a', det_mul, d1 β hBeta (by
    rw [← f', mulVec_mulVec, ← q, ← mulVec_mulVec, f, f']; exact hLimitEq2), one_mul, one_mul] at this
  have L := logLimit_det_cutOut n1 ((degree4 size2 P r.2).map hCont) i a
  rw [this] at L
  refine e.injective ?_
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← map_ad, ← map_ad, Matrix.map_mul, Matrix.map_mul]
  exact tendsto_nhds_unique L (logLimit_det_cutOut n1 ((degree4 size2 P r'.2).map hCont) i a')
theorem biquadratic_eval_difference_bounds (pl : CoordinateDenominatorBound) (powAct : GaloisTransportOfLieDomains) (lv : F.CanonicalHeights2) (minLie : F.MinimalLieDomainProperties) (c2 : F.hTwoLeC) (finiteness_branch_of_auxiliary_results : F.FieldEmbeddingTransfer) (m0 : LinearGroup.FrobeniusNorm) (sep : TorsionReductionRigidity) (idealUnit : FixingEndomorphismProperties)
    (a : BoundedRepresentation (S.C D) y σ g X) (a' : BoundedRepresentation (S.C D) x σ g' X') (t : D.IsMinimalLie U y) (m : x ∈ D.subspaceSlice U y) (lx : D.partner x ≤ D.partner y) (le : U ≤ D.partner y)
    (hTorus : LatticeModel.isAdmissibleTorusPoint D V x) (lt : D.lieCenter (D.partner y) ⊓ D.lieCenter (D.lieCenter (D.partner y)) ≤ V) (hStable10 : ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.lieCenter (D.lieCenter (D.partner y)) → (∀ s ∈ D.lieCenter (D.partner y) ⊓ D.lieCenter (D.lieCenter (D.partner y)), e ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ s = 0) → e ∈ U) :
    P.j ∘ X - P.j ∘ X' ∈ degreeBlock U := mem_rationalSpan_iff_forall_functional.2 fun φ => by
  obtain ⟨R, f, ω, r, f1, f2, hCombined3⟩ := exists_selfAdjoint_weight_projections sep idealUnit hTorus
  obtain ⟨b1, b2⟩ := hNormSmul size2 P t1 hAuxInput13 a t φ
  obtain ⟨first_index_card_le_two_pow_T, hPair9⟩ := hNormSmul size2 P t1 hAuxInput13 a' (((minLie D U y).2 t).1 x m) φ
  have e : φ ∘ (P.j ∘ X - P.j ∘ X') = φ ∘ P.j ∘ X - φ ∘ P.j ∘ X' := _root_.funext fun _ => map_sub φ _ _
  refine hStable10 _ (fun u p => by rw [e, mulVec_sub]; exact sub_mem (b1 u p) (first_index_card_le_two_pow_T u p)) (e ▸ sub_mem b2 (centralizer_antitone (centralizer_antitone lx) hPair9)) fun s p => ?_
  have q := cast_mem_complexSpan (lt p)
  have z : (P.j ∘ X - P.j ∘ X') ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ratCastVec ℂ s = 0 := by
    rw [killing_eq_trace_ad_mul, ← mul_one (ad D.L ℂ (ratCastVec ℂ s)), ← f1, ← sum_fiberwise_of_maps_to (g := (ω · (ratCastVec ℂ s))) fun b => mem_image_of_mem _,
      mul_sum, mul_sum, trace_sum]
    refine sum_eq_zero fun v _ => ?_
    obtain ⟨hCardLe, hSpec⟩ := hCombined3 _ (filter_subset (ω · (ratCastVec ℂ s) = v) R)
    rw [mul_sum, sum_congr rfl fun b n => ((f2 b (mem_filter.1 n).1).2.2.2 _ q).1.trans (congrArg (· • f b) (mem_filter.1 n).2), ← smul_sum,
      mul_smul_comm, trace_smul, ad_sub, sub_mul, trace_sub, trace_height_bound size2 P t1 hAuxInput13 pl powAct lv c2 finiteness_branch_of_auxiliary_results m0 a a' t m (centralizer_antitone le p.1) p.1
        (centralizer_antitone lx p.1) hCardLe fun Z n => hSpec Z fun b u c w o => ⟨_, q, fun e => o (mem_filter.2 ⟨w, e ▸ (mem_filter.1 u).2⟩), n⟩,
      sub_self, smul_zero]
  rw [show killingMatrix2 D.L ℂ = ratCastMatrix ℂ (killingMatrix2 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, cast_mulVec_cast3, dotProduct_comm] at z
  rw [← map_zero φ, ← z, dotProduct_comm]
  simp [dotProduct, ← Rat.smul_def]
omit t1 hAuxInput13 size2
theorem conditional_inputs_of_linear_hyp (pl : CoordinateDenominatorBound) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity) (c2 : F.hTwoLeC) (finiteness_branch_of_auxiliary_results : F.FieldEmbeddingTransfer) (m0 : LinearGroup.FrobeniusNorm) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds)
    (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) (sep : TorsionReductionRigidity) (idealUnit : FixingEndomorphismProperties) (fin : ThetaTorsionAndClosedSubgroupBounds) (hRelation3 : hasTranslationInvariantSize.unipotentGrowth) (ln : BoundedLocalDataPrimes) (S : Scheme2) : ladicLieAlgebraFromInputs S := by
  intro size2 powAct _ t1 hAuxInput13 en rc D y k l _ P h
  classical
  refine ⟨?_, adicSpan_isLieSub size2 P, fun k' a _ => adicSpan_eq_of_le size2 P a⟩
  obtain ⟨U, x, t, m, c, lx, le, l1, routing_lower_bound, hStable10⟩ := exists_special_point_flat overflow_le_bucket_capacity minLie frameworkInput exists_iterated_contraction h.1
  obtain ⟨k', h', -⟩ := (hRelation3 D (S.C D)).2 x c
  obtain ⟨H1, H2⟩ := specialPoint_conclusion size2 t1 zilber_pink_of_orthogonal_to_both fin hRelation3 exists_iterated_contraction en ln rc D x k' l P h' c
  obtain ⟨𝔱, hTorus, lt⟩ := exists_torus_containing c.1 (U := D.partner x ⊔ D.lieCenter (D.partner y) ⊓ D.lieCenter (D.lieCenter (D.partner y))) (realSpan_le_realSpan_iff.2 le_sup_left (admissible_minimal_subspace c.1).2.2)
    (sup_le_centralizer_sup (le_lieCenter_of_derivation_bot c.2) (inf_le_right.trans (centralizer_antitone inf_le_left)) (lx.trans (le_centralizer_symm inf_le_left)))
  obtain ⟨R, f, ω, r, f1, f2, hCombined3⟩ := exists_selfAdjoint_weight_projections sep idealUnit hTorus
  have hDiffMem : ∀ {σ g X g' X'}, BoundedRepresentation (S.C D) y σ g X → BoundedRepresentation (S.C D) x σ g' X' → P.j ∘ X - P.j ∘ X' ∈ degreeBlock U := fun a a' =>
    biquadratic_eval_difference_bounds size2 P t1 hAuxInput13 pl powAct lv minLie c2 finiteness_branch_of_auxiliary_results m0 sep idealUnit a a' t m lx le hTorus (le_sup_right.trans lt) hStable10
  have hLeDegreeBlock : projective_height_properties (S.C D) k y P ≤ degreeBlock (D.partner y) := both size2 P zilber_pink_of_orthogonal_to_both fin h h' fun σ g X g' X' a a' q =>
    sub_add_cancel (P.j ∘ X) (P.j ∘ X') ▸ add_mem (degreeBlock_mono3 le (hDiffMem a a')) (degreeBlock_mono3 lx (H1 q))
  refine ⟨hLeDegreeBlock, fun s n w η hw hz => ?_⟩
  have hBlockMono : degreeBlock (traceOrthogonalCenter y) ≤ degreeBlock 𝔱 := degreeBlock_mono3 ((le_inf inf_le_right (inf_le_left.trans (le_centralizer_symm le_rfl))).trans (le_sup_right.trans lt))
  have hBlockLe : degreeBlock (D.partner x) ≤ degreeBlock 𝔱 := degreeBlock_mono3 (le_sup_left.trans lt)
  obtain ⟨T, hTMem⟩ : ∃ T : Fin s → Finset ℂ, ∀ {i c}, c ∈ T i ↔ c ∈ R ∧ ∀ z ∈ degreeBlock (traceOrthogonalCenter y), ω c z = η i z := ⟨_, Finset.mem_filter⟩
  have p0 : ∀ i, ((∑ c ∈ T i, r c : ℕ) : ℂ) ≠ 0 := fun i => by
    obtain ⟨b, p, q⟩ := exists_ne_zero_of_sum_ne_zero (s := R) (f := (f · *ᵥ w i)) (by rw [← sum_mulVec, f1, one_mulVec]; exact (hw i).1)
    exact Nat.cast_ne_zero.2 (sum_pos (fun c u => (f2 c (hTMem.1 u).1).2.1) ⟨b, hTMem.2 ⟨p, fun z u => smul_left_injective ℂ q (by
      dsimp only
      rw [← smul_mulVec, ← ((f2 b p).2.2.2 z (hBlockMono u)).2, ← mulVec_mulVec, show ad D.L ℂ z *ᵥ _ = _ from (hw i).2 z u, mulVec_smul])⟩⟩).ne'
  obtain ⟨Λ, ev⟩ : ∃ Λ : Vec2 D.n ℂ →ₗ[ℂ] ℂ, ∀ t, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * (ad D.L ℂ t * ∑ c ∈ T i, f c).trace :=
    ⟨∑ i, (_ : ℂ) • traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (∑ c ∈ T i, f c) ∘ₗ adLinear D.L ℂ, fun t => LinearMap.sum_apply _ _ _⟩
  have e1 : ∀ t ∈ degreeBlock 𝔱, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * ∑ c ∈ T i, r c * ω c t := fun t p => (ev t).trans (sum_congr rfl fun i _ => by
    rw [mul_sum (T i) f, trace_sum]
    exact congrArg _ (sum_congr rfl fun c u => by
      rw [((f2 c (hTMem.1 u).1).2.2.2 t p).1, trace_smul, (f2 c (hTMem.1 u).1).2.2.1, smul_eq_mul, mul_comm]))
  have e2 : ∀ z ∈ degreeBlock (traceOrthogonalCenter y), Λ z = ∑ i, n i * η i z := fun z p => (e1 z (hBlockMono p)).trans (sum_congr rfl fun i _ => by
    rw [sum_congr rfl fun c u => congrArg ((r c : ℂ) * ·) ((hTMem.1 u).2 z p), ← sum_mul, ← Nat.cast_sum, ← mul_assoc, div_mul_cancel₀ _ (p0 i)])
  have hULe : U ≤ D.shiftDerivation (D.partner y) := ((minLie D U y).2 t).2.1.ge.trans (Submodule.span_mono fun _ ⟨a, p, b, q, e⟩ => ⟨a, le p, b, le q, e⟩)
  have hBlockLeKer : degreeBlock U ≤ LinearMap.ker Λ := span_le_of_real_mem fun a p => Submodule.span_le (p := (Submodule.restrictScalars ℚ (LinearMap.ker Λ)).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _)).2 (by
    rintro _ ⟨a, -, b, q, rfl⟩
    refine (ev (ratCastVec ℂ _)).trans (sum_eq_zero fun i _ => ?_)
    rw [← cast_mulVec_cast3, ratCastMatrix, map_ad, ad_bracket_eq_commutator, sub_mul, trace_sub, mul_assoc _ (ad D.L ℂ (ratCastVec ℂ b)), ← ((hCombined3 _ fun _ u => (hTMem.1 u).1).2 _ fun c u c' u' o => ?_).eq,
      ← mul_assoc, trace_mul_comm, ← mul_assoc, sub_self, mul_zero]
    obtain ⟨z, v, e⟩ : ∃ z ∈ degreeBlock (traceOrthogonalCenter y), ω c' z ≠ η i z := by_contra fun e => o (hTMem.2 ⟨u', fun z v => by_contra fun n => e ⟨z, v, n⟩⟩)
    exact ⟨z, hBlockMono v, fun e' => e (e' ▸ (hTMem.1 u).2 z v), commute_ad_of_ad_mulVec_eq_zero (ad_mulVec_eq_zero_of_le_centralizer inf_le_right (cast_mem_complexSpan q) v)⟩) (hULe p)
  choose v hWitness using fun c : R => not_forall.1 (mt Matrix.ext_iff_mulVec.2 (f2 c c.2).1)
  have hSumEq : ∀ t ∈ degreeBlock (D.partner x), (∑ j : Σ i, T i, (((n j.1 / (∑ c ∈ T j.1, r c : ℕ)) * r j.2 : ℚ) : ℂ) • ω j.2) t = Λ t := fun t p => by
    rw [e1 t (hBlockLe p), LinearMap.sum_apply, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_coe_sort (T i)]
    exact sum_congr rfl fun c _ => by simp [mul_assoc]
  have := H2 (Σ i, T i) _ (fun j => f j.2 *ᵥ v ⟨j.2, (hTMem.1 j.2.2).1⟩) (fun j => ω j.2) (fun j _ => ⟨fun z =>
      hWitness ⟨j.2, _⟩ (z.trans (zero_mulVec _).symm), fun z p => by
      rw [mulVec_mulVec, ((f2 _ (hTMem.1 j.2.2).1).2.2.2 z (hBlockLe p)).1, smul_mulVec]⟩)
    (fun a p => (hSumEq a (H1 p)).trans (both size2 P zilber_pink_of_orthogonal_to_both fin h' h (W := LinearMap.ker Λ) (fun σ g' X' g X a' a q => by
      obtain ⟨z, p1, u, p2, e⟩ := Submodule.mem_sup.1 (degreeBlock_sup (degreeBlock_mono3 routing_lower_bound (hLeDegreeBlock q)))
      refine sub_sub_cancel (P.j ∘ X) (P.j ∘ X') ▸ sub_mem (e ▸ add_mem ((e2 z p1).trans (hz z ⟨p1, ?_⟩)) (hBlockLeKer p2)) (hBlockLeKer (hDiffMem a a'))
      exact eq_sub_of_add_eq e ▸ sub_mem (Submodule.mem_sup_left q) (Submodule.mem_sup_right (degreeBlock_mono3 hULe p2))) p))
  exact fun z p => (e2 z p).symm.trans (sup_le hBlockLeKer (fun t q => (hSumEq t q).symm.trans (this q)) (degreeBlock_sup (degreeBlock_mono3 (inf_le_left.trans l1) p)))
theorem conditional_inputs_of_aux_inputs (pl : CoordinateDenominatorBound) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity) (c2 : F.hTwoLeC) (finiteness_branch_of_auxiliary_results : F.FieldEmbeddingTransfer) (hCombined3 : LinearGroup.IntegralScalingHeightBound) (m0 : LinearGroup.FrobeniusNorm) (k : LinearGroup.K)
    (height_bound_of_offdiag : LinearGroup.MinimalLieDomainGaloisTransport) (productCompatibility_holds : LinearGroup.ProductCompatibility3) (pc : LinearGroup.hasSizeBound) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) (sep : TorsionReductionRigidity) (idealUnit : FixingEndomorphismProperties) (fin : ThetaTorsionAndClosedSubgroupBounds) (hRelation3 : hasTranslationInvariantSize.unipotentGrowth) (S : Scheme2) :
    ladicLieAlgebraFromInputs S := conditional_inputs_of_linear_hyp pl lv overflow_le_bucket_capacity minLie frameworkInput c2 finiteness_branch_of_auxiliary_results m0 zilber_pink_of_orthogonal_to_both exists_iterated_contraction sep idealUnit fin hRelation3 (main_theorem8 hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag productCompatibility_holds pc) S

end PureShimura2.BinaryPolynomial2.EffectivePrimeBound
