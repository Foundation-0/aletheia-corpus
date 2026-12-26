/- Reading edition
Shows that rational dual functionals detect equality of vectors, extends ad-intertwining
identities along ring maps, and defines a compatibility hypothesis and a Zilber–Pink style
transfer predicate derived from auxiliary inputs.
-/

import P.PureShimura.C.ComplexifiedCentralizersAndWeights
import P.PureShimura.C.CongruenceReductionAndTraceArguments

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.EffectivePrimeBound
open Matrix Finset PureShimura2.hasTranslationInvariantSize PureShimura2.L PureShimura2.BinaryPolynomial2.A Complex
open LinearGroup (UniformPowerComparison shiftedVertexProduct prob)
section
variable {n m : ℕ} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {L : LieLattice2 n} {L' : LieLattice2 m}
theorem ext_of_rational_functionals {a b : Vec2 n R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b :=
  sub_eq_zero.1 (eq_zero_of_dual fun φ => _root_.funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem comp_zero_vec (φ : R →ₗ[ℚ] ℚ) : φ ∘ (0 : Vec2 n R) = 0 := _root_.funext fun _ => map_zero φ
theorem ad_intertwine_map2 (τ : R →+* R') {α : Matrix (Fin m) (Fin n) ℚ} {t t'} (h : ad L' R t' * ratCastMatrix R α = ratCastMatrix R α * ad L R t) :
    ad L' R' (τ ∘ t') * ratCastMatrix R' α = ratCastMatrix R' α * ad L R' (τ ∘ t) := by
  rw [← map_ad, ← map_ad, ← show (ratCastMatrix R α).map τ = ratCastMatrix R' α from Matrix.ext fun _ _ => map_ratCast τ _, ← Matrix.map_mul, h, Matrix.map_mul]
end
def BoundedLocalDataPrimes : Prop := ∀ (D D' : Datum2) (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData) σ U α y y' (l : ℕ) [Fact l.Prime] (g : SquareMatrix D.n ℚ_[l]) (g' : SquareMatrix D'.n ℚ_[l]),
  UniformPowerComparison D D' U α y y' → HasTaggedLimit C y σ g → HasTaggedLimit C' y' σ g' → ∀ a ∈ toFamily2 l U, g *ᵥ a ∈ toFamily2 l U ∧ g' *ᵥ ratCastMatrix _ α *ᵥ a = ratCastMatrix _ α *ᵥ g *ᵥ a
theorem main_theorem8 (hCombined3 : LinearGroup.IntegralScalingHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (m0 : LinearGroup.FrobeniusNorm) (k : LinearGroup.K) (height_bound_of_offdiag : LinearGroup.MinimalLieDomainGaloisTransport) (productCompatibility_holds : LinearGroup.ProductCompatibility3) (pc : LinearGroup.hasSizeBound) : BoundedLocalDataPrimes := by
  rintro D D' C C' σ U α y y' l _ g g' hgRel ⟨u, m, t⟩ ⟨u', m', t'⟩ a h
  obtain ⟨E, e, P, hNormalized, hGram, co⟩ := pc D D' C C'
  obtain ⟨G, hGSpec⟩ := (productCompatibility_holds D D' E e hNormalized).1 U α
  have c := LinearGroup.CoordinateAgreement.integer_steps_of_galois_flat hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag co ((hGram σ _ _ fun N => shiftedVertexProduct e (u N) (u' N)).2 ⟨_, _, _, _, _, _, m, m', rfl, rfl,
    fun _ _ _ _ => by simp⟩) ((((productCompatibility_holds D D' E e hNormalized).2.2 _ _ G hGSpec).2.2 _ _).2 hgRel)
  have T : base3 (fun N => shiftedVertexProduct e (u N) (u' N)) (shiftedVertexProduct e g g') := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
    · simpa [shiftedVertexProduct] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j
    · simp [shiftedVertexProduct]
    · simp [shiftedVertexProduct]
    · simpa [shiftedVertexProduct] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t' i) j
  have pp : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) a a', φ ∘ prob e a a' = prob e (φ ∘ a) (φ ∘ a') := fun φ a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [prob]
  have bp : ∀ a a', shiftedVertexProduct e g g' *ᵥ prob e a a' = prob e (g *ᵥ a) (g' *ᵥ a') := fun a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [shiftedVertexProduct, prob, mulVec, dotProduct, ← e.sum_comp]
  have q : ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ (g *ᵥ a) ∈ U ∧ φ ∘ (g' *ᵥ ratCastMatrix _ α *ᵥ a) = α *ᵥ (φ ∘ (g *ᵥ a)) := fun φ => by
    obtain ⟨x, hx, z⟩ := (hGSpec _).1 (mem_span_iff_functionals.1 (T.isActiveSlot c (prob e a (ratCastMatrix _ α *ᵥ a)) (mem_span_iff_functionals.2 fun φ =>
      (hGSpec _).2 ⟨_, mem_span_iff_functionals.1 h φ, by rw [pp, dual_comp_mulVec]⟩)) φ)
    rw [bp, pp] at z
    obtain ⟨rfl, z⟩ := Sum.elim_eq_iff.1 (e.symm.surjective.injective_comp_right z)
    exact ⟨hx, z⟩
  exact ⟨mem_span_iff_functionals.2 fun φ => (q φ).1, ext_of_rational_functionals fun φ => (q φ).2.trans (dual_comp_mulVec φ α _).symm⟩
def SpecialHeightProperty (S : Scheme2) : Prop := ForAllPrimes S fun D x k _ _ P => D.IsSpecialPoint x → upperHalf x (projective_height_properties (S.C D) k x P)
theorem specialPoint_conclusion (size2 : LogarithmExistence) (t1 : StabilizerFixesCentralizerModLevel) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (fin : ThetaTorsionAndClosedSubgroupBounds) (hRelation3 : hasTranslationInvariantSize.unipotentGrowth) (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) (en : Top.boundedAffineSubspaceLift) (ln : BoundedLocalDataPrimes) {S : Scheme2}
    (rc : factorial_power_intertwined_mod_subgroup S) : SpecialHeightProperty S := by
  intro D x k l _ P h c
  classical
  obtain ⟨D', α, z, U₀, hU0Spec, ⟨-, E, p, pa, -⟩, -⟩ := en D
  obtain ⟨⟨U, hIsCompl, hMemIff, hU⟩, s1⟩ := exists_iterated_contraction D
  have X := c.1
  have X' := hU0Spec.mem x X
  have e0 : ad D'.L ℝ (realMatrix α *ᵥ x + z) * ratCastMatrix ℝ α = ratCastMatrix ℝ α * ad D.L ℝ x := by
    rw [ad_add, Matrix.add_mul, show ad D'.L ℝ z * ratCastMatrix ℝ α = 0 from hU0Spec.lieCenter.1, add_zero, intertwine_ad_cast hU0Spec.lie]; rfl
  have lie : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by
    rw [mulVec_mulVec, hU0Spec.lie, ← mulVec_mulVec]
  obtain ⟨𝔱, mt, -⟩ := exists_torus_containing X (admissible_minimal_subspace X).2.2 (le_lieCenter_of_derivation_bot c.2)
  obtain ⟨hMt, mt', -⟩ := exists_torus_containing X' (U := D'.partner z ⊔ (D.partner x).map α.mulVecLin) (by
    rw [realSpan_sup, map_real_span_mem, add_comm]
    exact Submodule.add_mem_sup (mem_realSpan_sInf_iff.2 fun _ h => h.2) ⟨x, (admissible_minimal_subspace X).2.2, rfl⟩) (sup_le_centralizer_sup (le_lieCenter_of_derivation_bot hU0Spec.lieCenter.2) (by
      rintro _ ⟨a, p, rfl⟩
      refine mem_centralizer_iff2.2 ?_
      rintro _ ⟨b, q, rfl⟩
      exact (lie b a).symm.trans (by rw [mem_centralizer_iff2.1 (le_lieCenter_of_derivation_bot c.2 p) b q, mulVec_zero])) (sInf_le ⟨lieCenter_sub, mem_real_span_iff_rho_add_central.2 fun φ => mem_centralizer_iff2.2 (by
        rintro _ ⟨a, -, rfl⟩
        rw [ad_mul_vec_antisymm, ← functional_comp_ad_mulVec, mulVecLin_apply, ← realMatrix_mulVec_cast, mulVec_mulVec, hU0Spec.lieCenter.1, zero_mulVec, comp_zero_vec, neg_zero])⟩))
  generalize realMatrix α *ᵥ x + z = x' at X' e0 mt'
  have e1 : ∀ a, ad D'.L ℝ x' *ᵥ countable_algebraicClosure_rat (α *ᵥ a) = realMatrix α *ᵥ ad D.L ℝ x *ᵥ countable_algebraicClosure_rat a := fun a => by
    rw [← realMatrix_mulVec_cast, mulVec_mulVec, mulVec_mulVec]; exact congrArg (· *ᵥ _) e0
  obtain ⟨k', h', -⟩ := (hRelation3 D' (S.C D')).2 _ (isSpecialPoint_of_minimal mt')
  obtain ⟨H1, H2⟩ := weightCondition_of_special (isSpecialPoint_of_minimal mt') (rc D' _ k' l P h' ⟨E, p, pa⟩ (isSpecialPoint_of_minimal mt'))
  have cm : D.lieCenter U ≤ D.lieCenter (D.partner x) := fun a p => ((s1 x X).1 a).2 ((hMemIff a).1 p x X)
  have hDecomp : ∀ a, ∃ u ∈ U, ∃ c ∈ D.lieCenter U, u + c = a := fun a => Submodule.mem_sup.1 (hIsCompl.sup_eq_top.ge trivial)
  have hAdConj : ∀ σ : IsIntegralAutomorph, ad D'.L ℂ (σ ∘ (I • permutationTags x')) * ratCastMatrix ℂ α = ratCastMatrix ℂ α * ad D.L ℂ (σ ∘ (I • permutationTags x)) := fun σ => ad_intertwine_map2 (σ : ℂ →+* ℂ) (by
    rw [ad_smul, ad_smul, Matrix.smul_mul, Matrix.mul_smul]; exact congrArg _ (ad_intertwine_map2 ofRealHom e0))
  have up : ∀ t' ∈ degreeBlock (D'.partner x'), ∃ t ∈ degreeBlock (D.partner x), ad D'.L ℂ t' * ratCastMatrix ℂ α = ratCastMatrix ℂ α * ad D.L ℂ t := fun t' q => by
    rw [relation_consequence_of_bounds mt'] at q
    induction q using Submodule.span_induction with
    | mem _ h => obtain ⟨σ, rfl⟩ := h; exact ⟨_, relation_consequence_of_bounds mt ▸ Submodule.subset_span ⟨σ, rfl⟩, hAdConj σ⟩
    | zero => exact ⟨0, zero_mem _, by simp [ad_zero]⟩
    | add _ _ _ _ p q =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, hbMem, hbMulEq⟩ := q
      exact ⟨a + b, add_mem a1 hbMem, by rw [ad_add, ad_add, Matrix.add_mul, Matrix.mul_add, a2, hbMulEq]⟩
    | smul r _ _ p =>
      obtain ⟨a, a1, a2⟩ := p
      exact ⟨r • a, Submodule.smul_mem _ r a1, by rw [ad_smul, ad_smul, Matrix.smul_mul, Matrix.mul_smul, a2]⟩
  have hKerSub : ∀ w, ratCastMatrix ℂ α *ᵥ w = 0 → w ∈ degreeBlock (D.lieCenter U) := fun w q => mem_rationalSpan_iff_forall_functional.2 fun φ => (hMemIff _).2 (hU0Spec.ker _ (by rw [← dual_comp_mulVec, q, comp_zero_vec]))
  have r1 : ∀ {σ g Y g' Y'}, BoundedRepresentation (S.C D) x σ g Y → BoundedRepresentation (S.C D') x' σ g' Y' → ad D'.L ℂ (P.j ∘ Y') * ratCastMatrix ℂ α = ratCastMatrix ℂ α * ad D.L ℂ (P.j ∘ Y) ∧
      P.j ∘ Y ∈ degreeBlock (D.lieCenter (D.lieCenter U)) := fun {σ g Y g' Y'} r r' => by
    have hAdKills : ∀ a ∈ D.lieCenter U, ad D.L _ Y *ᵥ ratCastVec _ a = 0 := fun a p => (degree4 size2 P r.2).mulVec_eq_zero_of_fixed (r.1.perm_apply_eq_of_fixes_torsion t1 a (cm p))
    refine ⟨ad_intertwine_map2 P.j (matrix_ext_of_mulVec fun a => ?_), comp_mem_complexSpan _ (mem_span_iff_functionals.2 fun φ => mem_centralizer_iff2.2 fun a p => by
      rw [ad_mul_vec_antisymm, ← dual_comp_ad_mulVec_cast, hAdKills a p, comp_zero_vec, neg_zero])⟩
    obtain ⟨u, p, c, q, rfl⟩ := hDecomp a
    rw [← mulVec_mulVec, ← mulVec_mulVec, castVec_add, mulVec_add, mulVec_add, mulVec_add, hAdKills c q, add_zero, cast_mulVec_cast3 α c,
      (degree4 size2 P r'.2).mulVec_eq_zero_of_fixed (r'.1.perm_apply_eq_of_fixes_torsion t1 _ ((((exists_iterated_contraction D').2 x' X').1 _).2 ((e1 c).trans (by rw [(hMemIff c).1 q x X, mulVec_zero])))), add_zero]
    exact ((degree4 size2 P r.2).int (degree4 size2 P r'.2) (ln D D' _ _ σ U α x x' l g g' ⟨(hU x X).1, X', fun a _ => ⟨fun b _ => lie a b, e1 a⟩⟩ r.1 r'.1)
      (Submodule.subset_span ⟨u, p, rfl⟩)).2
  have hLeSpan : projective_height_properties (S.C D) k x P ≤ degreeBlock (D.partner x) := both size2 P zilber_pink_of_orthogonal_to_both fin h h' fun σ g Y g' Y' r r' q => by
    obtain ⟨t, a, b⟩ := up _ (H1 q)
    obtain ⟨b', d⟩ := r1 r r'
    refine sub_eq_zero.1 (eq_zero_of_dual (v := P.j ∘ Y - t) fun φ => eq_zero_of_ad_eq_zero (L := D.L) D.mem (Matrix.ext_iff_mulVec.2 fun w => ?_)) ▸ a
    obtain ⟨u, p, c, q, rfl⟩ := hDecomp w
    have n := mem_rationalSpan_iff_forall_functional.1 (hKerSub (ad D.L ℂ (P.j ∘ Y - t) *ᵥ ratCastVec ℂ u) (by
      rw [mulVec_mulVec, ad_sub, Matrix.mul_sub, ← b, b', sub_self, zero_mulVec])) φ
    rw [dual_comp_ad_mulVec_cast] at n
    rw [mulVec_add, ad_mul_vec_antisymm _ c, mem_centralizer_iff2.1 (mem_rationalSpan_iff_forall_functional.1 (sub_mem d (degreeBlock_mono3 (le_centralizer_symm cm) a)) φ) c q, neg_zero, add_zero, zero_mulVec]
    refine Submodule.disjoint_def.1 hIsCompl.disjoint _ ?_ n
    obtain ⟨u', p', c', q', e⟩ := hDecomp (φ ∘ (P.j ∘ Y - t))
    rw [← e, ad_add, add_mulVec, ad_mul_vec_antisymm c', mem_centralizer_iff2.1 q' u p, neg_zero, add_zero]
    exact (hU x X).1.1.2.1 _ p' _ p
  refine ⟨hLeSpan, fun ι _ m w ω a b => ?_⟩
  choose ω' hω using fun i => exists_eigenvalue_functional (L := D'.L) (ratCastMatrix ℂ α *ᵥ w i)
  have v1 : ∀ i, m i ≠ 0 → ∀ t ∈ degreeBlock (D.partner x), ∀ t', ad D'.L ℂ t' * ratCastMatrix ℂ α = ratCastMatrix ℂ α * ad D.L ℂ t →
      ad D'.L ℂ t' *ᵥ ratCastMatrix ℂ α *ᵥ w i = ω i t • ratCastMatrix ℂ α *ᵥ w i := fun i n t p t' e => by
    rw [mulVec_mulVec, e, ← mulVec_mulVec, (a i n).2 t p, mulVec_smul]
  have key : ∀ t ∈ degreeBlock (D.partner x), ∀ t', ad D'.L ℂ t' * ratCastMatrix ℂ α = ratCastMatrix ℂ α * ad D.L ℂ t →
      (∑ i, ((if ratCastMatrix ℂ α *ᵥ w i = 0 then 0 else m i : ℚ) : ℂ) • ω' i) t' = (∑ i, (m i : ℂ) • ω i) t := fun t p t' e => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases n : m i = 0
    · simp [n]
    split_ifs with s
    · simp [(smul_eq_zero.1 (((a i n).2 t p).symm.trans (ad_mulVec_eq_zero_of_le_centralizer cm p (hKerSub _ s)))).resolve_right (a i n).1]
    · simp [hω i s t' _ (v1 i n t p t' e)]
  have := H2 ι _ _ ω' (fun i n => by
    have n := ite_ne_left_iff.1 n
    refine ⟨n.1, fun t' q => ?_⟩
    obtain ⟨t, p, e⟩ := up t' q
    rw [hω i n.1 t' _ (v1 i n.2.symm t p t' e), v1 i n.2.symm t p t' e])
    (both size2 P zilber_pink_of_orthogonal_to_both fin h' h fun σ g' Y' g Y r' r q => (key _ (hLeSpan q) _ (r1 r r').1).trans (b q))
  refine (relation_consequence_of_bounds mt).trans_le (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => ?_))
  exact (key _ (relation_consequence_of_bounds mt ▸ Submodule.subset_span ⟨σ, rfl⟩) _ (hAdConj σ)).symm.trans (this (relation_consequence_of_bounds mt' ▸ Submodule.subset_span ⟨σ, rfl⟩))

end PureShimura2.BinaryPolynomial2.EffectivePrimeBound
