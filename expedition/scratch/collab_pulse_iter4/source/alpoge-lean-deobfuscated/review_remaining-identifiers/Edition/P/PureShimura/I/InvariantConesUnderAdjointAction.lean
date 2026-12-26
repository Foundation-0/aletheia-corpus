/- Reading edition
Shows that ambient cones spanned by a rational subspace are stable under the adjoint
action when the subspace is a subalgebra, and that invariant subspaces are preserved by
matrix powers.
-/

import P.PureShimura.A.AdelicDenominatorBoundsAndGrowth

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Datum2 PureShimura2.L
variable {D : Datum2} {p : ℕ} {U : RationalSubspace D.n}
theorem mem_adelicCone_of_local {v : Vec2 D.n (HasBoundedProjectiveCoords p)} (h : ∀ q : PrimesAwayFromP p, (fun i => v i q) ∈ baseChangeSpan ℚ_[q.1.1] U) : v ∈ padicSpan p U := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
  have k : ∀ x, LinearMap.toMatrix' (U.subtype ∘ₗ f) *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  generalize LinearMap.toMatrix' (U.subtype ∘ₗ f) = π at k
  have e : auxWidth p π *ᵥ v = v := funext fun i => funext fun q => by
    have := mulVec_mem_of_span (W := ⊥) (π.map Rat.cast - 1) (fun x m => by
      rw [sub_mulVec, ratCast_mulVec2, one_mulVec, k, show f x = ⟨x, m⟩ from LinearMap.congr_fun hf ⟨x, m⟩, sub_self]
      exact zero_mem _) _ (h q)
    rw [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact congrFun ((eval_mulVec q (auxWidth p π) v).trans this) i
  rw [← e, show auxWidth p π *ᵥ v = ∑ j, v j • alpha_coroot p (π *ᵥ Pi.single j 1) from funext fun i => by
    simp only [mulVec_single_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (dotProduct_comm _ _).trans rfl]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Set.mem_of_eq_of_mem (k _) (f _).2, rfl⟩)
theorem ad_mem_cone_of_subalgebra {F : Type} [Field F] [CharZero F] (h : D.Sub U) {x : Vec2 D.n F} (m : x ∈ baseChangeSpan F U) : ∀ y ∈ baseChangeSpan F U, ad D.L F x *ᵥ y ∈ baseChangeSpan F U :=
  mulVec_mem_of_span _ fun y u => ad_mul_vec_antisymm (L := D.L) x _ ▸ neg_mem (mulVec_mem_of_span _ (fun z v => by rw [ad_ratCast2, ratCast_mulVec2]; exact ratCast_mem_ambientCone (h y u z v)) x m)
theorem pow_mulVec_mem_of_invariant2 {n : ℕ} {F : Type} [Field F] {A : SquareMatrix n F} {W : Submodule F (Vec2 n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (k : ℕ) :
    ∀ x ∈ W, A ^ k *ᵥ x ∈ W := invariant_of_adjoin h (pow_mem (Algebra.self_mem_adjoin_singleton F A) k)
theorem hTLeL (grp : compatibleLevelsExist) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (wr : TorusFixesAndRegularElement) (hEigen18 : TorusCentralizerInAdjoin) (inverseTransport_of_fixing : InverseTransportPreservesSpan) (keep : TransportPreservesAdmissible) (hStabFix : StabilizerFixesCentralizerModLevel) (hSize22 : hasTranslationInvariantSize.FixingEndomorphismProperties) : TorusFixingProperty :=
    fun D C g hG => by
  obtain ⟨c1, -, grp⟩ := grp D C g hG
  obtain ⟨c2, -, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g hG
  refine ⟨c1 + c2 + 3, by omega, fun p hp e eg hc r₀ U t y u γ θ N a 𝔱 x δ f pr h2 ne gen mk hInducedPair cg hMulEqZero hException haAux mt tγ hIsometryId hDeltaRoot hDeltaEq
    ⟨m, θ', m0, hSupported7, hRewrite⟩ => ?_⟩
  obtain ⟨hGrpFirst, G2, -, hGrpLift, -⟩ := grp p e eg (by omega)
  obtain ⟨hAuxFirst, hAuxGens⟩ := inner_frame_apply_eq_matrix_sum p e eg (by omega)
  have h3 : 3 < p := by omega
  have I := (hGrpFirst e.hImageMem4 (.inl (.inr rfl))).2
  have hGenProp := fun g (m : g ∈ LinearGroup D p) => (hAuxGens g m).1
  obtain ⟨γ', hGammaSpec, l'⟩ := hGrpLift _ _ _ mk
  obtain rfl : γ = γ' := eq_of_congruent_all_levels hp.out h3 fun M l => congruentMod_iff_entry_bounds.2 fun q =>
    (congruentMod_iff_entry_bounds.1 (hInducedPair M l.1 l.2.2) q).symm.trans (congruentMod_iff_entry_bounds.1 (l' M l.1 l.2.2) q)
  have hGenAux := commute_of_mem_realSpan gen.1.2.2 fun a h => ad_mulVec_comm_zero (gen.2.2.1 a h)
  have hCommute : Commute γ (auxWidth p θ) := commute_of_fixes_offset hException.2.1 (hGenProp _ hGammaSpec.1) (limit_fixes_of_congruence hp.out h3 hInducedPair (hStabFix D C _ y u mk t hGenAux))
  have r := K.gen_mul_inv h3 haAux.1
  have l := K.gen_inv_mul h3 haAux.1
  have hAUnit := (K.levelSet_inv_mem h3 haAux).1
  let φ := powAct r l
  have hPhiInj : Function.Injective φ := fun z z' h => ((hGenProp a haAux.1).1.mul_left_cancel ((hGenProp _ hAUnit).1.mul_right_cancel h))
  have ta : ∀ g, FixesCombinedOffsets a 𝔱 g ↔ ∀ q, ∀ z ∈ 𝔱, localMatrixProj q (φ g) *ᵥ ratVecCast _ z = ratVecCast _ z := fun g =>
    ⟨fun h q z m => mulVec_adelicEmbed_eq_iff.1 ((mulVec_mulVec _ _ _).symm.trans (h z m)) q,
      fun h z m => (mulVec_mulVec _ _ _).trans (mulVec_adelicEmbed_eq_iff.2 fun q => h q z m)⟩
  have hPhiEval : ∀ α g, auxWidth p α * a = a * g → φ g = auxWidth p α := fun α g h => (congrArg (· * a⁻¹) h.symm).trans (by
    rw [mul_assoc, r, mul_one])
  have hPhiMem : ∀ g ∈ LinearGroup D p, φ g ∈ LinearGroup D p := fun g m => K.gen_mul_mem (K.gen_mul_mem haAux.1 m) hAUnit
  have φv : ∀ q g v, localMatrixProj q g *ᵥ localMatrixProj q a⁻¹ *ᵥ v = localMatrixProj q a⁻¹ *ᵥ localMatrixProj q (φ g) *ᵥ v := fun q g v => by
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, show φ g = a * g * a⁻¹ from rfl, ← mul_assoc, ← mul_assoc, l, one_mul]
  have lv : ∀ q v, localMatrixProj q a⁻¹ *ᵥ localMatrixProj q a *ᵥ v = v := fun q v => by rw [mulVec_mulVec, ← map_mul, l, map_one, one_mulVec]
  obtain ⟨q₀, rfl⟩ : ∃ q₀ : PrimesAwayFromP p, q₀.1.1 = r₀ := ⟨⟨⟨r₀, pr⟩, ne⟩, rfl⟩
  obtain ⟨i, -, hi⟩ := hException.pair2 hSize22 gen.1.1 hGenAux m0 (A := localMatrixProj q₀ γ ^ f) ((hCommute.map (localMatrixProj q₀)).pow_left f)
  have hProdRoot := hDeltaRoot.mul (hSupported7.pow i)
  have hPhiPow : φ (γ ^ f * auxWidth p θ ^ (m * i)) = auxWidth p (δ * θ' ^ i) := by
    rw [map_mul, pow_mul, map_pow φ _ i, hPhiEval _ _ hDeltaEq, hPhiEval _ _ hRewrite, adelic_map_mul, adelic_map_pow]
  generalize δ * θ' ^ i = ρ at hProdRoot hPhiPow
  have fx : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → ad D.L _ (ratVecCast _ (matrixCentralizer t)) *ᵥ localMatrixProj q₀ a⁻¹ *ᵥ ratVecCast _ z = 0 ∧
      localMatrixProj q₀ γ *ᵥ localMatrixProj q₀ a⁻¹ *ᵥ ratVecCast _ z = localMatrixProj q₀ a⁻¹ *ᵥ ratVecCast _ z := fun k hK6 z h => (hi k hK6 _ (by
    have := φv q₀ ((γ ^ f * auxWidth p θ ^ (m * i)) ^ k) (ratVecCast _ z)
    rw [map_pow φ, hPhiPow, ← adelic_map_pow ρ, mulVec_adelicEmbed_eq_iff.1 ((adelic_map_mulVec _ z).trans (congrArg _ h)) q₀, map_pow, map_mul, map_pow, map_pow] at this
    exact this)).imp_right fun w => fixed_of_pow_fixed h2 (mul_pos hIsometryId hK6) (localImage_sub_one_bounded hInducedPair q₀ cg) (by rwa [pow_mul])
  have reg : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → z ∈ 𝔱 := fun k hK6 z h => (mt.2 z).2 fun w v => by
    have s := fx k hK6 w ((hProdRoot.pow k).2.2 w v)
    have := limit_component_fixes q₀ hInducedPair hMulEqZero s.1 (fx k hK6 z h).1 s.2 (fx k hK6 z h).2
    rw [← harm.monoElt (isAutomorphism_component (hGenProp _ hAUnit) q₀).2, ad_ratCast2, ratCast_mulVec2, ← mulVec_zero (localMatrixProj q₀ a⁻¹), ← ratCast_zero] at this
    exact ratCast_injective (mulVec_injective_of_isUnit (isAutomorphism_component (hGenProp _ hAUnit) q₀).1 this)
  obtain ⟨t₀, m₀, hEigen18⟩ := hEigen18 D 𝔱 x mt
  have hTorusFix := fun g (m : g ∈ LinearGroup D p) (h : FixesCombinedOffsets a 𝔱 g) q => hEigen18 _ _ (isAutomorphism_component (hGenProp _ (hPhiMem g m)) q) ((ta g).1 h q)
  have cm : ∀ g ∈ LinearGroup D p, ∀ g' ∈ LinearGroup D p, FixesCombinedOffsets a 𝔱 g → FixesCombinedOffsets a 𝔱 g' → g * g' = g' * g := fun g m g' m' h h' => hPhiInj (matrix_ext_of_local fun q => by
    rw [map_mul, map_mul, map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (hTorusFix g' m' h' q)
      (Algebra.commute_of_mem_adjoin_singleton_of_commute (hTorusFix g m h q) (Commute.refl _)).symm)
  have hFixVec : ∀ g ∈ LinearGroup D p, FixesCombinedOffsets a 𝔱 g → g *ᵥ alpha_coroot p (matrixCentralizer t) = alpha_coroot p (matrixCentralizer t) := fun g m h => mulVec_adelicEmbed_eq_iff.2 fun q =>
    hException.perm_apply_eq_of_fixes_torsion (isAutomorphism_component (hGenProp g m) q) m0 (by
      have := congrArg (localMatrixProj q) (cm g m _ (pow_mem_auxiliarySet (K.mem_gen_of_admissible hException.1) _) h ((ta _).2 fun q z v => by
        rw [hPhiEval _ _ hRewrite]; exact (ratCast_mulVec2 _ z).trans (congrArg _ (hSupported7.2.2 z v))))
      rwa [map_mul, map_mul, map_pow] at this)
  have hConjMem : ∀ q, ∀ z ∈ 𝔱, localMatrixProj q a⁻¹ *ᵥ ratVecCast _ z ∈ baseChangeSpan _ U := fun q z v => by
    rw [← inv_eq_right_inv (A := localMatrixProj q a) (B := localMatrixProj q a⁻¹) (by rw [← map_mul, r, map_one])]
    refine inverseTransport_of_fixing D U y 𝔱 x ρ gen.1 gen.2.2.2.2 mt hProdRoot reg _ _ (localMatrixProj q (γ ^ f * auxWidth p θ ^ (m * i))) (isAutomorphism_component (hGenProp a haAux.1) q) ?_
      (fun z v => ?_) z v
    · rw [← map_mul, show ρ.map Rat.cast = localMatrixProj q (auxWidth p ρ) from rfl, ← map_mul, ← hPhiPow, show φ _ = a * _ * a⁻¹ from rfl, mul_assoc, l,
        mul_one]
    · rw [map_mul, map_pow, map_pow, ← mulVec_mulVec, pow_mulVec_fixed (show localMatrixProj q (auxWidth p θ) *ᵥ ratVecCast _ z = ratVecCast _ z from (ratCast_mulVec2 θ z).trans
        (congrArg _ (pow_one θ ▸ ((hException.2.2 1 one_pos).2 z).2 (gen.2.2.1 z v))))]
      exact pow_mulVec_mem_of_invariant2 (limit_preserves_ambientCone (keep D C _ y u U mk gen.1) hInducedPair q) f _ (ratCast_mem_ambientCone v)
  refine ⟨⟨haAux, ⟨x, mt⟩, fun g n => ⟨⟨fun h => (ta g).2 fun q => (wr D 𝔱 x mt).1 ρ hProdRoot reg _ _
    (hAuxFirst _ ((I _ ((I _ (mem_good_of_mem_levelSet haAux)).2.2 g n)).2.2 _ (mem_good_of_mem_levelSet (K.levelSet_inv_mem h3 haAux))) q) ?_, fun h => ⟨cm g (G2 n) γ hGammaSpec.1 h tγ,
      commute_of_fixes_offset hException.2.1 (hGenProp g (G2 n)) (hFixVec g (G2 n) h)⟩⟩, fun g' m' => cm g (G2 n) g' (G2 m')⟩⟩,
    fun z v => mem_adelicCone_of_local fun q => eval_mulVec q _ _ ▸ hConjMem q z v, fun g m h => ⟨hFixVec g (G2 m) h, fun z v => mem_adelicCone_of_local fun q => ?_⟩⟩
  · have := (((Commute.pow_right h.1 f).mul_right (Commute.pow_right h.2 (m * i))).map φ).map (localMatrixProj q)
    rwa [hPhiPow] at this
  rw [eval_mulVec, ← lv q fun i => alpha_coroot p z i q, φv]
  exact invariant_of_adjoin (W := (baseChangeSpan _ U).comap (localMatrixProj q a⁻¹).mulVecLin) (fun x w => show localMatrixProj q a⁻¹ *ᵥ _ ∈ baseChangeSpan _ U by
    rw [harm.monoElt (isAutomorphism_component (hGenProp _ hAUnit) q).2]; exact ad_mem_cone_of_subalgebra gen.1.2.1 (hConjMem q t₀ m₀) _ w) (hTorusFix g (G2 m) h q) _
      (show localMatrixProj q a⁻¹ *ᵥ _ ∈ baseChangeSpan _ U by rw [lv]; exact ratCast_mem_ambientCone v)

end PureShimura2.LatticeModel.A
