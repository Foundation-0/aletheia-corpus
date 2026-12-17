/- Reading edition
Studies spans of rational subspaces after base change, bounding their dimension,
preserving vanishing adjoint actions, and finding torus-fixed weight partners with nonzero
bracket.
-/

import P.PureShimura.P.PadicMatrixEstimatesAndRationalCasts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2 PureShimura2.L
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F]
theorem mem_ambientCone_top (x : Vec2 n F) : x ∈ baseChangeSpan F (⊤ : RationalSubspace n) := mem_span_iff_functionals.2 fun _ => trivial
theorem finrank_ambientCone_le (U : RationalSubspace n) : Module.finrank F (baseChangeSpan F U) ≤ Module.finrank ℚ U := by
  let b := Module.finBasis ℚ U
  refine (Submodule.finrank_mono (t := Submodule.span F (Set.range fun i => ratVecCast F (b i).1)) (Submodule.span_le.2 ?_)).trans
    ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  rintro _ ⟨x, m, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨fun i => b.repr ⟨x, m⟩ i, funext fun j => ?_⟩
  have := congrArg (fun z : U => ((z.1 j : ℚ) : F)) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem mem_span_sup_range {U : RationalSubspace n} {α : SquareMatrix n ℚ} (h : ∀ x, ∃ a ∈ U, ∃ z, x = a + α *ᵥ z) (x : Vec2 n F) :
    x ∈ baseChangeSpan F U ⊔ LinearMap.range (α.map Rat.cast : SquareMatrix n F).mulVecLin :=
  one_mulVec x ▸ mulVec_mem_of_span 1 (fun x _ => by
    obtain ⟨a, m, z, rfl⟩ := h x
    exact Submodule.mem_sup.2 ⟨_, ratCast_mem_ambientCone m, _, ⟨ratVecCast F z, ratCast_mulVec2 α z⟩, funext fun i => by simp [ratVecCast]⟩) x (mem_ambientCone_top x)
theorem ad_mulVec_eq_zero_of_span2 {Lt : LieLattice2 n} {U : RationalSubspace n} (h : ∀ a ∈ U, ∀ b ∈ U, ad Lt ℚ a *ᵥ b = 0) : ∀ a ∈ baseChangeSpan F U, ∀ b ∈ baseChangeSpan F U, ad Lt F a *ᵥ b = 0 :=
  fun a m => mulVec_mem_of_span (W := ⊥) _ fun b m' => show _ = 0 by
    rw [ad_mul_vec_antisymm, show ad Lt F (ratVecCast F b) *ᵥ a = 0 from mulVec_mem_of_span (W := ⊥) _ (fun x k => show _ = 0 by
      rw [ad_ratCast2, ratCast_mulVec2, h b m' x k, ratCast_zero]) a m, neg_zero]
theorem inUnipotentClosure.powAct {Lt : LieLattice2 n} {g a a' : SquareMatrix n F} (h : inUnipotentClosure Lt g) (m : harm Lt a) (e : a * a' = 1) : inUnipotentClosure Lt (a * g * a') := by
  rw [inUnipotentClosure, Matrix.map_mul, Matrix.map_mul]
  exact (UnipotentWeightBounds.unipotentSubmonoid_props h).2.2 _ _ (hasHomogeneousRepresentation_map4 m _) (by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)])
theorem exists_torus_fixed_partner {l : ℕ} {H : Transfer4.WeightedLieData n l} (σ : FiniteGrowthAlgebra.Std H) {t : SquareMatrix n F} (h : t ∈ FiniteGrowthAlgebra.T H ⊤) {i} (hi : H.wt i ≠ 0) (e : t i i = 1) :
    ∃ j, t j j = 1 ∧ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ≠ 0 := by
  obtain ⟨j, o⟩ := FiniteGrowthAlgebra.SecondAuxIndex.of_equiv2 σ i
  obtain ⟨m, ν, c⟩ := σ.coordStepRel_spec hi o
  obtain ⟨a, k⟩ := FiniteGrowthAlgebra.SecondAuxIndex.mid c
  obtain ⟨u, -, rfl⟩ := FiniteGrowthAlgebra.SecondAuxIndex.mem_torus_iff.1 h
  refine ⟨j, ?_, fun z => k (by simpa [FiniteGrowthAlgebra.coeff_operator_eigen_eq] using congrFun z a)⟩
  have := congrArg Units.val (FiniteGrowthAlgebra.SecondAuxIndex.selectCoordinateBlock_add u (H.wt i) (H.wt j))
  simp only [FiniteGrowthAlgebra.SecondAuxIndex.torusElement2, diagonal_apply_eq] at e ⊢
  rw [o, FiniteGrowthAlgebra.SecondAuxIndex.selectCoordinateBlock_zero, Units.val_mul, e, one_mul] at this
  exact this.symm
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p}
theorem FieldInequalityAt.mulVec_ad_intertwine {P : CoordinateFamily e} {c x h} (a : FieldInequalityAt P c x h) (u : Lie.isAutomorphismMatrix e.H.L h) (z z') :
    P.E *ᵥ ad D.L ℂ z *ᵥ z' = ad e.H.L ℂ (P.E *ᵥ z) *ᵥ P.E *ᵥ z' := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, -, -, e3⟩, -, E₀, on, hDataSpec⟩ := a
  have f := (c.fr _ _ _ on).2.1.2.1
  rw [← e.hH.2.1] at f
  simp only [← e3, hDataSpec, ← mulVec_mulVec]
  rw [← harm.monoElt u.2, show normProduct.ratMatrixToComplex α *ᵥ ad D.L ℂ z *ᵥ z' = _ from harm.monoElt (hasHomogeneousRepresentation_map4 k.2.1.1 (Rat.castHom ℂ)) z z', mulVec_mulVec _ E₀, f,
    ← mulVec_mulVec]
  rfl

omit [Fact p.Prime] in
theorem height_bound_of_coordinate_selection (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (torus_fixing_statement : TorusFixesAndRegularElement) (galois_statement_of_inputs : InertiaAutoFixesIntegral) (eq_zero_of_trace_commute : RegularTorusCentralizer) : HomogeneousHeightComparison := fun D C g hStructure => by
  obtain ⟨c2, -, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g hStructure
  refine ⟨c2 + 3, by omega, fun p _ e eg hc Z c x h η j q a1 a2 hEta hFirstCond ⟨d, cd, α, hk, e1, e2, e3⟩ hLastCond => ?_⟩
  obtain ⟨hPrimeInput, hPrimeAux⟩ := inner_frame_apply_eq_matrix_sum p e eg (by omega)
  have hThreeLtP : 3 < p := by omega
  have hKInput := a1.2.1.2
  have hPowActInput := K.gen_mul_inv hThreeLtP hKInput
  have hPowActAux := K.gen_inv_mul hThreeLtP hKInput
  have hPowActEval : ∀ g ∈ e.hImageMem4, ∀ q, inUnipotentClosure D.L (localMatrixProj q (powAct hPowActInput hPowActAux g)) := fun g m q => by
    rw [show powAct hPowActInput hPowActAux g = _ * _ * _ from rfl, map_mul, map_mul]
    exact (hPrimeInput g m q).powAct (isAutomorphism_component (hPrimeAux _ hKInput).1 q).2 (by rw [← map_mul, hPowActInput, map_one])
  have f1 : auxWidth p α⁻¹ * Z.a = Z.a * η := (congrArg (auxWidth p α⁻¹ * ·) e2).trans (by
    rw [← Matrix.mul_assoc, K.padic_inv_mul_of_admissible hk, Matrix.one_mul]; rfl)
  have f2 : e.C j * Z.E = Z.E * normProduct.ratMatrixToComplex α⁻¹ := by
    rw [← Matrix.mul_one (e.C j * Z.E), ← rat_cast_single_one, ← K.admissible_mul_inv hk, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc]
    exact congrArg (fun E : EnvironmentMatrix e => E * normProduct.ratMatrixToComplex α⁻¹) e3
  have hInvAlphaFixesY : normProduct.translateWitt α⁻¹ Z.y = Z.y := (congrArg (normProduct.translateWitt α⁻¹) e1).trans (by rw [← rational_action_mul, K.admissible_inv_mul hk, rational_action_one]; rfl)
  have hδ := K.admissible_inv hk
  generalize α⁻¹ = δ at f1 f2 hInvAlphaFixesY hδ
  have hDeltaEqPowAct : auxWidth p δ = powAct hPowActInput hPowActAux η := complexify_eq_conj hPowActInput f1
  obtain ⟨_, hy, -⟩ := a1.2.1.1
  obtain ⟨𝔱, mt, hTorusSpec⟩ := galois_statement_of_inputs D _ hy d δ ℚ_[q.1.1] hδ hInvAlphaFixesY (hDeltaEqPowAct ▸ hPowActEval η hEta q : inUnipotentClosure D.L (localMatrixProj q (auxWidth p δ))) fun m m0 a b k k' => by
    have t : ∀ a, δ ^ m *ᵥ a = a → localMatrixProj q (η ^ m) *ᵥ localMatrixProj q Z.a⁻¹ *ᵥ ratVecCast _ a = localMatrixProj q Z.a⁻¹ *ᵥ ratVecCast _ a := fun a k => by
      rw [mulVec_mulVec, ← map_mul, show η ^ m * Z.a⁻¹ = Z.a⁻¹ * auxWidth p (δ ^ m) by
        rw [adelic_map_pow, hDeltaEqPowAct, ← map_pow, show powAct hPowActInput hPowActAux _ = _ * _ * _ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPowActAux, Matrix.one_mul],
        map_mul, ← mulVec_mulVec, show localMatrixProj q (auxWidth p (δ ^ m)) *ᵥ ratVecCast _ a = _ from ratCast_mulVec2 _ a, k]
    have u := isAutomorphism_component (hPrimeAux _ (K.gen_mul_inv_and_inv_mem hThreeLtP hKInput).2).1 q
    have := hLastCond m m0 _ _ (t a k) (t b k')
    rw [← harm.monoElt u.2, ← mulVec_zero (localMatrixProj q Z.a⁻¹), (mulVec_injective_iff_isUnit.2 u.1).eq_iff, ad_ratCast2, ratCast_mulVec2, ← ratCast_zero] at this
    exact ratCast_injective this
  have hPowOne := hTorusSpec 1 one_pos
  rw [pow_one] at hPowOne
  have i0 : isFixedTorusConjugate D 𝔱 δ := ⟨hδ.2.1, (denominatorBound_of_heightData hδ).2.1, fun a m => (hPowOne.1 a).2 m⟩
  refine ⟨𝔱, δ, d, mt, i0, cd, hδ, f1, f2, fun a => (hPowOne.1 a).1, ?_, fun g m k a m' => ?_, fun ϱ t1 t2 => ?_⟩
  · have h1 := Submodule.finrank_add_le_finrank_add_finrank (baseChangeSpan ℚ_[q.1.1] 𝔱)
      (LinearMap.range ((δ - 1).map Rat.cast : SquareMatrix D.n ℚ_[q.1.1]).mulVecLin)
    rw [show _ ⊔ _ = ⊤ from eq_top_iff.2 fun x _ => mem_span_sup_range hPowOne.2 x, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : (localMatrixProj q (auxWidth p (δ - 1))).rank ≤ (localMatrixProj q (η - 1)).rank := by
      rw [adelic_map_sub, adelic_map_one, hDeltaEqPowAct, map_sub_one2, show powAct hPowActInput hPowActAux _ = _ * _ * _ from rfl, map_mul, map_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    exact h1.trans ((Nat.add_le_add (finrank_ambientCone_le 𝔱) h2).trans_eq (add_comm _ _))
  · rw [mulVec_mulVec]
    exact mulVec_adelicEmbed_eq_iff.2 fun q' => (torus_fixing_statement D 𝔱 _ mt).1 δ i0 (fun m m0 a => ((hTorusSpec m m0).1 a).1) _ _ (hPowActEval g m q')
      (Commute.map (hDeltaEqPowAct ▸ Commute.map k (powAct hPowActInput hPowActAux) : Commute _ (auxWidth p δ)) (localMatrixProj q')) a m'
  · have σ := e.hH.1
    obtain ⟨sigmaWitness, hSigmaCond, hSigmaSpec⟩ := inv_mem_and_mul_inv σ t1.1
    have hDiagPowNeOne : ∀ i, e.H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → (ϱ⁻¹ * e.C j * ϱ) i i ^ m ≠ 1 := fun i hi m m0 k => by
      obtain ⟨s, hs⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T t2.2
      have h1 : ∀ m : ℕ, diagonal (s ^ m) * (ϱ⁻¹ * Z.E) = ϱ⁻¹ * Z.E * normProduct.ratMatrixToComplex (δ ^ m) := fun m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, rat_cast_single_one, Matrix.mul_one]; exact Matrix.one_mul _
        | succ m ih => rw [← diagonal_pow, pow_succ, diagonal_pow, Matrix.mul_assoc, ← hs, Matrix.mul_assoc _ ϱ, ← Matrix.mul_assoc ϱ,
            hSigmaCond, Matrix.one_mul, Matrix.mul_assoc ϱ⁻¹, f2, ← Matrix.mul_assoc ϱ⁻¹, ← Matrix.mul_assoc, ih, pow_succ, rat_cast_int_matrix_mulVec,
            Matrix.mul_assoc]
      have h2 : ∀ i, (s ^ m) i = 1 → ∃ a ∈ baseChangeSpan ℂ 𝔱, ϱ⁻¹ *ᵥ Z.E *ᵥ a = Pi.single i 1 := fun i k => by
        obtain ⟨y, hy⟩ := a1.surjective_mulVec a2.1 (ϱ *ᵥ Pi.single i 1)
        obtain ⟨a, m1, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (mem_span_sup_range (hTorusSpec m m0).2 y)
        have h3 : normProduct.ratMatrixToComplex (δ ^ m) *ᵥ a - a = 0 := by
          have := mulVec_mem_of_span (W := ⊥) (normProduct.ratMatrixToComplex (δ ^ m) - 1) (fun x k => show _ = 0 by
            rw [sub_mulVec, one_mulVec, ratCast_mulVec2, ((hTorusSpec m m0).1 x).2 k, sub_self]) a m1
          rwa [sub_mulVec, one_mulVec] at this
        have h4 : ∀ x l, (ϱ⁻¹ *ᵥ Z.E *ᵥ (normProduct.ratMatrixToComplex (δ ^ m) *ᵥ x - x)) l = ((s ^ m) l - 1) * (ϱ⁻¹ *ᵥ Z.E *ᵥ x) l := fun x l => by
          rw [mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← h1, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal, mulVec_mulVec _ ϱ⁻¹,
            sub_one_mul]
        refine ⟨a, m1, funext fun l => ?_⟩
        have h5 := congrFun (congrArg (ϱ⁻¹ *ᵥ ·) hy) l
        have hAtAL := h4 a l
        simp only [mulVec_add, mulVecLin_apply, Pi.add_apply] at h5
        rw [show ((δ ^ m - 1).map Rat.cast : SquareMatrix D.n ℂ) = normProduct.ratMatrixToComplex (δ ^ m) - normProduct.ratMatrixToComplex 1 from map_sub (Rat.castHom ℂ).mapMatrix _ _, rat_cast_single_one,
          sub_mulVec, one_mulVec, h4, mulVec_mulVec _ ϱ⁻¹ ϱ, hSigmaSpec, one_mulVec] at h5
        rw [h3, mulVec_zero, mulVec_zero, Pi.zero_apply, zero_eq_mul] at hAtAL
        by_cases o : (s ^ m) l - 1 = 0
        · rwa [o, zero_mul, add_zero] at h5
        · rw [hAtAL.resolve_left o, Pi.single_eq_of_ne fun f => o (by rw [f, k, sub_self])]
      rw [hs, diagonal_apply_eq] at k
      obtain ⟨i', k', monoElt⟩ := exists_torus_fixed_partner σ (pow_mem t2.2 m) hi (by rwa [hs, diagonal_pow, diagonal_apply_eq])
      rw [hs, diagonal_pow, diagonal_apply_eq] at k'
      obtain ⟨a, m1, h3⟩ := h2 i k
      obtain ⟨b, hBCond, h4⟩ := h2 i' k'
      refine monoElt ?_
      rw [← h3, ← h4, ← harm.monoElt ((exists_constant_bound σ ℂ).mem_lieAut_of_mem_G sigmaWitness).2, ← a1.mulVec_ad_intertwine a2, ad_mulVec_eq_zero_of_span2 (fun a m b m' => (mt.2 b).1 m' a m) a m1 b hBCond,
        mulVec_zero, mulVec_zero]
    exact ⟨fun i hi f => hDiagPowNeOne i hi 1 one_pos ((pow_one _).trans f), fun j' m s k => ⟨s, eq_zero_of_trace_commute _ _ _ σ ℂ _ t2.2 hDiagPowNeOne _ (mul_mem (mul_mem sigmaWitness
      (map_mem_group2 two_ne_zero.isUnit e.K.subtype (fun _ _ => Subring.mem_top _) m)) t1.1)
      (Commute.map k ((powAct hSigmaSpec hSigmaCond).comp e.K.subtype.mapMatrix))⟩⟩

end PureShimura2.LatticeModel
