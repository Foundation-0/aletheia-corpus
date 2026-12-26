/- Reading edition
Defines bounded integer expressions over given generators, shows they persist under
injective reindexing, and combines several bound and obstruction inputs to produce bounded
admissible descent data for every embedding.
-/

import P.UniformPoints.A.AdmissibleSetupCollisionAssembly
import P.UniformPoints.B.BoundedIntegerExpressions
set_option autoImplicit false

open MvPolynomial Set

namespace UniformPoints2.BoxReductionAssembly
open UniformPoints2.BoundedIntegerExpressions (HasBoundedIntegerPolynomialExpression)
theorem reindex2 {L μ ν : Type} [Field L] {C : ℕ} {y : ν → L} {e : μ → ν} (he : Function.Injective e) {x : μ → L} (h : y ∘ e = x) {t : L} (v : HasBoundedIntegerPolynomialExpression C x t) : HasBoundedIntegerPolynomialExpression C y t := by
  obtain ⟨Q, ⟨d, c⟩, v⟩ := v
  refine ⟨rename e Q, ⟨(totalDegree_rename_le _ _).trans d, fun β => ?_⟩, by rw [aeval_rename, h, v]⟩
  by_cases z : (rename e Q).coeff β = 0
  · rw [z]
    exact Nat.zero_le _
  · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero e Q β z
    rw [coeff_rename_mapDomain e he]
    exact c u

open UniformBounds2 DerivationHeights.Frame2.J IntermediateField in
theorem exists_admissible_setup_of_inputs (rel : UniformPoints2.ComputableRelationDegreeForRatios) (sections_in_bounded_span : UniformPoints2.sectionsInBoundedSpan) (chart_exponents_obstruct_sections : UniformPoints2.chartExponentsObstructSections) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAnalytic53 : UniformBounds2.localJacobianBoundProperties) (wd : SmoothHypersurfaces2.Vojta.WordPolynomialBounds) (hFinal39 : UniformPoints2.boundedRationalGenerators) : UniformPoints2.admissibleSetupExists := by
  obtain ⟨c₀, h₀, hFinal39⟩ := hFinal39
  obtain ⟨c₁, h₁, rel⟩ := rel
  obtain ⟨c₂, h₂, sections_in_bounded_span⟩ := sections_in_bounded_span
  refine ⟨fun σ => 4 * (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1) ^ (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1), (BoundedIntegerExpressions.computable_scaled_self_pow_bound h₁ h₂).comp h₀, fun σ => ?_⟩
  obtain ⟨le, hFinal39⟩ := hFinal39 σ
  beta_reduce
  generalize c₀ σ = τ at le hFinal39 ⊢
  have lc : τ ≤ 4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) := by
    have := BoundedIntegerExpressions.truncatedLogAffineNorm (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) le_rfl
    omega
  refine ⟨le.trans lc, ?_⟩
  intro k _ _ _ L W _ _ _ _ N hN X ξ cut gen hRel2 hData ne hTopNeBot
  obtain ⟨w, top, H⟩ := hFinal39 k L W N hN X ξ cut gen hRel2 hData ne
  obtain ⟨j₀⟩ := ne
  have hNotAlg : ¬ Algebra.IsAlgebraic k W := fun _ => hTopNeBot (eq_bot_of_isAlgClosed_of_isAlgebraic ⊤)
  obtain ⟨n, z, D₀, m, g, hZProp, du, m0, hm, hGNe, hRelZero, r1⟩ := hData
  have nN : n ≤ N := by
    obtain ⟨Y, hY⟩ := ValuationSpecialization.right_independent_of_basis_change ξ hRel2
    simpa using ((hZProp.1.map' j₀.injective).cardinalMk_le_trdeg.trans hY.cardinalMk_eq_trdeg.ge).trans (Cardinal.mk_set_le Y)
  have fg : FinitelyGeneratedExtension k W := ValuationSpecialization.fg_of_adjoin_finite_eq_top top
  obtain ⟨Y, hY⟩ := ValuationSpecialization.right_independent_of_basis_change w top
  obtain ⟨hn, s, ty⟩ := BoundedIntegerExpressions.card_le_and_exists_basis_reindex hY hZProp
  obtain ⟨D, hDCoord, -⟩ := (hDualDerivations k W fg (Fin n) _ ty).1
  obtain ⟨hDetNe, hDSpec⟩ := (hDualDerivations k W fg (Fin n) z hZProp).2 _ D hDCoord
  replace hDSpec := hDSpec D₀ ⟨fg, hZProp, fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply⟩
  have hEntries : ∀ o : Option (Fin n), TaggedIndex D m (fun _ => 1) (o.elim g (fun i => g * z i) * map_log_jacobian_det D z ^ m) := fun o =>
    BoundedIntegerExpressions.tagged_index_mul_jacobian_pow_of_regular (by cases o; exacts [hRelZero, r1 _]) hDSpec
  have hProdNe := mul_ne_zero hGNe (pow_ne_zero m hDetNe)
  have : Nonempty (Fin τ) := ⟨⟨0, by omega⟩⟩
  obtain ⟨π, li⟩ := (Fin.castLE_injective lc).hasLeftInverse
  refine ⟨n, nN.trans hN, m, hm, Sum.elim (w ∘ π) (w ∘ s), fun o => o.elim g (fun i => g * z i) * map_log_jacobian_det D z ^ m, fun j => ?_⟩
  obtain ⟨a, b, ha, hb, hw⟩ := H j
  have hRel := rel τ k N (hN.trans le) X L ξ a b (cut.imp fun T h => ⟨fun A u => (h.1 A u).trans le, h.2⟩) gen ha hb
  have hAevalNe : aeval ξ b ≠ 0 := fun e => hTopNeBot (top.symm.trans (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by
    rw [(_root_.map_eq_zero j).1 ((hw i).trans (by rw [e, div_zero]))]
    exact zero_mem _)))
  have hAlgRel : ∀ θ ∈ toFamily2 k w, ∃ A ≠ (0 : MvPolynomial (Fin (n + 1)) k), A.totalDegree ≤ c₁ τ ∧
      aeval (Fin.cons θ (w ∘ s) : Fin (n + 1) → W) A = 0 := fun θ hTheta34 => by
    have sp : ∀ x ∈ toFamily2 k w, j x ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) := fun x h =>
      Submodule.mem_comap.1 <| (Submodule.span_le (p := Submodule.comap j.toLinearMap (Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b)))).2 (range_subset_iff.2 fun i =>
        show j (w i) ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) from Submodule.subset_span ⟨i, (hw i).symm⟩) h
    obtain ⟨A, hANe, dA, eA⟩ := hRel (n + 1) (by simpa using hn) (j ∘ Fin.cons θ (w ∘ s))
      (Fin.cases (sp _ hTheta34) fun i => sp _ (Submodule.subset_span ⟨s i, rfl⟩)) (BoundedIntegerExpressions.not_algebraic_independent_succ_of_embedding j ty _)
    exact ⟨A, hANe, dA, (_root_.map_eq_zero j).1 ((comp_aeval_apply _ j A).trans eA)⟩
  obtain ⟨d, d0, hd⟩ := sections_in_bounded_span (τ + c₁ τ) τ (by omega) m (by omega) k W fg (Fin n) _ D hDCoord w (range_comp_subset_range _ _) top fun θ hTheta34 =>
    let ⟨_, hANe, dA, eA⟩ := hAlgRel θ hTheta34
    BoundedIntegerExpressions.opt _ _ hANe (dA.trans (Nat.le_add_left _ _)) eA
  obtain ⟨κ, -, h1, h2⟩ := BoundedIntegerExpressions.exists_bounded_common_multiplier (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) j (hN.trans le) hn (by omega) 0 ξ a b ha hb hAevalNe w hw s ty.1
    (fun l => (hAlgRel _ (Submodule.subset_span ⟨l, rfl⟩)).imp fun A h => ⟨h.1, h.2.1.trans (by omega), h.2.2⟩)
    (fun o => o.elim g (fun i => g * z i) * map_log_jacobian_det D z ^ m) d0 fun o => (BoundedIntegerExpressions.right_base_of_compatible_forms w _ _ (hd _ fun O hO => by
      rcases o with _ | o
      · have := (hAnalytic53 k W fg (Fin n) _ D hDCoord O hO).1.pow m
        rw [mul_one, one_pow, ← pow_mul, Fintype.card_fin] at this
        exact this.mono ((pow_le_pow_left' (ht_mono_of_range_subset (range_comp_subset_range _ _)) _).trans
          (pow_le_pow_right' (one_le_height7 _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))))
      · exact (hEntries o O hO).mono (one_le_pow_of_one_le' (one_le_height7 _ _) _))).imp fun P h => ⟨h.1.trans (by omega), h.2⟩
  have hValConv : ∀ {μ : Type} [Fintype μ] {C : ℕ} {y : μ → L} {t : L}, HasBoundedIntegerPolynomialExpression C y t → SmoothHypersurfaces2.Vojta.Val C y t := fun ⟨Q, h, e⟩ =>
    ⟨Q, (wd _ Q _).1 h.1 h.2, e⟩
  have h3 := fun l => (h1 l).imp (fun ⟨c, c0, v, e⟩ => (⟨c, c0, fun l => hValConv (v l), e⟩ : SmoothHypersurfaces2.Vojta.HasBoundedAlgebraicRelation _ _ _))
    fun ⟨t, t0, v, v'⟩ => (⟨t, t0, hValConv v, hValConv v'⟩ : SmoothHypersurfaces2.Vojta.HasBoundedRationalExpression _ _ _)
  have he := Function.injective_id.sumMap ((Fin.castLE_injective lc).sumMap (Function.injective_id (α := Fin n)))
    (α := Fin (4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1)))
  have hx : Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim (w ∘ π) (w ∘ s)) ∘ Sum.map id (Sum.map (Fin.castLE lc) id) =
      Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim w (w ∘ s)) := funext fun i => by
    rcases i with i | i | i
    exacts [rfl, congrArg (fun l => j (w l)) (li i), rfl]
  refine ⟨κ, top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨.inl (i.castLE lc), congrArg w (li i)⟩))), ty, ?_,
    ⟨Nat.pos_of_ne_zero fun e => hNotAlg (hZProp.isEmpty_iff_isAlgebraic.1 ⟨fun i => by have := i.2; omega⟩), m0, (_root_.map_ne_zero j).2 hProdNe,
      Sum.forall.2 ⟨fun i => h3 (π i), fun i => h3 (s i)⟩, fun o => let ⟨t, t0, v, v'⟩ := h2 o; ⟨t, t0, hValConv (reindex2 he hx v), hValConv (reindex2 he hx v')⟩⟩,
    fun o p => chart_exponents_obstruct_sections k W fg (Fin n) _ D hDCoord m _ p (hEntries o)⟩
  convert hZProp.1 using 2 with i
  exact (div_eq_iff hProdNe).2 (show g * z i * map_log_jacobian_det D z ^ m = _ by ring)
end UniformPoints2.BoxReductionAssembly
