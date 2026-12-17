/- Reading edition
Under many structural inputs and an algebraically closed subfield, shows that suitable
chart points whose closure lies in a Lie orbit admit a group element realising the
required arithmetic action condition.
-/

import Mathlib
import P.MixedShimura.A.AlgebraicFieldsAndLogDerivatives
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem chart_gamma_existence (routing_lower_bound : GramDeterminantBounds) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) (jacobi_lift_statement_holds : JacobiGroupLiftStatement) (hCoreInput : MumfordTateAlgebraStatement) (hAuxInput4 : ConjugationTransportStatement) (hJointInput2 : WeaklySpecialLatticeStatement) (hGermInput : AnalyticCoveringStatement) (germ : GermExistenceStatement)
    (tan : GaloisEquivarianceOfCharpoly) (least : MinimalLieAlgebraLeast) (fin : LieEnvelopeDimensionCondition) (hExistsDirection : AlgebraicAnalyticRingCondition) (hCoeffChoice : SplitTranscendenceBasisCondition) (localData5 : AlgebraicityUnderLocalCoordinates) (hMeasure2 : AlgebraicMatrixBasisCondition) (derivation_kernel_of_local_constancy : DerivationKernelCondition) (block_vector_span_propagation : BlockVectorSpanPropagation)
    (hBlockEval : EvaluationRankAndConjugation) (hConstruct4 : LocalParametrizationCondition) {g r M L : ℕ} {c₀ : PreservesUpper g r M} (X : ThetaCoordinateChange g r M L c₀) (hΛ : ∀ γ ∈ degree_closure_realization g r M, FixesLowVectors γ)
    {K : Subfield ℂ} (hKc : IsAlgClosed K) {𝒢 : Set (MvPolynomial (Fin X.n) ℂ)} (h𝒢 : 𝒢.Finite)
    (hFamilyAux16 : ∀ P ∈ 𝒢, Over K P) (hBSpec10 : Ideal.span 𝒢 = X.P)
    (hR : ∀ j, ∃ R, R ≠ 0 ∧ coefficientsOver K R ∧ ∀ v ∈ X.U.Ω, polyEvalAt R (fun p => X.U.x v (X.C.f p)) (X.U.x v j) = 0)
    {z : ℕ} (D : Fin z → Derivation ℚ ℂ ℂ) (hK : ∀ t, t ∈ K ↔ ∀ j, D j t = 0) (σ : EuclideanPlane (g + r) → ℂ)
    {v : Point3 (g + r)} (hWitness : v ∈ X.U.Ω) {y : MatrixFamily (g + r) ℂ} (hy : y.det ≠ 0)
    (hEvalAux2 : y.toBlocks₁₂ = sym (fun p => σ p.1) * y.toBlocks₂₂)
    (hDMap2 : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v)
    (hind : LinearIndependent ℂ fun j k => D j (X.U.x v (X.ι k))) :
    ∃ 𝔫, MixedShimura2.TorsionMatrixCompatibility 𝔫 (sym v) ∧
      (∀ j, ∃ Δ ∈ lieTangentSubspace 𝔫 (sym v), exists_periodic_growth_bound (F.embed2 (co M) c₀) (sym v) Δ = fun k => D j (X.U.x v (X.ι k))) ∧
      MixedShimura2.hFinMod 𝔫 (sym v) + z ≤ transcendenceDegreeOver K σ + growthRate K (co M (sym v)) ∧
      (∃ T₀ ∈ MixedShimura2.lieLocus 𝔫 (sym v), ∀ c k, co M T₀ k / co M T₀ c ∈ K) ∧
      ∀ 𝔮 T₁, MixedShimura2.IsAdmissibleExtension 𝔮 T₁ → F.pointClosureOver (siegelBlockMatrices g r) (co M) K (sym v) ⊆ orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus 𝔮 T₁) →
        ∃ γ ∈ degree_closure_realization g r M, ∃ nPrime, HasBoundedDuplicationModel (intToRat γ.1) 𝔫 nPrime ∧ nPrime ≤ 𝔮 ∧ MixedShimura2.IsAdmissibleExtension 𝔮 (act2 γ.1 (sym v)) := by
  classical
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  have hCoordAnalytic : ∀ u ∈ X.U.Ω, ∀ j, AnalyticAt ℂ (fun u => X.U.x u j) u := fun u hu => analyticAt_pi_iff.1 (X.U.hAnalytic2 u hu)
  obtain ⟨n₁, n₂, a, hai, hn₁, hNTwo, pairCoord⟩ := hCoeffChoice _ _ _ K σ (fun k => co M (sym v) k / co M (sym v) c₀)
    fun q : hNLeMul3 (g + r) × hNLeMul3 (g + r) => y q.1 q.2
  obtain ⟨Q, solutionDomain, s, solutionMap, hS, hsa, hga, hQ, hMulX, hRestrict, hQProp2, hEvalZero, hδ⟩ := hConstruct4 _ _ _ _ X.U X.v1 X.C K 𝒢 a
    (fun p => σ p.1) y v hWitness X.mu.sep X.full h𝒢 hFamilyAux16 (hBSpec10 ▸ X.zariski_closure_is_submonoid) hai
    (fun p => hNTwo _ (isAlgebraic_algebraMap (⟨σ p.1, (le_sup_right : _ ≤ K ⊔ _)
      (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))⟩ : ↥(K ⊔ Subfield.closure _))))
    (fun j => hNTwo _ (by
      obtain ⟨R, h1, h2, h3⟩ := hR j
      refine isAlgebraic_mono (sup_le_sup_left (Subfield.closure_mono ?_) K) (localData5 _ K (fun u p => X.U.x u (X.C.f p))
        (fun u => X.U.x u j) v R (analyticAt_pi_iff.2 fun p => hCoordAnalytic v hWitness _) (X.C.chart2 v (hW v hWitness))
        (hCoordAnalytic v hWitness j).continuousAt h1 h2 (Filter.mem_of_superset (X.U.isOpen.mem_nhds hWitness) h3))
      rintro _ ⟨p, rfl⟩
      obtain ⟨k, hk⟩ := X.cf p
      exact Or.inr ⟨k, by simp only [hk, (X.rat v hWitness).2]; rfl⟩)) (fun i j => pairCoord (i, j)) hy hEvalAux2
  obtain ⟨⟨hErrorDef, hDomainAux, ha⟩, ⟨hs, hg⟩, hSolution, hSolutionEq⟩ := id hS
  have hSMemOmega : ∀ w ∈ solutionDomain, s w ∈ X.U.Ω := fun w hw => (hSolution w hw).1.2.1
  have hDetNeZero : ∀ u ∈ X.U.Ω, (X.C.baseForm u).det ≠ 0 := fun u hu => (X.C.ne _ (hW u hu)).2
  set c0 : (Fin n₁ ⊕ Fin n₂ → ℂ) → MatrixFamily (g + r) ℂ := fun w => solutionMap w * (X.C.baseForm (s w))⁻¹ with hC0Val
  have hc0 : matrixAnalyticOn ℂ c0 solutionDomain := fun i j w hw => analyticAt_matrix_mul_entry (fun i j => hg i j w hw)
    (analyticAt_inv_entry2 (fun i j => AnalyticAt.comp (g := fun u => X.C.baseForm u i j) (X.C.entryAnalytic i j _ (hSMemOmega w hw)) (hs w hw))
      (hDetNeZero _ (hSMemOmega w hw))) i j
  have hcd : ∀ w ∈ solutionDomain, (c0 w).det ≠ 0 := fun w hw => by
    simp only [c0, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (hSolution w hw).2 (inv_ne_zero (hDetNeZero _ (hSMemOmega w hw)))
  have hD0 : ∀ j, hNoPrimeFactor ℂ c0 a (fun i => D j (a i)) = 0 := fun j => hδ (D j) (fun t ht => (hK t).1 ht j) (hDMap2 j)
  obtain ⟨sk, μ, hSk, hμ⟩ := hMeasure2 _ _ K a (logDeriv2 c0) hai hQProp2
  have hdn := derivation_kernel_of_local_constancy _ _ _ K a c0 D sk μ hai hK
    (fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact hc0 i j a ha) (hcd a ha) hSk hμ hD0
  obtain ⟨hHomAux, hom⟩ := block_vector_span_propagation _ _ c0 solutionDomain a sk μ hErrorDef hDomainAux.isPreconnected ha hc0 hcd (fun i p q => by
    obtain ⟨-, P, hP, -, h⟩ := hQProp2 i p q
    exact ⟨_, h, P, hP, fun w hw => hw⟩) hSk (fun i k => (hμ i k).1) hdn
  set A := X.C.baseForm v * y⁻¹ with hAConditions
  have hAMulYEq : A * y = X.C.baseForm v := by rw [← hga, hSolutionEq, hsa]
  have hA : A.det ≠ 0 := fun h0 => hDetNeZero v hWitness (by rw [← hAMulYEq, det_mul, h0, zero_mul])
  obtain ⟨e1, e2, hMatrixCondition, hMatrixRelation⟩ := left_mul_preserves_log_data hErrorDef ha hc0 hA hdn hHomAux hom
  have hFinite := fin g r _ _ X.U X.v1 X.C Q solutionDomain a s solutionMap A X.mu X.full hS
  have hc : (fun w => A * solutionMap w * (X.C.baseForm (s w))⁻¹) = fun w => A * c0 w := funext fun w => Matrix.mul_assoc _ _ _
  simp only [hc] at hFinite
  obtain ⟨S, Γ, 𝔩, 𝔫, hM, hn, hImageMem, hGroupRelation⟩ := hFinite e2 hMatrixCondition hMatrixRelation
  rw [hsa] at hGroupRelation
  obtain ⟨𝒩, hNeighborhood, hKN, -, hN⟩ := hExistsDirection _ K a hai
  have hch : ∀ j n, D j (X.U.x v n) = fderiv ℂ (fun u => X.U.x u n) v (fderiv ℂ s a fun i => D j (a i)) := fun j n => by
    have := (hN _ ((hNeighborhood _).2 (hMulX n))).2.2.2 (D j) fun t ht => (hK t).1 ht j
    rw [fderiv_fun_comp (g := fun u => X.U.x u n) a (hCoordAnalytic _ (hSMemOmega a ha) n).differentiableAt (hs a ha).differentiableAt,
      hsa] at this
    exact this
  obtain ⟨E, hE, hERelation⟩ := (hBlockEval _).1 _ _ z (sym v) (fun i => logDeriv2 (fun w => A * c0 w) i a) (fun j i => D j (a i))
    (fun i => by
      rw [e1]
      exact (hBlockEval _).2 _ _ A y _ (hAMulYEq ▸ hDetNeZero v hWitness) hEvalAux2 (hAMulYEq ▸ X.C.flag v hWitness) (hEvalZero i))
    (fun j => by rw [sum_smul_block, matrixDeriv_const_mul A fun i j => hc0 i j a ha, hD0, Matrix.mul_zero, Matrix.zero_mul])
    (Fintype.linearIndependent_iff.2 fun l hl => Fintype.linearIndependent_iff.1 hind l (funext fun k => by
      have h1 := congrArg (fderiv ℂ (fun u => X.U.x u (X.ι k)) v)
        (hRestrict (∑ j, l j • fun i => D j (a i)) fun i => by simpa using congrFun hl i)
      simp only [map_sum, map_smul, map_zero, ← hch] at h1
      simpa using h1))
  obtain ⟨subsetWitness, hsub, -⟩ := hn.left_combined_of_linear_input _ ⟨_, hImageMem a ha, congrArg sym hsa⟩
  have hws : ∀ w ∈ solutionDomain, sym (s w) ∈ MixedShimura2.lieLocus 𝔩 (sym v) := fun w hw => hsub ⟨_, hImageMem w hw, rfl⟩
  have hCoEqSmulCoords : ∀ u ∈ X.U.Ω, co M (sym u) = co M (sym u) c₀ • fun k => X.U.x u (X.ι k) := fun u hu => funext fun k => by
    rw [Pi.smul_apply, (X.rat u hu).2, smul_eq_mul, F.embed2, mul_div_cancel₀ _ (X.rat u hu).1]
  refine ⟨𝔩, subsetWitness, fun j => ⟨sym (fderiv ℂ s a fun i => D j (a i)), ?_, funext fun k => ?_⟩, ?_, ?_,
    fun 𝔮 T₁ hq hloc => ?_⟩
  · have h0 : a + (0 : ℂ) • (fun i => D j (a i)) = a := by simp
    have hl : HasDerivAt (fun t : ℂ => a + t • fun i => D j (a i)) (fun i => D j (a i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const fun i => D j (a i)).const_add a
    have ht := hl.continuousAt.tendsto
    rw [h0] at ht
    have := tan g r 𝔩 (fun t => s (a + t • fun i => D j (a i)))
      (AnalyticAt.comp_of_eq (g := s) (f := fun t : ℂ => a + t • fun i => D j (a i)) (hs a ha)
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) h0) (by
        rw [h0, hsa]
        exact (ht.eventually (hErrorDef.mem_nhds ha)).mono fun t h => hws _ h)
    rw [h0, hsa, show deriv (fun t : ℂ => s (a + t • fun i => D j (a i))) 0 = _ from
      ((hs a ha).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm).deriv] at this
    exact this
  · set w := fderiv ℂ s a fun i => D j (a i) with hw
    have h1 := deriv_line_eq (hCoordAnalytic v hWitness (X.ι k)).differentiableAt (sym w)
    rw [unsym_sym] at h1
    rw [hch, ← h1]
    have ht : Tendsto (fun t : ℂ => v + t • w) (𝓝 0) (𝓝 v) := by
      simpa using (show Continuous fun t : ℂ => v + t • w by fun_prop).tendsto 0
    refine Filter.EventuallyEq.deriv_eq ((ht.eventually (X.U.isOpen.mem_nhds hWitness)).mono fun t h => ?_)
    have h2 : sym v + t • sym w = sym (v + t • w) :=
      ((symLinear.map_add v (t • w)).trans (congrArg _ (symLinear.map_smul t w))).symm
    simp only [h2, unsym_sym, (X.rat _ h).2]
  · have h1 := hGroupRelation E hERelation
    have h2 := ratio_growth_le K (co M (sym v)) c₀
    rw [Fintype.card_fin] at hE
    omega
  · obtain ⟨w, hwK, hw⟩ := (dense_pi Set.univ fun _ _ => dense_of_algClosed hKc).exists_mem_open hErrorDef ⟨a, ha⟩
    have hxK : ∀ n, X.U.x (s w) n ∈ K := fun n => root_mem_subfield hKc (p := (Q.P (.inl n)).map (MvPolynomial.eval w))
      (fun h0 => by
        obtain ⟨t, ht⟩ := Q.lc (.inl n)
        have h1 := congrArg (fun p => p.coeff (Q.P (.inl n)).natDegree) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
        exact (hSolution w hw).1.1 (by rw [ht, map_mul, h1, zero_mul]))
      (fun k => by rw [Polynomial.coeff_map]; exact eval_mem_of_over (hQ _ k) fun i => hwK i trivial) ((hSolution w hw).1.2.2 (.inl n))
    refine ⟨_, hws w hw, fun c k => ?_⟩
    rw [hCoEqSmulCoords _ (hSMemOmega w hw), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (X.rat _ (hSMemOmega w hw)).1]
    exact div_mem (hxK _) (hxK _)
  · have := exists_translate_in_admissible routing_lower_bound map_arithmeticAction2 jacobi_lift_statement_holds hCoreInput hAuxInput4 hJointInput2 hGermInput germ least hM hn hΛ
      (σ := fun w => (s w, fun x => (A * solutionMap w) x.1 x.2)) hErrorDef hDomainAux ha
      (fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun x => analyticAt_matrix_mul_entry (f := fun _ => A)
        (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) _ _)) hImageMem hq fun w hw =>
      hloc ⟨X.mu.mem _ (hSMemOmega w hw), by
        rintro _ ⟨k, P, hP, hPK, rfl⟩ h0
        let ψ : (Fin n₁ ⊕ Fin n₂ → ℂ) → ℂ := fun w => MvPolynomial.eval (fun k => X.U.x (s w) (X.ι k)) P
        have h1 : ψ ∈ 𝒩 := by
          have : ψ = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, (fun w => X.U.x (s w) (X.ι i)) ^ m i := by
            funext w
            simp [ψ, MvPolynomial.eval_eq']
          rw [this]
          exact sum_mem fun m _ => mul_mem (hKN _ (hPK m)) (prod_mem fun i _ => pow_mem ((hNeighborhood _).2 (hMulX _)) _)
        have h2 : AnalyticOnNhd ℂ ψ solutionDomain := fun w hw => AnalyticAt.aeval_mvPolynomial
          (fun k => AnalyticAt.comp (g := fun u => X.U.x u (X.ι k)) (hCoordAnalytic _ (hSMemOmega w hw) _) (hs w hw)) P
        beta_reduce at h0 ⊢
        rw [hCoEqSmulCoords v hWitness, toFiltration_smul2 hP, mul_eq_zero_iff_left (pow_ne_zero _ (X.rat v hWitness).1), ← hsa] at h0
        rw [hCoEqSmulCoords _ (hSMemOmega w hw), toFiltration_smul2 hP, show MvPolynomial.eval _ P = 0 from
          h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDomainAux.isPreconnected ha ((hN ψ h1).2.2.1 h0) hw, mul_zero]⟩
    rwa [hsa] at this

end MixedShimura2.AnalyticUniformization
