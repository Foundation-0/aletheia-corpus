/- Reading edition
Shows that adjoining one to algebraically independent numbers gives projective
transcendence degree exactly n over the algebraic numbers, and derives a bounded section
span statement from the packaged inputs.
-/

import P.MixedShimura.E.ExponentialMonomialAndEmbeddingLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem projTrdeg_of_algebraicIndependent_eq (hR : hLambdaR) {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) :
    growthRate F.AlgNumbers (fun o : Option (Fin n) => o.elim 1 κ) = n := by
  have hyPos : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have f := (hR _ _ F.AlgNumbers _ _ hyPos hyPos).1 none one_ne_zero
  refine le_antisymm ?_ ((f n).2 ⟨some, ?_⟩)
  · by_contra hn
    obtain ⟨j, hj⟩ := (f (n + 1)).1 (by omega)
    have hJInj : Function.Injective j := fun a b e => hj.injective (by simp only [e])
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card j).2 ⟨hJInj, by simp⟩).2 none
    exact hj.transcendental i (by simp only [hi, Option.elim, div_one]; exact isAlgebraic_one)
  · have : AlgebraicIndependent F.AlgNumbers κ := h.algebraicClosure
    simpa using this

theorem bounded_section_span_of_inputs (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) : boundedSectionSpan := by
  intro g
  refine EventuallyOnPositiveMultiples.mono (b.frobBase g) ?_
  rintro M hM ⟨c, 𝒯, hg⟩ r 𝔲 D n hOtherSub D' κ hu hAdjoint K w hK2 hWeighted hMulLe hw
  choose ρ hρ using exists_restricted_index (r := r) (n := n)
  choose ι hIota10 ι2 using exists_index_extension_by_zero (r := r) n
  have tm : ∀ (E : Subfield ℂ), (∀ j, κ j ∈ E) → ∀ (k : ℕ) (o : UpperIndex (r + n)),
      ∏ j, ex ((pairIndicator o (Fin.natAdd r j) : ℂ) * (w k j * pairIndicator o (Fin.natAdd r j)) / 2) ∈ E := fun E hE k o =>
    prod_mem fun j _ => by
      rcases indexVector_zero_or_one o (Fin.natAdd r j) with h | h
      · simp [h, ex]
      · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k)
  have hMapMem : ∀ T ∈ siegelBlockMatrices g r, ∀ w : Fin n → ℂ, copyIndex T w ∈ siegelBlockMatrices g (r + n) := fun T hT w =>
    (add_symm_block_coords l (pull_coords l (leftProjMatrix r n) hT).1 (isSymm_diagonal _)).1
  refine ⟨fun k => ⟨fun i => (ρ i.1, i.2), _, fun i => tm K hWeighted k i.1, fun T hT => ⟨hMapMem T hT _, fun i =>
    theta_coord_copyIndex l b.hB1 hT (w k) (hρ i.1) i.2⟩⟩, fun T hT => ?_⟩
  let E : Fin n → ReducedFourVertexData (r + n) ℚ := fun j => single (Fin.natAdd r j) (Fin.natAdd r j) 1
  have hDiag : ∀ w : Fin n → ℂ, diagonal (Fin.addCases (fun _ => 0) w) = ∑ j, w j • local_rules (realMatrix (E j)) := fun w => by
    ext a a'
    simp only [E, local_rules, realMatrix, Matrix.sum_apply, Matrix.smul_apply, map_apply, single_apply, diagonal_apply, smul_eq_mul]
    induction a using Fin.addCases with
    | left a => simp [(castAdd_ne_natAdd2 _ _).symm]
    | right a =>
      rw [Finset.sum_eq_single a (fun j _ h => by simp [h]) (by simp)]
      by_cases h : Fin.natAdd r a = a'
      · subst h; simp
      · simp [h]
  have hFinrank : Module.finrank ℚ (Submodule.span ℚ (Set.range E)) = n := by
    rw [finrank_span_eq_card, Fintype.card_fin]
    refine Fintype.linearIndependent_iff.2 fun a e i => ?_
    have := congrFun (congrFun e (Fin.natAdd r i)) (Fin.natAdd r i)
    simpa [E, Matrix.sum_apply, single_apply] using this
  have hSymm : ∀ S ∈ Submodule.span ℚ (Set.range E), S.IsSymm ∧ leftProjMatrix r n * S * (leftProjMatrix r n)ᵀ = 0 := fun S hS => by
    refine Submodule.span_induction (p := fun S _ => S.IsSymm ∧ leftProjMatrix r n * S * (leftProjMatrix r n)ᵀ = 0) ?_ (by simp)
      (fun _ _ _ _ x y => ⟨x.1.add y.1, by rw [Matrix.mul_add, Matrix.add_mul, x.2, y.2, add_zero]⟩)
      (fun a _ _ x => ⟨x.1.smul a, by rw [Matrix.mul_smul, Matrix.smul_mul, x.2, smul_zero]⟩) hS
    rintro _ ⟨j, rfl⟩
    refine ⟨transpose_single _ _ _, ?_⟩
    rw [projection_mul_mul_transpose (embedMatrix_apply n)]; ext a a'; simp [E, single_apply, (castAdd_ne_natAdd2 _ _).symm]
  obtain ⟨p1, p2, hPairSpec, hPairConclusion⟩ := pull_coords l (leftProjMatrix r n) hT
  have hSymmComponent := (((l.hMatrixInput g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  refine ⟨fun k' => ⟨?_, ?_⟩, ?_⟩
  · have hX := hMapMem T hT (w k')
    obtain ⟨c₀, h₀⟩ := ((b.hMLeB2 g r M c 𝒯 hg).off T hT).2 none
    have hyPos : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
    have hFixedMem : ∀ j, κ j ∈ kerFixedField F.AlgNumbers (D'.θ (copyIndex T (w k'))) := fun j => by
      let o : UpperIndex (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
      have v1 : ∀ i, pairIndicator o (Fin.castAdd n i) = pairIndicator none i := fun i => by simp [o, pairIndicator, castAdd_ne_natAdd2]
      have := monomial_ratio_mem_fixedField D' F.AlgNumbers hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
        ⟨by simp, fun S' hS' => by
          obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), quadratic_form_pull (embedMatrix_apply n), quadratic_form_pull (embedMatrix_apply n)]
          simp only [v1]; rfl⟩
      simp only [monomialEval2, Finsupp.prod_single_index, pow_zero, pow_one] at this
      rw [theta_coord_copyIndex l b.hB1 hT _ v1, theta_coord_copyIndex l b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
        Finset.prod_eq_single j (fun j' _ h => by simp [o, pairIndicator, h, ex]) (by simp)] at this
      have e1 : pairIndicator o (Fin.natAdd r j) = 1 := by simp [o, pairIndicator]
      simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
      simp only [pairIndicator, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
        Finset.prod_const_one, div_one] at this
      simpa using sub_mem this (natCast_mem _ k')
    have hRatioMem : ∀ E : Subfield ℂ, (∀ j, κ j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 κ / o'.elim 1 κ : ℂ) ∈ E :=
      fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
    generalize hK₀ : kerFixedField F.AlgNumbers (fun o : Option (Fin n) => o.elim 1 κ) = K₀
    have hKappaMem : ∀ j, κ j ∈ K₀ := fun j => by
      have := coordinate_ratio_mem F.AlgNumbers (fun o : Option (Fin n) => o.elim 1 κ) none (some j)
      rw [hK₀] at this; simpa using this
    have hKLe : K₀ ≤ K := by
      rw [← hK₀]
      exact sup_le (algebraic_numbers_le_alg_closed K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact hRatioMem K hWeighted _ _))
    have r1 := (k.hRK _ _ F.AlgNumbers _ _ hyPos (D'.discriminant_ne_zero_of_adjoint hX)).2.1
    have r2 := (k.hRK _ _ F.AlgNumbers _ _ (D'.discriminant_ne_zero_of_adjoint hX) hyPos).2.2.1.1 fun o o' => isAlgebraic_of_mem2 (hRatioMem _ hFixedMem _ _)
    have hGrowthLe : growthRate K₀ (D.θ T) ≤ growthRate K₀ (D'.θ (copyIndex T (w k'))) := ratio_rank_le_of_dependence k.hRK (D'.discriminant_ne_zero_of_adjoint hX) (D.discriminant_ne_zero_of_adjoint hT) fun i i' => by
      have := monomial_ratio_mem_fixedField D' K₀ hX (weightCompatible_mapDomain (fun x => (ι x.1, x.2)) (fun S' hS' => by
        obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
        exact ⟨S, hS, fun x => by rw [quadratic_form_pull (embedMatrix_apply n)]; simp only [hIota10]⟩) (D.hom i' i))
      have e : ∀ x : PreservesUpper g r M, co M (copyIndex T (w k')) (ι x.1, x.2) = co M T x := fun x => by
        rw [theta_coord_copyIndex l b.hB1 hT _ (hIota10 x.1)]; simp [ι2, ex]
      simp only [monomial_eval_map_domain, e] at this
      exact isAlgebraic_of_mem2 this
    have hGrowthGe : growthRate K₀ (D'.θ (copyIndex T (w k'))) ≤ growthRate K₀ (D.θ T) := ratio_rank_le_of_dependence k.hRK (D.discriminant_ne_zero_of_adjoint hT) (D'.discriminant_ne_zero_of_adjoint hX) fun i i' => by
      have := monomial_ratio_mem_fixedField D K₀ hT (weightCompatible_mapDomain (fun x => (ρ x.1, x.2)) (fun S hS =>
        ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [quadratic_form_pull (embedMatrix_apply n)]; simp only [hρ]⟩) (D'.hom i' i))
      have e : co M (copyIndex T (w k')) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => theta_coord_copyIndex l b.hB1 hT _ (hρ x.1) x.2
      have hSummable : ∀ β, monomialEval2 (fun x : PreservesUpper g (r + n) M => ∏ j, ex ((pairIndicator x.1 (Fin.natAdd r j) : ℂ) *
          (w k' j * pairIndicator x.1 (Fin.natAdd r j)) / 2)) β ∈ kerFixedField K₀ (D.θ T) := fun β =>
        prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ kerFixedField K₀ _) (tm K₀ hKappaMem k' x.1)) _
      simp only [monomial_eval_map_domain] at this
      refine isAlgebraic_of_mem2 ?_
      change monomialEval2 _ _ / monomialEval2 _ _ ∈ _
      rw [e, monomial_eval_mul, monomial_eval_mul, mul_div_mul_comm]
      exact mul_mem this (div_mem (hSummable _) (hSummable _))
    have hCoreSpec := ((k.hRK _ _ K₀ _ _ (D.discriminant_ne_zero_of_adjoint hT) (D.discriminant_ne_zero_of_adjoint hT)).2.2.2 K hKLe).2 fun t ht =>
      is_algebraic_of_subfield_le (Subfield.closure_le.2 (Set.range_subset_iff.2 hKappaMem)) (hMulLe t ht)
    have hValueEq : D'.algebraicCoordinateDimension (copyIndex T (w k')) = growthRate F.AlgNumbers (D'.θ (copyIndex T (w k'))) :=
      (((b.hBoundInput3 g (r + n) M c 𝒯 hg hOtherSub D').2.1 F.AlgNumbers).2.2 _ hX).2.2.1 inferInstance
    rw [projTrdeg_of_algebraicIndependent_eq k.hRK hAdjoint, hK₀] at r1
    omega
  · obtain ⟨-, hFaithful3, -, -, hFiber7⟩ := (l.faithfulEmb g r (r + n) (leftProjMatrix r n)).1 T hT
    obtain ⟨candidate, -, hFiberLe2⟩ := hFiber7 _ (hSymmComponent.left_combined_of_linear_input l)
    have hBotCase := hFiberLe2 ⊥ ((generated_lie_mono bot_le).trans le_sup_right) (by simp)
    obtain ⟨-, u1, hU1Eq, hU1Spec⟩ := ((l.hMatrixInput g (r + n)).2.2 _ p1).2.2.2.2.2 _ fun S hS => (hSymm S hS).1
    obtain ⟨s1, s2⟩ := ((l.hPartitionInput g (r + n) _ _ u1).2.2.2.1 _ candidate).2.2.2.2 fun A hA => mem_generated_lie_normalizer l _ (candidate.2.1 A hA)
    have hPullMem : IsAdmissibleExtension (modular_uniform_below_budget g (Submodule.span ℚ (Set.range E)) ⊔ bracket2 (leftProjMatrix r n) (specialHull 𝔲 T)) (pull (leftProjMatrix r n) T) :=
      ((l.hMatrixInput g (r + n)).2.2 _ p1).1.up (hFaithful3.le.trans ((lie_transform_mono _ le_sup_left).trans le_sup_right)) s1.2.1
    have hCopyMem : IsAdmissibleExtension _ (copyIndex T (w k')) := hPullMem.mem_lie_domain_iff_admissible.1 (locus_mono le_sup_left _ (by
      rw [hU1Spec]
      refine ⟨_, ?_, rfl⟩
      rw [hDiag]
      exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨E j, Submodule.subset_span ⟨j, rfl⟩, by ext; simp [local_rules, realMatrix]⟩)))
    have m1 := locus_dim_mono (sup_le (hCopyMem.partner_le l) (le_trans (fun A hA => by
      obtain ⟨S', hS', rfl⟩ := ((l.hML2 g (r + n)).2.2.1 hOtherSub A).1 hA
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, S, (le_sup_right : _ ≤ specialHull 𝔲 T)
        (((l.hML2 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩), by rw [Matrix.zero_mul]⟩) le_sup_right) :
          specialHull hOtherSub (copyIndex T (w k')) ≤ _) (copyIndex T (w k'))
    have hDerived := hPullMem.mixed_dim_eq_kernel_add_projected l hCopyMem
    rw [hU1Eq, hFinrank] at s2
    exact m1.trans (hDerived.le.trans (by omega))
  · obtain ⟨k', hk⟩ := exists_shift_with_generated_lie_le G l p1 D'.symm E (linearIndependent_log_coords hAdjoint hw) fun k => by rw [← hDiag]; exact isSymm_diagonal _
    rw [← hDiag] at hk
    have hX := hMapMem T hT (w k')
    obtain ⟨c1, c2, hFirstSpec, hSecondSpec⟩ := add_symm_block_coords l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) (w k')))
    have back : pull (leftProjMatrix r n)ᵀ (copyIndex T (w k')) = T := by
      have e1 : realMatrix (leftProjMatrix r n)ᵀ = (realMatrix (leftProjMatrix r n))ᵀ := rfl
      have e2 : local_rules (realMatrix (leftProjMatrix r n))ᵀ = (local_rules (realMatrix (leftProjMatrix r n)))ᵀ := rfl
      have hTopBlockZero : (diagonal (Fin.addCases (fun _ => 0) (w k')) : CoordinateFamily (r + n)).submatrix (Fin.castAdd n) (Fin.castAdd n) = 0 := by
        ext a a'; simp [diagonal_apply]
      rw [pull, copyIndex, c2, hFirstSpec, hSecondSpec, p2, hPairSpec, hPairConclusion, e1, e2, transpose_transpose, Matrix.mul_assoc (lowerUnit T), mul_transpose_eq_one (realMatrix_embed_apply n),
        Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, sandwich_transpose_cancel (complex_embed_apply n), projection_mul_mul_transpose (complex_embed_apply n), hTopBlockZero, add_zero]
      exact ((l.hSymmetricInput g r).1 T hT).1
    obtain ⟨-, hFaithful3, -, -, hFiber7⟩ := (l.faithfulEmb g (r + n) r (leftProjMatrix r n)ᵀ).1 _ hX
    have hFiberLe2 := (hFiber7 _ ((((l.hMatrixInput g (r + n)).2.2 _ hX).2.2.2.2.2 hOtherSub D'.symm).1.left_combined_of_linear_input l)).2.2 _ hk fun S hS => (hSymm S hS).2
    rw [back] at hFaithful3 hFiberLe2
    have m1 := locus_dim_mono (sup_le (hFaithful3.le.trans (lie_transform_mono _ le_sup_left)) (fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((l.hML2 g r).2.2.1 𝔲 A).1 hA
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, _, (le_sup_right : _ ≤ specialHull hOtherSub _)
        (((l.hML2 g (r + n)).2.2.1 hOtherSub _).2 ⟨_, (hu _).2 ⟨S, hS, rfl⟩, rfl⟩), by
          rw [Matrix.zero_mul, transpose_transpose, sandwich_transpose_cancel (embedMatrix_apply n)]⟩) :
          specialHull 𝔲 T ≤ bracket2 (leftProjMatrix r n)ᵀ (specialHull hOtherSub (copyIndex T (w k')))) T
    rw [hFinrank] at hFiberLe2
    exact ⟨k', (Nat.add_le_add_right m1 n).trans hFiberLe2⟩
end MixedShimura2
