/- Reading edition
Computes the auxiliary Jacobian blocks and uses the nonsingular complementary block and
identity block to prove nonvanishing of the extended dependent Jacobian determinant.
-/

import P.Arithmetic.E.ExtendedTangentDirectionalDerivativesPart2

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm.PolynomialDirectionalCalculus
open ArithmeticCore.V.Main7.SubstMap (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : RationalPolynomialData (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def auxiliaryJacobian (c : 𝓛.γ → k) : Matrix (ExtendedVars 𝓛 a ξ) (ExtendedVars 𝓛 a ξ) k :=
  fun δ δ' => evaluationHom2 c (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr (.inr ((finsetEnum 𝓛 a ξ).symm δ'))) (jacobianMatrix 𝓛 a ξ δ))

omit [Field k] in
theorem sum_pderiv_mul_indicator {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k) (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem directional_deriv_basis {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : directionalDeriv2 c x (fun l => if l = n then 1 else 0) P = evaluationHom2 c x (pderiv (.inr n) P) := by
  simp [directionalDeriv2]

theorem aeval_pderiv_coord_complement (m : Fin d) (u : ComplementCoord 𝓛) :
    aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr ((finsetEnum 𝓛 a ξ).symm (.inl u))) (coord2 𝓛 a ξ m)) = if m = u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have hENeU : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ e_mem_map_univ 𝓛 j)
    rw [coord_embedding, pderiv_X, if_neg hENeU]
    simp [Pi.single_apply]
  · rw [coord_complement 𝓛 a ξ ⟨m, h⟩, auxiliaryVar]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem aeval_pderiv_coord_extra (m : Fin d) (ε : Unit ⊕ NonvanishingIndex a ξ) :
    aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr ((finsetEnum 𝓛 a ξ).symm (.inr ε))) (coord2 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coord_embedding, pderiv_X]
    simp [Pi.single_apply]
  · rw [coord_complement 𝓛 a ξ ⟨m, h⟩, auxiliaryVar]
    simp [pderiv_X, Pi.single_apply]

theorem eval_pderiv_lift (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : ExtendedVars 𝓛 a ξ) :
    evaluationHom2 c (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr (.inr ((finsetEnum 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, evaluationHom2 c a (pderiv (.inr m) P) *
        aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr ((finsetEnum 𝓛 a ξ).symm δ)) (coord2 𝓛 a ξ m)) := by
  classical
  rw [← directional_deriv_basis, directional_deriv_lift]
  simp only [sum_pderiv_mul_indicator]

theorem aux_jacobian_complement_block (c : 𝓛.γ → k) (u u' : ComplementCoord 𝓛) :
    auxiliaryJacobian (a := a) ξ c (.inl u) (.inl u') = evaluationHom2 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [auxiliaryJacobian, jacobianMatrix, eval_pderiv_lift]
  simp only [aeval_pderiv_coord_complement, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem aux_jacobian_upper_right_zero (c : 𝓛.γ → k) (u : ComplementCoord 𝓛) (ε : Unit ⊕ NonvanishingIndex a ξ) :
    auxiliaryJacobian (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [auxiliaryJacobian, jacobianMatrix, eval_pderiv_lift]
  simp [aeval_pderiv_coord_extra]

theorem aux_jacobian_extra_block (c : 𝓛.γ → k) (ε ε' : Unit ⊕ NonvanishingIndex a ξ) :
    auxiliaryJacobian (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [auxiliaryJacobian, jacobianMatrix, auxiliaryVar, rename_X, map_sub, pderiv_X, Pi.single_apply, Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [auxiliaryJacobian, jacobianMatrix, map_sub, map_sub, eval_pderiv_lift]
    simp only [aeval_pderiv_coord_extra, mul_zero, Finset.sum_const_zero, sub_zero, auxiliaryVar, rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem complement_jacobian_det_ne_zero (c : 𝓛.γ → k) (hS : isRegularAtPoint 𝓛 c a) :
    (Matrix.of fun u u' : ComplementCoord 𝓛 => evaluationHom2 c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩) (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun hMulVecZero ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pderiv_subst, aeval_subst, dif_neg u.2, mul_comm]

theorem auxiliary_jacobian_det_ne_zero (c : 𝓛.γ → k) (hS : isRegularAtPoint 𝓛 c a) : (auxiliaryJacobian (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (auxiliaryJacobian (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact aux_jacobian_upper_right_zero ξ c u ε
  have hLowerRightEqOne : (auxiliaryJacobian (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, aux_jacobian_extra_block, Matrix.one_apply]
  have hUpperLeftEqDeriv : (auxiliaryJacobian (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : ComplementCoord 𝓛 => evaluationHom2 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact aux_jacobian_complement_block ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (auxiliaryJacobian (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂, hLowerRightEqOne, Matrix.det_one, mul_one,
    hUpperLeftEqDeriv]
  exact complement_jacobian_det_ne_zero c hS

theorem aeval_pderiv_subst_equation (c : 𝓛.γ → k) (i j : Fin (extendedVarsCard 𝓛 a ξ)) :
    aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv (Sum.inr j : ExtendedIndex 𝓛 a ξ) (subst c (jacobianMatrix 𝓛 a ξ (finsetEnum 𝓛 a ξ i)))) =
      evaluationHom2 c (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr (.inr j)) (jacobianMatrix 𝓛 a ξ (finsetEnum 𝓛 a ξ i))) := by
  classical
  rw [pderiv_subst, aeval_subst]

theorem extended_jacobian_eval_ne_zero (c : 𝓛.γ → k) (hS : isRegularAtPoint 𝓛 c a) :
    aeval (trivialAbelianVariety 𝓛 a ξ) (ArithmeticCore.V.FourPointHypotheses.jacobian5 fun j => subst c ((wittSubstFamily 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [ArithmeticCore.V.FourPointHypotheses.jacobian5, AlgHom.map_det]
  have hE : (aeval (trivialAbelianVariety 𝓛 a ξ)).mapMatrix (Matrix.of fun i j => pderiv (.inr j) (subst c ((wittSubstFamily 𝓛 a ξ).ρ i))) =
      (auxiliaryJacobian (a := a) ξ c).submatrix (finsetEnum 𝓛 a ξ) (finsetEnum 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, auxiliaryJacobian,
      Equiv.symm_apply_apply]
    exact aeval_pderiv_subst_equation ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact auxiliary_jacobian_det_ne_zero ξ c hS

end ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension
