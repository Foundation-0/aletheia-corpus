import AbcConjecture.NumberFields.RelativeDiscriminant.StateSystem.Tangent

noncomputable section
namespace AbcNumberFields.Relative.SystemOfState
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.Relative.StateSystemCalculus
open AbcNumberFields.V.EffSharp.Adjunction (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : Locus (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def jacobianAt (c : 𝓛.γ → k) : Matrix (Extra 𝓛 a ξ) (Extra 𝓛 a ξ) k :=
  fun δ δ' => evalAt c (point 𝓛 a ξ) (pderiv (.inr (.inr ((enum 𝓛 a ξ).symm δ'))) (system 𝓛 a ξ δ))

omit [Field k] in
theorem sum_pderiv_mul_ite {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k) (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem coordDeriv_ite {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : coordDeriv c x (fun l => if l = n then 1 else 0) P = evalAt c x (pderiv (.inr n) P) := by
  simp [coordDeriv]

theorem aeval_pderiv_coord_inl (m : Fin d) (u : NotFree 𝓛) :
    aeval (point 𝓛 a ξ) (pderiv (.inr ((enum 𝓛 a ξ).symm (.inl u))) (coord 𝓛 a ξ m)) = if m = u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have hne : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ e_mem 𝓛 j)
    rw [coord_e, pderiv_X, if_neg hne]
    simp [Pi.single_apply]
  · rw [coord_notFree 𝓛 a ξ ⟨m, h⟩, dependentVar]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem aeval_pderiv_coord_inr (m : Fin d) (ε : Unit ⊕ NonzeroIndex a ξ) :
    aeval (point 𝓛 a ξ) (pderiv (.inr ((enum 𝓛 a ξ).symm (.inr ε))) (coord 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coord_e, pderiv_X]
    simp [Pi.single_apply]
  · rw [coord_notFree 𝓛 a ξ ⟨m, h⟩, dependentVar]
    simp [pderiv_X, Pi.single_apply]

theorem evalAt_pderiv_lift (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : Extra 𝓛 a ξ) :
    evalAt c (point 𝓛 a ξ) (pderiv (.inr (.inr ((enum 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, evalAt c a (pderiv (.inr m) P) *
        aeval (point 𝓛 a ξ) (pderiv (.inr ((enum 𝓛 a ξ).symm δ)) (coord 𝓛 a ξ m)) := by
  classical
  rw [← coordDeriv_ite, coordDeriv_lift]
  simp only [sum_pderiv_mul_ite]

theorem jacobianAt_inl_inl (c : 𝓛.γ → k) (u u' : NotFree 𝓛) :
    jacobianAt (a := a) ξ c (.inl u) (.inl u') = evalAt c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [jacobianAt, system, evalAt_pderiv_lift]
  simp only [aeval_pderiv_coord_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem jacobianAt_inl_inr (c : 𝓛.γ → k) (u : NotFree 𝓛) (ε : Unit ⊕ NonzeroIndex a ξ) :
    jacobianAt (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [jacobianAt, system, evalAt_pderiv_lift]
  simp [aeval_pderiv_coord_inr]

theorem jacobianAt_inr_inr (c : 𝓛.γ → k) (ε ε' : Unit ⊕ NonzeroIndex a ξ) :
    jacobianAt (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [jacobianAt, system, dependentVar, rename_X, map_sub, pderiv_X, Pi.single_apply, Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [jacobianAt, system, map_sub, map_sub, evalAt_pderiv_lift]
    simp only [aeval_pderiv_coord_inr, mul_zero, Finset.sum_const_zero, sub_zero, dependentVar, rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem det_notFree_ne_zero (c : 𝓛.γ → k) (hS : IsState 𝓛 c a) :
    (Matrix.of fun u u' : NotFree 𝓛 => evalAt c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩) (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun hMw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pderiv_subst, aeval_subst, dif_neg u.2, mul_comm]

theorem det_jacobianAt_ne_zero (c : 𝓛.γ → k) (hS : IsState 𝓛 c a) : (jacobianAt (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (jacobianAt (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact jacobianAt_inl_inr ξ c u ε
  have h22 : (jacobianAt (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, jacobianAt_inr_inr, Matrix.one_apply]
  have h11 : (jacobianAt (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : NotFree 𝓛 => evalAt c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact jacobianAt_inl_inl ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (jacobianAt (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂, h22, Matrix.det_one, mul_one,
    h11]
  exact det_notFree_ne_zero c hS

theorem aeval_pderiv_subst_system (c : 𝓛.γ → k) (i j : Fin (rank 𝓛 a ξ)) :
    aeval (point 𝓛 a ξ) (pderiv (Sum.inr j : Coords 𝓛 a ξ) (subst c (system 𝓛 a ξ (enum 𝓛 a ξ i)))) =
      evalAt c (point 𝓛 a ξ) (pderiv (.inr (.inr j)) (system 𝓛 a ξ (enum 𝓛 a ξ i))) := by
  classical
  rw [pderiv_subst, aeval_subst]

theorem aeval_jacobian_ne_zero (c : 𝓛.γ → k) (hS : IsState 𝓛 c a) :
    aeval (point 𝓛 a ξ) (AbcNumberFields.V.Four.jacobian fun j => subst c ((locus 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [AbcNumberFields.V.Four.jacobian, AlgHom.map_det]
  have hE : (aeval (point 𝓛 a ξ)).mapMatrix (Matrix.of fun i j => pderiv (.inr j) (subst c ((locus 𝓛 a ξ).ρ i))) =
      (jacobianAt (a := a) ξ c).submatrix (enum 𝓛 a ξ) (enum 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, jacobianAt,
      Equiv.symm_apply_apply]
    exact aeval_pderiv_subst_system ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact det_jacobianAt_ne_zero ξ c hS

end AbcNumberFields.Relative.SystemOfState
