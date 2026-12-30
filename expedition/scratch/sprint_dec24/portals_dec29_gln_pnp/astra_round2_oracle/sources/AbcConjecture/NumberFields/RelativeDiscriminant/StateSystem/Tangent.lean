import AbcConjecture.NumberFields.RelativeDiscriminant.StateSystem.Defs

noncomputable section
namespace AbcNumberFields.Relative.SystemOfState
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.Relative.StateSystemCalculus
open AbcNumberFields.V.EffSharp.Adjunction (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : Locus (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem sum_pderiv_X {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem coordDeriv_X_inr {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x w : ι → k) (n : ι) :
    coordDeriv c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [coordDeriv, pderiv_X, Pi.single_apply]

theorem coordDeriv_lift (c : 𝓛.γ → k) (w : Coords 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    coordDeriv c (point 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, evalAt c a (pderiv (.inr m) P) * ∑ l, aeval (point 𝓛 a ξ) (pderiv l (coord 𝓛 a ξ m)) * w l := by
  classical
  have hv : (fun n => evalAt c (point 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coord 𝓛 a ξ l)) n : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [evalAt_eq_aeval]
    exact evalAt_lift_vars 𝓛 a ξ c
  rw [lift, coordDeriv_aeval, hv, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, coordDeriv_X_inl, mul_zero, Finset.sum_const_zero, zero_add,
    coordDeriv_rename_inr, evalAt_eq_aeval]

theorem sum_pderiv_coord_tangent {v : Matrix (Fin 𝓛.s) (Fin d) k} (hv : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (point 𝓛 a ξ) (pderiv l (coord 𝓛 a ξ m)) * tangent 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coord_e, sum_pderiv_X, hv]
    rfl
  · rw [coord_notFree 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, dependentVar, sum_pderiv_X, tangent, Sum.elim_inr,
      Equiv.apply_symm_apply, extraTangent]

theorem evalAt_pderiv_rename_inr (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    evalAt c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) = aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, evalAt_eq_aeval, aeval_rename]
  rfl

theorem coordDeriv_system_tangent (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k} (hv : IsTangentBasis 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : Extra 𝓛 a ξ) : coordDeriv c (point 𝓛 a ξ) (tangent 𝓛 a ξ v i) (system 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [system, coordDeriv_lift]
    simp only [sum_pderiv_coord_tangent ξ hv.1]
    exact hv.2 i u.1 u.2
  · rw [system, coordDeriv_sub, coordDeriv_one, dependentVar, rename_X, coordDeriv_X_inr]
    simp [tangent, extraTangent]
  · rw [system, coordDeriv_sub, coordDeriv_lift, dependentVar, rename_X, coordDeriv_X_inr]
    simp only [sum_pderiv_coord_tangent ξ hv.1, evalAt_pderiv_rename_inr]
    simp [tangent, extraTangent]

end AbcNumberFields.Relative.SystemOfState
