import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.Components
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointEtale

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Four.SheetAtPointParts
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.V.Four.SheetAtPointJoint (subst_rename_map)
open AbcNumberFields.Relative (At)

private theorem aeval_subst_eq_evalAt {γ ι F : Type} [Field F] (c : γ → F) (y : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval y (subst c P) = evalAt c y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, evalAt]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    simp only [subst, map_mul, aeval_X, hp]
    rcases k with k | k <;> simp [evalAt]

theorem jointEtale : JointEtale := by
  intro F _ _ σ _ _ r 𝓛 c₀ x V A hAt
  classical
  have hTl : ∀ i, Sum.inl i ∈ Finset.univ.map (free 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [free]
  have hTr : ∀ k, Sum.inr k ∉ Finset.univ.map (free 𝓛) := fun k => by simp [free]
  have hsysl : ∀ i, subst c₀ (system 𝓛 (.inl i)) = rename Sum.inl (subst c₀ (𝓛.R i)) := fun i =>
    subst_rename_map _ _ _
  refine ⟨?_, fun v hvT hv => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [hsysl, aeval_rename]
      exact hAt.etale.1 i (by rwa [← hTl])
    · beta_reduce
      exact (aeval_subst_eq_evalAt c₀ x _).trans (hAt.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine hAt.etale.2 (v ∘ Sum.inl) (fun l hl => hvT _ ((hTl l).2 hl)) (fun i hi => ?_)
    have h := hv (.inl i) (by rwa [hTl])
    beta_reduce at h ⊢
    rw [hsysl, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) F := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst c₀ (𝓛.ρ j)))
    have hM : M.det ≠ 0 := by
      have h := hAt.jacobian_ne
      rw [jacobian, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
      exact h
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun j => ?_)
    have h := hv (.inr j) (hTr j)
    beta_reduce at h
    rw [Fintype.sum_sum_type] at h
    simp only [show ∀ l, v (.inl l) = 0 from fun l => congrFun hl l, zero_mul, Finset.sum_const_zero,
      zero_add] at h
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact congrFun hl l
  · exact congrFun hr l

end AbcNumberFields.Extra.Points.ComponentAtPointOf
