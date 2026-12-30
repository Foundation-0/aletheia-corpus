module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointGeneric
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointStatements
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.EtaleRelations

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.EffSharp.Adjunction (subst RelativeLift)
open Fintype (card)
open SheetAtPointGeneric SheetAtPointParts
open AbcNumberFields.V.EffSharp.Adjunction (EtaleRelativeOf.ht_nonneg)

namespace SheetAtPointJoint

theorem subst_rename_map {γ ι κ F : Type} [CommRing F] (c : γ → F) (f : ι → κ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (rename (Sum.map id f) P) = rename f (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k <;> simp [subst, hp]

theorem jointEtale : JointEtale := by
  intro σ _ _ r 𝓛 x V A hAt
  classical
  have hT : ∀ i, Sum.inl (𝓛.e i) ∈ Finset.univ.map (free 𝓛) := fun i =>
    Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hTl : ∀ i, Sum.inl i ∈ Finset.univ.map (free 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [free]
  have hTr : ∀ k, Sum.inr k ∉ Finset.univ.map (free 𝓛) := fun k => by simp [free]
  have hsysl : ∀ i, subst 𝓛.c (system 𝓛 (.inl i)) = rename Sum.inl (subst 𝓛.c (𝓛.R i)) := fun i =>
    subst_rename_map _ _ _
  have hρval : ∀ (y : σ ⊕ Fin r → ℚ) (P : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ),
      aeval y (subst 𝓛.c P) = evalAt 𝓛.c y P := fun y P => by
    exact (evalAt_algebraMap (S := ℚ) 𝓛.c y P).symm
  refine ⟨?_, fun v hvT hv => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [hsysl, aeval_rename]
      exact hAt.etale.1 i (by rwa [← hTl])
    · beta_reduce
      exact (hρval x _).trans (hAt.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine hAt.etale.2 (v ∘ Sum.inl) (fun l hl => hvT _ ((hTl l).2 hl)) (fun i hi => ?_)
    have h := hv (.inl i) (by rwa [hTl])
    beta_reduce at h ⊢
    rw [hsysl, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst 𝓛.c (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) ℚ) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst 𝓛.c (𝓛.ρ j)))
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

end SheetAtPointJoint
end AbcNumberFields.V.Four
