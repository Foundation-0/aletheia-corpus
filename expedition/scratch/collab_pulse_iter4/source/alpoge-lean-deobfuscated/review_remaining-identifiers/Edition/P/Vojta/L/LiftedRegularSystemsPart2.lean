/- Reading edition
Shows that substituting parameters commutes with renaming variables and uses this to prove
that lifted data satisfy the regular system condition at the corresponding point.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatementsPart2
public import P.Vojta.G.GenericRootSpecializationPart2
public import P.Vojta.R.RationalTangentAndSpanningConditionsPart2
public import P.Vojta.C.CoordinateRelationsFromPolynomialKernelsPart4

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst RegularSystemExtension)
open Fintype (card)
open GenericSpecialization RationalTangentConditions
open ArithmeticCore.V.Main7.SubstMap (RegularPointHeightFromSmallSolutions.ht_nonneg)

namespace LiftedRegularity

theorem subst_rename_sum_map {γ ι κ F : Type} [CommRing F] (c : γ → F) (f : ι → κ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (rename (Sum.map id f) P) = rename f (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k <;> simp [subst, hp]

theorem substituted_equations_of_approx : RationalTangentRegularity := by
  intro σ _ _ r 𝓛 x V A hA
  classical
  have hT : ∀ i, Sum.inl (𝓛.e i) ∈ Finset.univ.map (leftIndexEmbedding 𝓛) := fun i =>
    Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hInlMemIff : ∀ i, Sum.inl i ∈ Finset.univ.map (leftIndexEmbedding 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [leftIndexEmbedding]
  have hInrNotMem : ∀ k, Sum.inr k ∉ Finset.univ.map (leftIndexEmbedding 𝓛) := fun k => by simp [leftIndexEmbedding]
  have hSubstInl : ∀ i, subst 𝓛.c (jacobianMatrix 𝓛 (.inl i)) = rename Sum.inl (subst 𝓛.c (𝓛.R i)) := fun i =>
    subst_rename_sum_map _ _ _
  have hEvalSpec3 : ∀ (y : σ ⊕ Fin r → ℚ) (P : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ),
      aeval y (subst 𝓛.c P) = evaluationHom2 𝓛.c y P := fun y P => by
    exact (eval_params_vars_eq_aeval_subst2 (S := ℚ) 𝓛.c y P).symm
  refine ⟨?_, fun v hVMem hVProperty => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [hSubstInl, aeval_rename]
      exact hA.etale.1 i (by rwa [← hInlMemIff])
    · beta_reduce
      exact (hEvalSpec3 x _).trans (hA.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine hA.etale.2 (v ∘ Sum.inl) (fun l hl => hVMem _ ((hInlMemIff l).2 hl)) (fun i hi => ?_)
    have h := hVProperty (.inl i) (by rwa [hInlMemIff])
    beta_reduce at h ⊢
    rw [hSubstInl, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst 𝓛.c (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) ℚ) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst 𝓛.c (𝓛.ρ j)))
    have hM : M.det ≠ 0 := by
      have h := hA.isGood2
      rw [jacobian5, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
      exact h
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun j => ?_)
    have h := hVProperty (.inr j) (hInrNotMem j)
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

end LiftedRegularity
end ArithmeticCore.V.FourPointHypotheses
