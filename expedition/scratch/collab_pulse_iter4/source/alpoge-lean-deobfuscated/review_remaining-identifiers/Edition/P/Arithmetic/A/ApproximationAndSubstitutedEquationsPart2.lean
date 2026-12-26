/- Reading edition
Rewrites evaluation after parameter substitution and uses the approximation hypothesis to
establish the required condition on the indexed polynomial equations.
-/

import P.Arithmetic.R.RationalTangentSystemRegularityPart2
import P.Vojta.L.LiftedRegularSystemsPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.RationalTangentConditions
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.V.FourPointHypotheses.LiftedRegularity (subst_rename_sum_map)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt)

private theorem aeval_subst_eq_eval_split {γ ι F : Type} [Field F] (c : γ → F) (y : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval y (subst c P) = evaluationHom2 c y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, evaluationHom2]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    simp only [subst, map_mul, aeval_X, hp]
    rcases k with k | k <;> simp [evaluationHom2]

theorem substituted_equations_of_approx : RationalTangentRegularity := by
  intro F _ _ σ _ _ r 𝓛 c₀ x V A hA
  classical
  have hInlMemIff : ∀ i, Sum.inl i ∈ Finset.univ.map (leftIndexEmbedding 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [leftIndexEmbedding]
  have hInrNotMem : ∀ k, Sum.inr k ∉ Finset.univ.map (leftIndexEmbedding 𝓛) := fun k => by simp [leftIndexEmbedding]
  have hSubstInl : ∀ i, subst c₀ (jacobianMatrix 𝓛 (.inl i)) = rename Sum.inl (subst c₀ (𝓛.R i)) := fun i =>
    subst_rename_sum_map _ _ _
  refine ⟨?_, fun v hVMem hVProperty => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [hSubstInl, aeval_rename]
      exact hA.etale.1 i (by rwa [← hInlMemIff])
    · beta_reduce
      exact (aeval_subst_eq_eval_split c₀ x _).trans (hA.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine hA.etale.2 (v ∘ Sum.inl) (fun l hl => hVMem _ ((hInlMemIff l).2 hl)) (fun i hi => ?_)
    have h := hVProperty (.inl i) (by rwa [hInlMemIff])
    beta_reduce at h ⊢
    rw [hSubstInl, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) F := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst c₀ (𝓛.ρ j)))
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

end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
