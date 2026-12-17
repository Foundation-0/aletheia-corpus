/- Reading edition
Builds a form fiber model from a frame reduction with adjoint representations of
sesquilinear forms, and concludes that every dimension admits such a model on a finite
coordinate space.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates
import P.Varieties.E.ExteriorFrameReductionModel

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.OperatorModel
open Module Complex
open scoped ComplexConjugate

theorem ExteriorFockRepresentation.form_model_of_frame_reduction {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
    [FiniteDimensional ℂ (E n →L[ℝ] ℂ)] (hSesqSwap : ∀ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, ∃ Q : V →L⋆[ℂ] V →L[ℂ] ℂ, ∀ u v, Q u v = q v u)
    {e : (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {c : Dual ℂ (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {o : V} (p : ExteriorFockRepresentation.IsFockRepresentation e c o) : Nonempty (FormFiberModel n V) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : (E n →L[ℝ] ℂ) →ₗ⋆[ℂ] (E n →L[ℝ] ℂ), ∀ ξ, κ ξ = conjForm ξ :=
    ⟨{ toFun := conjForm
       map_add' := fun x y => ContinuousLinearMap.ext fun z => map_add (starRingEnd ℂ) (x z) (y z)
       map_smul' := fun a x => ContinuousLinearMap.ext fun z => map_mul (starRingEnd ℂ) a (x z) }, fun _ => rfl⟩
  have hConjApply : ∀ ξ y, κ ξ y = conj (ξ y) := fun ξ y => by
    rw [hκ]
    rfl
  have hInvol : ∀ ξ, κ (κ ξ) = ξ := fun ξ => ContinuousLinearMap.ext fun y => by rw [hConjApply, hConjApply, conj_conj]
  have hCoordApply : ∀ (j : Fin n) (y : E n), coordProj2 j y = y j := fun _ _ => rfl
  obtain ⟨ev, hEvApply⟩ : ∃ ev : E n → Dual ℂ (E n →L[ℝ] ℂ), ∀ X ξ, ev X ξ = ξ X :=
    ⟨fun X => { toFun := fun ξ => ξ X, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, α j ξ = 1 / 2 * (ξ (Pi.single j 1) - I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) - I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, hEvApply, hEvApply, smul_eq_mul, smul_eq_mul]⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, β j ξ = 1 / 2 * (ξ (Pi.single j 1) + I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) + I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, hEvApply, hEvApply, smul_eq_mul, smul_eq_mul]⟩
  have h1 : ∀ j k, α j (coordProj2 k) = if k = j then 1 else 0 := fun j k => by
    rw [hα, hCoordApply, hCoordApply, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have h2 : ∀ j k, β j (κ (coordProj2 k)) = if k = j then 1 else 0 := fun j k => by
    rw [hβ, hConjApply, hConjApply, hCoordApply, hCoordApply, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [map_one, conj_I, mul_neg, I_mul_I]
      ring
    · rw [map_zero]
      ring
  have h3 : ∀ j k, β j (coordProj2 k) = 0 := fun j k => by
    rw [hβ, hCoordApply, hCoordApply, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have dec : ∀ ξ : E n →L[ℝ] ℂ, ξ = ∑ j, (α j ξ • coordProj2 j + β j ξ • κ (coordProj2 j)) := fun ξ => ContinuousLinearMap.ext fun y => by
    rw [ExteriorFockRepresentation.split ξ y, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hα, hβ, hConjApply, hCoordApply, smul_eq_mul, smul_eq_mul]
  obtain ⟨q, hBoundedDef, hScalarsFormula, hEvalAdNeg, hTensor⟩ := p.exists_hermitian_form_of_dual_bases κ hInvol coordProj2 α β h1 h2 h3 dec
  obtain ⟨Q, hQ⟩ := hSesqSwap q
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : End ℂ V →ₐ[ℂ] (V →L[ℂ] V), ∀ X u, Ψ X u = X u := ⟨(End.toContinuousLinearMap V).toAlgHom, fun _ _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e' : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V, ∀ ξ, e' ξ = Ψ (e ξ) :=
    ⟨LinearMap.toContinuousLinearMap (Ψ.toLinearMap ∘ₗ e), fun _ => rfl⟩
  have eval_comp_aeval : ∀ X Y, ev (X + Y) = ev X + ev Y := fun X Y => LinearMap.ext fun ξ => by rw [LinearMap.add_apply, hEvApply, hEvApply, hEvApply, map_add]
  have hEvSmul : ∀ (r : ℝ) X, ev (r • X) = (r : ℂ) • ev X := fun r X => LinearMap.ext fun ξ => by
    rw [LinearMap.smul_apply, hEvApply, hEvApply, map_smul, real_smul, smul_eq_mul]
  have hCastSmul : ∀ (r : ℝ) (Y : V →L[ℂ] V), (r : ℂ) • Y = r • Y := fun r Y => ContinuousLinearMap.ext fun u => Complex.coe_smul r (Y u)
  obtain ⟨i', hi⟩ : ∃ i' : E n →L[ℝ] V →L[ℂ] V, ∀ X, i' X = Ψ (c (ev X)) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun X => Ψ (c (ev X))
        map_add' := fun X Y => by rw [eval_comp_aeval, map_add, map_add]
        map_smul' := fun r X => by rw [hEvSmul, map_smul, map_smul, hCastSmul, RingHom.id_apply] }, fun _ => rfl⟩
  have g : ∀ A : E n →L[ℝ] E n, ∃ F : End ℂ V, F o = o ∧ ∀ ξ u, F (e ξ u) = e (ξ ∘L A) (F u) := fun A =>
    p.univ V (e ∘ₗ { toFun := fun ξ => ξ ∘L A, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }) (fun ξ => p.wedge_anticomm (ξ ∘L A)) o
  choose Γ g1 g2 using g
  have hProdEq : (List.ofFn fun j => e' (coordProj2 j)).prod o = ((List.ofFn coordProj2).map e).prod o := by
    rw [← hΨ, map_list_prod, List.map_ofFn, List.map_ofFn]
    exact congrArg (fun f : Fin n → V →L[ℂ] V => (List.ofFn f).prod o) (funext fun j => he (coordProj2 j))
  refine ⟨⟨e', i', o, fun A => Ψ (Γ A), Q, fun ξ ζ => ?_, fun X Y => ?_, fun ξ X => ?_, fun X => ?_, fun S a b => ?_, fun A => ?_,
    fun A ξ => ?_, fun ξ u v => ?_, fun X u v => ?_, fun u v => ?_, ?_⟩⟩
  · rw [he, he, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, ExteriorFockRepresentation.swap p.wedge_anticomm, map_zero]
  · rw [hi, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, ExteriorFockRepresentation.swap p.cc, map_zero]
  · have k : e ξ * c (ev X) + c (ev X) * e ξ = ξ X • 1 := LinearMap.ext fun u => by
      rw [LinearMap.add_apply, End.mul_apply, End.mul_apply, p.eCommute, hEvApply, add_sub_cancel]
      rfl
    rw [he, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, k, map_smul, map_one]
  · rw [hi, hΨ, p.co]
  · exact p.cyc S a fun ξ u m => by
      have := b ξ u m
      rwa [he, hΨ] at this
  · rw [hΨ, g1]
  · have k : Γ A * e ξ = e (ξ ∘L A) * Γ A := LinearMap.ext (g2 A ξ)
    rw [he, he, ← map_mul Ψ, ← map_mul Ψ, k]
  · rw [hQ, hQ, he, he, hΨ, hΨ, hBoundedDef, ← hκ, hInvol]
  · rw [hQ, hQ, hi, hΨ, hΨ, hScalarsFormula (ev X) (ev X) fun ξ => by rw [hEvApply, hEvApply, hConjApply, conj_conj]]
  · rw [hQ, hQ, hEvalAdNeg]
  · rw [hQ, hProdEq, hTensor]

theorem form_models_exist_proof : FormModelsExist := fun n => by
  have : FiniteDimensional ℂ (E n →L[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  obtain ⟨m, e, c, o, p⟩ := ExteriorFockRepresentation.exists_fockRepresentation (E n →L[ℝ] ℂ)
  exact ⟨m, ExteriorFockRepresentation.form_model_of_frame_reduction ExteriorFockRepresentation.exists_continuous_flip_sesqForm p⟩

end ProjectiveVarieties2.OperatorModel
