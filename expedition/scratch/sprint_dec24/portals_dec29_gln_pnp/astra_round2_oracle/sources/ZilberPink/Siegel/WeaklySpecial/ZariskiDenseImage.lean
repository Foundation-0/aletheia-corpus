import Mathlib
import ZilberPink.Siegel.SiegelMethodStatements
import ZilberPink.Siegel.WeaklySpecial.HolomorphicContDiff
set_option autoImplicit false

namespace SiegelZilberPink

open MvPolynomial Filter Topology

private theorem exists_injective_coordinates {m : ℕ} {κ : Type} [Fintype κ]
    (L : (Fin m → ℂ) →ₗ[ℂ] (κ → ℂ)) (hL : Function.Injective L) :
    ∃ j : Fin m → κ, ∀ w : Fin m → ℂ, (∀ i, L w (j i) = 0) → w = 0 := by
  classical
  let v : κ → Module.Dual ℂ (Fin m → ℂ) := fun k => (LinearMap.proj k).comp L
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' ℂ v
  have hker : ∀ w : Fin m → ℂ, (∀ k, v k w = 0) → w = 0 := by
    intro w hw
    apply hL
    rw [map_zero]
    funext k
    exact hw k
  have hcoann : (Submodule.span ℂ (Set.range v)).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_dualCoannihilator] at hw
    exact hker w fun k => hw _ (Submodule.subset_span ⟨k, rfl⟩)
  have hfin := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℂ (Set.range v))
  rw [hcoann, finrank_bot, add_zero, Module.finrank_fin_fun] at hfin
  have : Finite ι := Finite.of_injective a ha
  have := Fintype.ofFinite ι
  have hcard : Fintype.card ι = m := by
    rw [← finrank_span_eq_card hli, hspan, hfin]
  let e : Fin m ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => a (e i), fun w hw => hker w fun k => ?_⟩
  have hk : v k ∈ Submodule.span ℂ (Set.range (v ∘ a)) := hspan ▸ Submodule.subset_span ⟨k, rfl⟩
  have hle : Submodule.span ℂ (Set.range (v ∘ a)) ≤ LinearMap.ker (Module.Dual.eval ℂ _ w) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective t
    exact hw i
  exact hle hk

theorem zariskiDense_image_of_injective_derivative : A9 := by
  intro m κ _ f r hr hf hinj
  have hball : Metric.ball (0 : Fin m → ℂ) r ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hr
  have hC : ContDiffAt ℂ 1 f 0 :=
    (holomorphicContDiff_holds m κ f _ Metric.isOpen_ball hf).contDiffAt hball
  obtain ⟨j, hj⟩ :=
    exists_injective_coordinates ((fderiv ℂ f 0 : (Fin m → ℂ) →L[ℂ] (κ → ℂ)) : (Fin m → ℂ) →ₗ[ℂ] (κ → ℂ)) hinj
  let pr : (κ → ℂ) →L[ℂ] (Fin m → ℂ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j i)
  let g : (Fin m → ℂ) → Fin m → ℂ := fun w i => f w (j i)
  have hg : HasStrictFDerivAt g (pr.comp (fderiv ℂ f 0)) 0 :=
    pr.hasStrictFDerivAt.comp 0 (hC.hasStrictFDerivAt one_ne_zero)
  have hM : Function.Injective (pr.comp (fderiv ℂ f 0)) :=
    (injective_iff_map_eq_zero _).2 fun w hw => hj w fun i => by simpa [pr] using congrFun hw i
  have hrange : (pr.comp (fderiv ℂ f 0)).range = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective
      (f := (pr.comp (fderiv ℂ f 0) : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ))) hM)
  have himg : g '' Metric.ball 0 r ∈ 𝓝 (g 0) := by
    rw [← hg.map_nhds_eq_of_surj hrange]
    exact image_mem_map hball
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 himg
  refine ⟨j, fun P hP => ?_⟩
  refine MvPolynomial.funext_set (fun i => Metric.ball (g 0 i) ε)
    (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hε)) fun y hy => ?_
  rw [map_zero]
  have hy' : y ∈ Metric.ball (g 0) ε := by rwa [ball_pi _ hε]
  obtain ⟨w, hw, rfl⟩ := hsub hy'
  exact hP w hw

end SiegelZilberPink
