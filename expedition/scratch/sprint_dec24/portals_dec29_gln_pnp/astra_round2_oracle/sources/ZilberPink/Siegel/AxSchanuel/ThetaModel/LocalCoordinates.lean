import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
set_option autoImplicit false
namespace SiegelZilberPink.AxSchanuelOnArc

open Module Topology

variable {g : ℕ}

private theorem sym_isSymm (z : SymmetricCoordinateSpace g) : (sym z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sym, Matrix.of_apply]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
  · obtain rfl := le_antisymm h2 h1
    rfl
  · simp only [h1, h2, dite_true, dite_false]
  · simp only [h1, h2, dite_true, dite_false]
  · exact absurd (le_total i j) (by tauto)

private theorem sym_add_smul (v z : SymmetricCoordinateSpace g) (t : ℂ) : sym v + t • sym z = sym (v + t • z) := by
  ext i j
  simp only [sym, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> rfl

private theorem sym_apply_of_le (z : SymmetricCoordinateSpace g) (p : UpperTriangleIndex g) : sym z p.1.1 p.1.2 = z p := by
  simp [sym, p.2]

private theorem exists_index_forall_eq_zero {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (φ : ι → Dual ℂ (κ → ℂ)) (h : ∀ z : κ → ℂ, (∀ i, φ i z = 0) → z = 0) :
    ∃ f : κ → ι, ∀ z : κ → ℂ, (∀ p, φ (f p) z = 0) → z = 0 := by
  let T : (κ → ℂ) →ₗ[ℂ] ι → ℂ := LinearMap.pi φ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z fun i => congrFun hz i
  have hspan : Submodule.span ℂ (Set.range φ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ => ?_
    obtain ⟨χ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT ψ
    have hχ : T.dualMap χ = ∑ i, χ (fun j => if i = j then 1 else 0) • φ i := by
      refine LinearMap.ext fun z => ?_
      simp [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ χ (T z), T, mul_comm]
    rw [hχ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨μ, a, -, hs, hli⟩ := exists_linearIndependent' ℂ φ
  let B : Basis μ ℂ (Dual ℂ (κ → ℂ)) := Basis.mk hli (by rw [hs, hspan])
  let e : μ ≃ κ := B.indexEquiv (Pi.basisFun ℂ κ).dualBasis
  refine ⟨fun p => a (e.symm p), fun z hz => ?_⟩
  have hB : ∀ k, Dual.eval ℂ (κ → ℂ) z (B k) = 0 := fun k => by
    simpa [B] using hz (e k)
  have h0 : Dual.eval ℂ (κ → ℂ) z = 0 := B.ext fun k => by simpa using hB k
  exact (forall_dual_apply_eq_zero_iff ℂ z).mp fun ψ => by
    simpa using LinearMap.congr_fun h0 ψ

theorem M3_of_holds : M3_of := by
  intro _ hM0c g M 𝒯 hL c₀ v hv h0
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  let N : LevelCharacteristic g M → SymmetricCoordinateSpace g → ℂ := fun c y => thetaNull₂ M (sym y) c
  have hA : ∀ c, AnalyticAt ℂ (N c) v := fun c => (hM0c g fun i => ((c i : ℕ) : ℚ) / M).1.1 v hv
  have hR : ∀ c, DifferentiableAt ℂ (fun y => ratio M c₀ (sym y) c) v := fun c => by
    simp only [ratio, div_eq_mul_inv]
    exact (hA c).differentiableAt.mul ((hA c₀).differentiableAt.inv h0)
  have hker : ∀ z : SymmetricCoordinateSpace g, (∀ c, fderiv ℂ (fun y => ratio M c₀ (sym y) c) v z = 0) → z = 0 := by
    intro z hz
    let ℓ : ℂ → SymmetricCoordinateSpace g := fun t => v + t • z
    have hℓ : HasDerivAt ℓ z 0 := by
      simpa [ℓ] using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add v
    have hℓ0 : ℓ 0 = v := by simp [ℓ]
    have hN0 : HasDerivAt (fun t => N c₀ (ℓ t)) (fderiv ℂ (N c₀) v z) 0 :=
      (hA c₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ hℓ0.symm
    have hsym : sym z = 0 := by
      refine hB.immersionCondition (sym v) hv (sym z) (fderiv ℂ (N c₀) v z / N c₀ v) (sym_isSymm z) fun c => ?_
      have hRℓ : HasDerivAt (fun t => ratio M c₀ (sym (ℓ t)) c) 0 0 := by
        have := (hR c).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ hℓ0.symm
        rw [hz c] at this
        exact this
      have hev : (fun t => N c (ℓ t)) =ᶠ[𝓝 0] fun t => ratio M c₀ (sym (ℓ t)) c * N c₀ (ℓ t) :=
        (hN0.continuousAt.eventually_ne (by simpa [hℓ0, N] using h0)).mono fun t ht =>
          (div_mul_cancel₀ _ ht).symm
      have hNc := (hRℓ.mul hN0).congr_of_eventuallyEq hev
      have hfun : (fun t : ℂ => thetaNull₂ M (sym v + t • sym z) c) = fun t => N c (ℓ t) := by
        funext t
        simp only [N, ℓ, sym_add_smul]
      rw [hfun, hNc.deriv, hℓ0]
      simp only [N, ratio]
      field_simp
      ring
    funext p
    rw [← sym_apply_of_le z p, hsym]
    rfl
  obtain ⟨f, hf⟩ := exists_index_forall_eq_zero
    (fun c => (fderiv ℂ (fun y => ratio M c₀ (sym y) c) v : SymmetricCoordinateSpace g →ₗ[ℂ] ℂ)) hker
  refine ⟨f, ?_⟩
  rw [fderiv_pi fun p => hR (f p)]
  refine (injective_iff_map_eq_zero _).mpr fun z hz => hf z fun p => ?_
  simpa using congrFun hz p

end SiegelZilberPink.AxSchanuelOnArc
