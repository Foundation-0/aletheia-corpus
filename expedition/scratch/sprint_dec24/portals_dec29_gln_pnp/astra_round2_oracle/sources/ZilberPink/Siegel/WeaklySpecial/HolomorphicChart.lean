import Mathlib
import ZilberPink.Siegel.SiegelMethodStatements
import ZilberPink.Siegel.WeaklySpecial.BoundedModel
import ZilberPink.Siegel.WeaklySpecial.TangentSlice
import ZilberPink.Siegel.WeaklySpecial.SliceChart
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix

private lemma differentiableAt_finsetProd {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (x : E) (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_det {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) :
    DifferentiableAt ℂ (fun w => (F w).det) x := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (differentiableAt_const _).mul
    (differentiableAt_finsetProd _ (fun i w => F w (σ i) i) x fun i _ => hF _ _)

private lemma differentiableAt_adjugate {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine differentiableAt_det (fun w => (F w).updateRow j (Pi.single i 1)) x fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hF a b

private lemma differentiableAt_inv_apply {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (hdet : (F x).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((differentiableAt_det F x hF).inv hdet).mul (differentiableAt_adjugate F x hF i j)

theorem exists_holomorphicChart_weaklySpecial : A3 := by
  intro g 𝔩 τ₀ hN
  have h₀ : τ₀ ∈ siegel g := hN.1
  obtain ⟨hco, hunco, hco0, hconv, ⟨O, hO, hdisc⟩, hcoc, -⟩ := L6_holds g τ₀ h₀
  obtain ⟨-, -, -, h7⟩ := L7_holds g τ₀ h₀
  obtain ⟨hsl, -, hrank, -⟩ := h7 𝔩 hN
  let b : Module.Basis (Fin (md 𝔩 τ₀)) ℂ (slice 𝔩 τ₀) := Module.finBasisOfFinrankEq ℂ _ hrank
  let E : (Fin (md 𝔩 τ₀) → ℂ) →ₗ[ℂ] Pt g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let E' : (Fin (md 𝔩 τ₀) → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ E)
  have hE' : ∀ w, E' w = E w := fun w => rfl
  have hEmem : ∀ w, E w ∈ slice 𝔩 τ₀ := fun w => (b.equivFun.symm w).2
  have hEinj : Function.Injective E := Subtype.val_injective.comp b.equivFun.symm.injective
  have hEcont : Continuous E := E'.continuous
  have hEsymm : ∀ w, (E w).IsSymm := fun w => ((hsl _).1 (hEmem w)).1
  have hEd : ∀ w (i j : Fin g), DifferentiableAt ℂ (fun w => E w i j) w := fun w i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 E'.differentiableAt i) j
  have hD : E ⁻¹' disc τ₀ = E ⁻¹' O := by
    ext w
    simp [hdisc, hEsymm w]
  have hDo : IsOpen (E ⁻¹' disc τ₀) := hD ▸ hEcont.isOpen_preimage _ hO
  have hD0 : (0 : Fin (md 𝔩 τ₀) → ℂ) ∈ E ⁻¹' disc τ₀ := by
    show E 0 ∈ disc τ₀
    rw [map_zero, ← hco0]
    exact (hco τ₀ h₀).1
  have hdiff : ∀ w ∈ E ⁻¹' disc τ₀,
      DifferentiableAt ℂ (fun w (i j : Fin g) => siegelChartInverse τ₀ (E w) i j) w := by
    intro w hw
    rw [differentiableAt_pi]
    intro i
    rw [differentiableAt_pi]
    intro j
    simp only [siegelChartInverse, Matrix.add_apply]
    exact (differentiableAt_const _).add (differentiableAt_inv_apply
      (fun w => (τ₀ - bar τ₀)⁻¹ + E w) w (fun a c => (differentiableAt_const _).add (hEd w a c))
      (hunco (E w) hw).2.2 i j)
  have hdet₀ : (τ₀ - bar τ₀).det ≠ 0 := by
    intro h
    have := (hunco (E 0) hD0).2.2
    rw [map_zero, add_zero, Matrix.det_nonsing_inv, h, Ring.inverse_zero] at this
    exact this rfl
  refine ⟨E ⁻¹' disc τ₀, fun w => siegelChartInverse τ₀ (E w),
    ⟨hDo, hconv.linear_preimage (E.restrictScalars ℝ), hD0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show siegelChartInverse τ₀ (E 0) = τ₀
    rw [map_zero, ← hco0]
    exact (hco τ₀ h₀).2
  · exact fun w hw => (hdiff w hw).differentiableWithinAt
  · ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hu := hunco (E w) hw
      exact (L8_holds g 𝔩 τ₀ hN _ hu.1).2 (by rw [hu.2.1]; exact hEmem w)
    · intro hτ
      have hτs : τ ∈ siegel g := hτ.1
      have hsτ := (L8_holds g 𝔩 τ₀ hN τ hτs).1 hτ
      have hE : E (b.equivFun ⟨co τ₀ τ, hsτ⟩) = co τ₀ τ := by simp [E]
      refine ⟨b.equivFun ⟨co τ₀ τ, hsτ⟩, ?_, ?_⟩
      · show E _ ∈ disc τ₀
        rw [hE]
        exact (hco τ hτs).1
      · show siegelChartInverse τ₀ (E _) = τ
        rw [hE]
        exact (hco τ hτs).2
  · obtain ⟨F, hF⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hEinj)
    refine ⟨fun τ => F (co τ₀ τ), (LinearMap.continuous_of_finiteDimensional F).comp_continuousOn hcoc,
      fun w hw => ?_⟩
    show F (co τ₀ (siegelChartInverse τ₀ (E w))) = w
    rw [(hunco (E w) hw).2.1]
    exact LinearMap.congr_fun hF w
  · let ψ : (Fin g → Fin g → ℂ) → (Fin g → Fin g → ℂ) := fun X i j =>
      ((Matrix.of X - bar τ₀)⁻¹ - (τ₀ - bar τ₀)⁻¹) i j
    have hΦ0 : (fun (i j : Fin g) => siegelChartInverse τ₀ (E 0) i j) = τ₀ := by
      rw [map_zero, ← hco0, (hco τ₀ h₀).2]
    have hψd : DifferentiableAt ℂ ψ (fun (i j : Fin g) => siegelChartInverse τ₀ (E 0) i j) := by
      rw [differentiableAt_pi]
      intro i
      rw [differentiableAt_pi]
      intro j
      simp only [ψ, Matrix.sub_apply]
      refine DifferentiableAt.sub ?_ (differentiableAt_const _)
      refine differentiableAt_inv_apply (fun X => Matrix.of X - bar τ₀) _ (fun a c => ?_) ?_ i j
      · simp only [Matrix.sub_apply, Matrix.of_apply]
        exact DifferentiableAt.sub (by fun_prop) (differentiableAt_const _)
      · rw [hΦ0]
        exact hdet₀
    have hcomp : ψ ∘ (fun w (i j : Fin g) => siegelChartInverse τ₀ (E w) i j) =ᶠ[nhds 0] E' := by
      filter_upwards [hDo.mem_nhds hD0] with w hw
      show (co τ₀ (siegelChartInverse τ₀ (E w)) : Fin g → Fin g → ℂ) = E w
      rw [(hunco (E w) hw).2.1]
    have key : (fderiv ℂ ψ (fun (i j : Fin g) => siegelChartInverse τ₀ (E 0) i j)).comp
        (fderiv ℂ (fun w (i j : Fin g) => siegelChartInverse τ₀ (E w) i j) 0) = E' := by
      rw [← fderiv_comp 0 hψd (hdiff 0 hD0), hcomp.fderiv_eq, E'.fderiv]
    intro v v' h
    have := congrArg (fderiv ℂ ψ (fun (i j : Fin g) => siegelChartInverse τ₀ (E 0) i j)) h
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, key] at this
    exact hEinj this

end SiegelZilberPink
