/- Reading edition
Decomposes the target weight into integer multiples of constituent weights and shows that
adding the volume weight increments its multiplicity by one.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem mem_weight_span_of_generator {U : BranchedDomain X n} {B : X → ℝ} (h : U.IsLogSumOfSquares B) : U.IsAdmissibleFunction B :=
  Submodule.subset_span h

private theorem mem_weight_span_of_add_smul {U : BranchedDomain X n} {φ : X → ℝ} (c : ℝ) (hα : U.IsLogSumOfSquares U.α)
    (h : U.IsLogSumOfSquares (φ + c • U.α)) : U.IsAdmissibleFunction φ := by
  have hφ : φ = (φ + c • U.α) - c • U.α := by simp
  rw [hφ]
  exact Submodule.sub_mem _ (mem_weight_span_of_generator h) (Submodule.smul_mem _ c (mem_weight_span_of_generator hα))

private theorem is_principal_add_int_smul (hP : PrincipalWeightComparisonFacts) (U : BranchedDomain X n) {T : LocalChart3 X n} {φ φ' : X → ℝ}
    (e : ℤ) (h : T.ExistsRegularLift φ) (h' : T.ExistsRegularLift φ') : T.ExistsRegularLift (φ + (e : ℝ) • φ') :=
  ((hP n X U φ φ').2.1 T e).2 h h'

private theorem is_principal_zero (hP : PrincipalWeightComparisonFacts) (U : BranchedDomain X n) (T : LocalChart3 X n) : T.ExistsRegularLift 0 :=
  ((hP n X U 0 0).2.1 T 0).1

end Weights

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private theorem target_eq_integer_combination (A : BasicAtlas k K n) (P : RepresentsUpperLevels K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : BranchedDomain (ComplexPoint R) n) (c M j e r : ℕ) : target A P a U c M j e r =
      0 + ((M : ℤ) : ℝ) • weightedLogNorm A U c (monomialVolumeRatio A a) + ((-(j : ℤ) : ℤ) : ℝ) • P.logNormSq 0 + ((j : ℤ) : ℝ) • P.logNormSq 1 +
        ((-(e : ℤ) : ℤ) : ℝ) • P.logNormSq 4 + ((r : ℤ) : ℝ) • P.logOneAddNormSq := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  push_cast
  ring

private theorem volume_weight_add_target (A : BasicAtlas k K n) (P : RepresentsUpperLevels K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : BranchedDomain (ComplexPoint R) n) (c M j e r : ℕ) :
    weightedLogNorm A U c (monomialVolumeRatio A a) + target A P a U c M j e r = target A P a U c (M + 1) j e r := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem target_weight_of_principal_facts : TargetBoundsFromAnalyticCharts := by
  intro h principal exact finite base combinedStarData k K _ _ _ _ n c P A a l R U hMemAll hGlue hvol hlead hAdmissible hunit hNormProd
    hm B hn hMeasure hDetAux4 hGenAux
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨hVanish, hPowLe, N, b, T, kappa, ψ, σ, a₀, hBaseRelation, hRelations, hle, hle', hθ, hSmulPsiBound, hKappaBound, hT⟩ :=
    combinedStarData k K (n + 1) c P A a l R U hMemAll hGlue hvol hlead hAdmissible hunit hNormProd hm
  set κ := weightedLogNorm A U c (monomialVolumeRatio A a)
  have hNormProps : U.IsConnectedFiniteCover := hNormProd.regular8
  have hUProp : U.IsFiniteCover := hNormProps.1
  obtain ⟨-, -, -, -, -, -, hα, -, hAux⟩ := h.additionLawsExistIff.hData27 (n + 1) (ComplexPoint R) U hUProp
  have hcovers : IsAdaptedChartCover U T := hRelations.covers
  have hNonvanKappa : U.IsAdmissibleFunction κ := mem_weight_span_of_add_smul _ hα hKappaBound
  have hSmulPsiNonvanishing : U.IsAdmissibleFunction ((P.m : ℝ) • ψ) := mem_weight_span_of_add_smul _ hα hSmulPsiBound
  have hNonvanPsi : U.IsAdmissibleFunction ψ := by
    have hψ : ψ = (P.m : ℝ)⁻¹ • ((P.m : ℝ) • ψ) := by
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hψ]
    exact Submodule.smul_mem _ _ hSmulPsiNonvanishing
  have hThetaNonvanishing : U.IsAdmissibleFunction P.θ :=
    Submodule.sub_mem _ (mem_weight_span_of_generator (hVanish 2)) (mem_weight_span_of_generator (hVanish 3))
  have hMixRowsNonvanishing : ∀ v, U.IsAdmissibleFunction (U.mixRows ((P.m : ℝ) • ψ) κ v) := fun v =>
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_weight_span_of_generator hα))
      (Submodule.smul_mem _ _ hSmulPsiNonvanishing)) (Submodule.smul_mem _ _ hNonvanKappa)
  have hTargetNonvanishing : ∀ M j e r, U.IsAdmissibleFunction (target A P a U c M j e r) := fun M j e r =>
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hNonvanKappa)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (mem_weight_span_of_generator (hVanish 0)) (mem_weight_span_of_generator (hVanish 1)))))
      (Submodule.smul_mem _ _ (mem_weight_span_of_generator (hVanish 4)))) (Submodule.smul_mem _ _ (mem_weight_span_of_generator hPowLe))
  have hMixRowsPrincipal : ∀ v γ, (T γ).ExistsRegularLift (U.mixRows ((P.m : ℝ) • ψ) κ v) := by
    intro v γ
    have hCoordEq : U.mixRows ((P.m : ℝ) • ψ) κ v =
        0 + ((v.1 : ℤ) : ℝ) • U.α + ((v.2.1 : ℤ) : ℝ) • ((P.m : ℝ) • ψ) + ((v.2.2 : ℤ) : ℝ) • κ := by
      simp [BranchedDomain.mixRows]
    rw [hCoordEq]
    exact is_principal_add_int_smul principal U _ (is_principal_add_int_smul principal U _
      (is_principal_add_int_smul principal U _ (is_principal_zero principal U _) (hT γ).2.2.1) (hT γ).2.2.2.1)
      (hT γ).2.2.2.2.1
  have hTargetPrincipal : ∀ M j e r γ, (T γ).ExistsRegularLift (target A P a U c M j e r) := by
    intro M j e r γ
    have hγ := hT γ
    rw [target_eq_integer_combination]
    refine is_principal_add_int_smul principal U _ (is_principal_add_int_smul principal U _ (is_principal_add_int_smul principal U _
      (is_principal_add_int_smul principal U _ (is_principal_add_int_smul principal U _ (is_principal_zero principal U _)
      hγ.2.2.2.2.1) (hγ.2.2.2.2.2.2 0)) (hγ.2.2.2.2.2.2 1)) (hγ.2.2.2.2.2.2 4)) hγ.2.2.2.2.2.1
  have hContinuousImpl : ∀ Λ, ContinuousOn Λ U.Ω → (∀ γ, (T γ).ExistsRegularLift Λ) → B.SectionsAbsorbedByShift U κ Λ := fun Λ hΛ hInvariant =>
    h.admissible6 (n + 1) N (ComplexPoint R) U B T P.θ κ Λ (fun γ => a (b γ)) hNormProps hcovers (hAux κ hNonvanKappa).1 hΛ
      (fun γ => ⟨(hT γ).1, hInvariant γ, (hT γ).2.1⟩) hDetAux4
  have hStarData : B.IsPositivitySetup U ψ κ P.θ P.m :=
    { regular8 := hNormProps
      pos := hm
      bound := h.bound (n + 1) (ComplexPoint R) U B ψ hUProp hNonvanPsi
        (((principal (n + 1) (ComplexPoint R) U P.ψ ψ).2.2.2 hle').2.2 hle B hMeasure)
      thetaEstimate := h.thetaEstimate (n + 1) (ComplexPoint R) U B P.θ hUProp hThetaNonvanishing hDetAux4 hGenAux
      spanning2 := h.spanning2 (n + 1) N (ComplexPoint R) U B T P.θ (fun γ => a (b γ)) hNormProps hcovers (fun γ => (hT γ).1) hDetAux4
      free := ⟨c, hKappaBound, hSmulPsiBound⟩
      boundary := ⟨⟨P.logNormSq 2, P.logNormSq 3, hVanish 2, hVanish 3, rfl⟩, hθ⟩
      finite := finite (n + 1) N (ComplexPoint R) U T P.θ κ (fun γ => a (b γ)) hNormProps hcovers (hAux _ hThetaNonvanishing).1
        (hAux κ hNonvanKappa).1 (fun γ => ⟨(hT γ).1, (hT γ).2.1⟩)
      admissible6 := fun v => hContinuousImpl _ (hAux _ (hMixRowsNonvanishing v)).1 (hMixRowsPrincipal v)
      exact := ⟨_, fun v => exact (n + 1) _ N c (ComplexPoint R) U _ kappa T σ a₀ hNormProps hBaseRelation hRelations _ (hMixRowsNonvanishing v)
        (hMixRowsPrincipal v)⟩ }
  refine ⟨fun ε hε => ?_, fun M j e r => ⟨(hAux _ (hTargetNonvanishing M j e r)).1, ?_⟩⟩
  · have hpos := h.positive n P.m (ComplexPoint R) B U ψ κ P.θ hStarData ε hε
    obtain ⟨C, hC⟩ := hle'
    have hLeShift : U.Le (κ - ψ + ε • U.α) (κ - P.ψ + ε • U.α) :=
      ⟨C, fun x hx => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; linarith [hC x hx]⟩
    exact ((principal (n + 1) (ComplexPoint R) U _ _).2.2.2 hLeShift).2.1 hpos
  · rw [← volume_weight_add_target]
    exact base (n + 1) (ComplexPoint R) U B κ _ hUProp
      (hContinuousImpl _ (hAux _ (hTargetNonvanishing M j e r)).1 (hTargetPrincipal M j e r))

end ArithmeticCore.MilnorWood2.Cone
