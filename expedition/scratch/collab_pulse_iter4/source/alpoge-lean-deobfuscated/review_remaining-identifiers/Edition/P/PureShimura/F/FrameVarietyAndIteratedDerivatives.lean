/- Reading edition
Characterizes points of the Zariski closure over algebraic numbers via vanishing
polynomials, and proves locality and analyticity of iterated directional derivatives and
their Wronskian-type determinants.
-/

import P.PureShimura.A.AnalyticAlgebraicAuxiliaryStatements
import P.MixedShimura.G.GenericPointCriterionAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z
open MvPolynomial Filter Topology
open Siegel2.F (AlgNumbers definingIdealOver)
variable {κ κ' : Type} {η y : κ → ℂ} {s : ℕ}

lemma mem_frameVariety_iff : y ∈ combinedVector η ↔ ∀ Q : MvPolynomial κ AlgNumbers, aeval η Q = 0 → aeval y Q = 0 := by
  rw [combinedVector, definingIdealOver, zeroLocus_span]
  refine ⟨fun h Q e => ?_, fun h P ⟨a, e⟩ => ?_⟩
  · rw [← aeval_map_algebraMap ℂ] at e ⊢
    exact h _ ⟨MixedShimura2.FieldDegreeStatement.over_iff_exists_map_eq.2 ⟨Q, rfl⟩, e⟩
  · obtain ⟨Q, rfl⟩ := MixedShimura2.FieldDegreeStatement.over_iff_exists_map_eq.1 a
    rw [aeval_map_algebraMap]
    exact h Q ((aeval_map_algebraMap ℂ η Q).symm.trans e)
lemma self_mem_frameVariety : η ∈ combinedVector η := mem_frameVariety_iff.2 fun _ => id
lemma comp_mem_frameVariety (π : κ' → κ) (h : y ∈ combinedVector η) : y ∘ π ∈ combinedVector (η ∘ π) := mem_frameVariety_iff.2 fun Q e => by
  rw [← aeval_rename] at e ⊢
  exact mem_frameVariety_iff.1 h _ e
lemma aeval_rat_eq_zero_of_mem (h : y ∈ combinedVector η) (Q : MvPolynomial κ ℚ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap AlgNumbers] at e ⊢
  exact mem_frameVariety_iff.1 h _ e
lemma not_mem_definingIdeal {P : MvPolynomial κ ℂ} (h : y ∈ combinedVector η) (e : eval y P ≠ 0) : P ∉ definingIdealOver AlgNumbers η := fun m => e (h P m)
variable [Fintype κ] [Fintype κ'] {I : Fin s → κ} {β β' : smallCols s → κ → ℂ} {w : smallCols s}
lemma coefficientSpace.ev (h : coefficientSpace η I β w) : ∀ᶠ w' in 𝓝 w, coefficientSpace η I β w' := h.1.eventually_analyticAt.and h.2.eventually_nhds
lemma coefficientSpace.eventuallyEq_nhds_of_unique_germ (h : coefficientSpace η I β w) (u : ∀ᶠ y' in 𝓝 (β w), y' ∈ combinedVector η → y' = β' (y' ∘ I)) : β =ᶠ[𝓝 w] β' := by
  filter_upwards [h.2, h.1.continuousAt.eventually u] with z a b
  rw [b a.1, a.2]
lemma coefficientSpace.comp (π : κ' → κ) {I' : Fin s → κ'} (h : coefficientSpace η (π ∘ I') β w) : coefficientSpace (η ∘ π) I' (fun z => β z ∘ π) w :=
  ⟨analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h.1 (π j), h.2.mono fun _ a => ⟨comp_mem_frameVariety π a.1, a.2⟩⟩
lemma coefficientSpace.congr (h : coefficientSpace η I β w) (e : β =ᶠ[𝓝 w] β') : coefficientSpace η I β' w :=
  ⟨h.1.congr e, (h.2.and e).mono fun _ a => a.2 ▸ a.1⟩
variable {A : smallCols s → Fin s → smallCols s} {f f' : smallCols s → ℂ}
lemma iteratedDeriv_congr2 (e : f =ᶠ[𝓝 w] f') : ∀ l, saturation5 A l f =ᶠ[𝓝 w] saturation5 A l f'
  | [] => e
  | a :: l => (iteratedDeriv_congr2 e l).fderiv.mono fun p h => congrArg (fun T : smallCols s →L[ℂ] ℂ => T (A p a)) h
lemma DerivBounded.congr {i : ℕ} {x : ℝ} (h : DerivBounded A i f w x) (e : f =ᶠ[𝓝 w] f') : DerivBounded A i f' w x := fun l hl =>
  (iteratedDeriv_congr2 e l).self_of_nhds ▸ h l hl
lemma congr_eventually {i : ℕ} {g g' : MultiIndex2 s i → smallCols s → ℂ} (e : ∀ μ, g μ =ᶠ[𝓝 w] g' μ) : generalizedWronskian A g w = generalizedWronskian A g' w :=
  congrArg Matrix.det (Matrix.ext fun _ μ => (iteratedDeriv_congr2 (e μ) _).self_of_nhds)
lemma analyticAt_iteratedDeriv (a : AnalyticAt ℂ A w) (h : AnalyticAt ℂ f w) : ∀ l, AnalyticAt ℂ (saturation5 A l f) w
  | [] => h
  | b :: l => ((ContinuousLinearMap.id ℂ (smallCols s →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ (analyticAt_iteratedDeriv a h l).fderiv
      (analyticAt_pi_iff.1 a b)
lemma analyticAt_wronskian {i : ℕ} {g : MultiIndex2 s i → smallCols s → ℂ} (a : AnalyticAt ℂ A w) (h : ∀ μ, AnalyticAt ℂ (g μ) w) : AnalyticAt ℂ (generalizedWronskian A g) w := by
  unfold generalizedWronskian
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_iteratedDeriv a (h _) _)

end PureShimura2.Z
