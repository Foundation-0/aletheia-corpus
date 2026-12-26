/- Reading edition
Uses analyticity of selected coordinates along an arc to show normality, local membership
and polarization rank conditions for a Lie closed real subspace propagate over a
preconnected domain.
-/

import Mathlib
import P.Siegel.L.LieAlgebraBoundAssembly

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

private lemma selected_coords_deriv_along_arc {g : ℕ} (hIndexJ : matrixAnalyticOn ℝ (imagPartMatrix (g := g)) (heightSubmodule g)) (α : ℂ → Point3 g)
    (u : ℂ) (hα : AnalyticAt ℂ α u) (hu : α u ∈ heightSubmodule g) (φ : MatrixFamily g ℝ →ₗ[ℝ] ℝ) :
    AnalyticAt ℝ (fun z => φ (imagPartMatrix (α z))) u := by
  classical
  have hα' : AnalyticAt ℝ α u := hα.restrictScalars (𝕜 := ℝ)
  have hEntryAnalyticAt : ∀ i j, AnalyticAt ℝ (fun z => imagPartMatrix (α z) i j) u := fun i j =>
    (hIndexJ i j (α u) hu).comp hα'
  have hPhiEntryExpansion : (fun z => φ (imagPartMatrix (α z))) =
      fun z => ∑ i, ∑ j, imagPartMatrix (α z) i j * φ (Matrix.single i j 1) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (imagPartMatrix (α z))]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hPhiEntryExpansion]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (hEntryAnalyticAt i j).mul analyticAt_const

theorem lie_condition_propagates_along_arc : CommutatorStabilityPropagationFromInputs := by
  intro hFirstCond hCubic hDerivationInput g α Δ L hΔ hα hmaps basePoint hu2 hN hL hEval
  have hIndexJ : matrixAnalyticOn ℝ (imagPartMatrix (g := g)) (heightSubmodule g) := (hCubic g).2.1
  have hdiff : ∀ u ∈ Δ, imagPartMatrix (α u) - imagPartMatrix (α basePoint) ∈ L := by
    intro u hu
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).1 fun φ hφ => ?_
    have hPhiVanishesOnL : ∀ x ∈ L, φ x = 0 := fun x hx => (Submodule.mem_dualAnnihilator φ).1 hφ x hx
    have han : AnalyticOnNhd ℝ (fun z => φ (imagPartMatrix (α z)) - φ (imagPartMatrix (α basePoint))) Δ := fun z hz =>
      (selected_coords_deriv_along_arc hIndexJ α z (hα z hz) (hmaps hz) φ).sub analyticAt_const
    have hPhiDiffEventuallyZero : (fun z => φ (imagPartMatrix (α z)) - φ (imagPartMatrix (α basePoint))) =ᶠ[𝓝 basePoint] 0 := by
      filter_upwards [hEval] with z hz
      simp [← map_sub, hPhiVanishesOnL _ hz]
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu2 hPhiDiffEventuallyZero hu
    simpa [← map_sub] using this
  have hnorm : ∀ u ∈ Δ, IsCommutatorStable (imagPartMatrix (α u)) L := by
    intro u hu a ha
    have hd := hdiff u hu
    have key : imagPartMatrix (α u) * a - a * imagPartMatrix (α u) =
        (imagPartMatrix (α basePoint) * a - a * imagPartMatrix (α basePoint)) +
          ((imagPartMatrix (α u) - imagPartMatrix (α basePoint)) * a - a * (imagPartMatrix (α u) - imagPartMatrix (α basePoint))) := by
      noncomm_ring
    rw [key]
    exact L.add_mem (hN a ha) (hL _ hd a ha)
  have hsq : ∀ u ∈ Δ, imagPartMatrix (α u) * imagPartMatrix (α u) = -1 := fun u hu =>
    ((hFirstCond g (sym (α u)) (hmaps hu)).2.1).1
  have hcont : ContinuousOn (fun u => imagPartMatrix (α u)) Δ := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    intro u hu
    exact (hIndexJ i j (α u) (hmaps hu)).continuousAt.comp
      ((hα u hu).restrictScalars (𝕜 := ℝ)).continuousAt |>.continuousWithinAt
  intro u hu
  exact ⟨hnorm u hu, hdiff u hu,
    hDerivationInput g ℂ Δ (fun u => imagPartMatrix (α u)) L hΔ hcont (fun x hx => ⟨hsq x hx, hnorm x hx⟩) u hu basePoint hu2⟩

end Siegel2.AnalyticUniformization
