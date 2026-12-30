import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part04

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma analyticAt_functional_siegelComplexStructure {g : ℕ} (hJ : MatrixAnalyticOnNhd ℝ (SiegelComplexStructureOfCoords (g := g)) (HS g)) (α : ℂ → SymmetricCoordinateSpace g)
    (u : ℂ) (hα : AnalyticAt ℂ α u) (hu : α u ∈ HS g) (φ : Mat g ℝ →ₗ[ℝ] ℝ) :
    AnalyticAt ℝ (fun z => φ (SiegelComplexStructureOfCoords (α z))) u := by
  classical
  have hα' : AnalyticAt ℝ α u := hα.restrictScalars (𝕜 := ℝ)
  have hent : ∀ i j, AnalyticAt ℝ (fun z => SiegelComplexStructureOfCoords (α z) i j) u := fun i j =>
    (hJ i j (α u) hu).comp hα'
  have hexp : (fun z => φ (SiegelComplexStructureOfCoords (α z))) =
      fun z => ∑ i, ∑ j, SiegelComplexStructureOfCoords (α z) i j * φ (Matrix.single i j 1) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (SiegelComplexStructureOfCoords (α z))]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hexp]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (hent i j).mul analyticAt_const

theorem T3_of_holds : T3_of := by
  intro j1 j3 a4a g α Δ L hΔ hα hmaps u2 hu2 hN hL hev
  have hJ : MatrixAnalyticOnNhd ℝ (SiegelComplexStructureOfCoords (g := g)) (HS g) := (j3 g).2.1
  have hdiff : ∀ u ∈ Δ, SiegelComplexStructureOfCoords (α u) - SiegelComplexStructureOfCoords (α u2) ∈ L := by
    intro u hu
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).1 fun φ hφ => ?_
    have hφL : ∀ x ∈ L, φ x = 0 := fun x hx => (Submodule.mem_dualAnnihilator φ).1 hφ x hx
    have han : AnalyticOnNhd ℝ (fun z => φ (SiegelComplexStructureOfCoords (α z)) - φ (SiegelComplexStructureOfCoords (α u2))) Δ := fun z hz =>
      (analyticAt_functional_siegelComplexStructure hJ α z (hα z hz) (hmaps hz) φ).sub analyticAt_const
    have hzero : (fun z => φ (SiegelComplexStructureOfCoords (α z)) - φ (SiegelComplexStructureOfCoords (α u2))) =ᶠ[𝓝 u2] 0 := by
      filter_upwards [hev] with z hz
      simp [← map_sub, hφL _ hz]
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu2 hzero hu
    simpa [← map_sub] using this
  have hnorm : ∀ u ∈ Δ, Normal (SiegelComplexStructureOfCoords (α u)) L := by
    intro u hu a ha
    have hd := hdiff u hu
    have key : SiegelComplexStructureOfCoords (α u) * a - a * SiegelComplexStructureOfCoords (α u) =
        (SiegelComplexStructureOfCoords (α u2) * a - a * SiegelComplexStructureOfCoords (α u2)) +
          ((SiegelComplexStructureOfCoords (α u) - SiegelComplexStructureOfCoords (α u2)) * a - a * (SiegelComplexStructureOfCoords (α u) - SiegelComplexStructureOfCoords (α u2))) := by
      noncomm_ring
    rw [key]
    exact L.add_mem (hN a ha) (hL _ hd a ha)
  have hsq : ∀ u ∈ Δ, SiegelComplexStructureOfCoords (α u) * SiegelComplexStructureOfCoords (α u) = -1 := fun u hu =>
    ((j1 g (sym (α u)) (hmaps hu)).2.1).1
  have hcont : ContinuousOn (fun u => SiegelComplexStructureOfCoords (α u)) Δ := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    intro u hu
    exact (hJ i j (α u) (hmaps hu)).continuousAt.comp
      ((hα u hu).restrictScalars (𝕜 := ℝ)).continuousAt |>.continuousWithinAt
  intro u hu
  exact ⟨hnorm u hu, hdiff u hu,
    a4a g ℂ Δ (fun u => SiegelComplexStructureOfCoords (α u)) L hΔ hcont (fun x hx => ⟨hsq x hx, hnorm x hx⟩) u hu u2 hu2⟩

end SiegelZilberPink.AxSchanuelOnArc
