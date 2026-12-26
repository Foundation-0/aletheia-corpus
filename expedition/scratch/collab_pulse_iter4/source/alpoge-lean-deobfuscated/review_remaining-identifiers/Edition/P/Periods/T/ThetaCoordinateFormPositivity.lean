/- Reading edition
Uses uniqueness of points with given projective coordinates and the absence of nonzero
complex lines in a discrete subgroup to establish positive definiteness of the theta
matrix.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.T.ThetaUniformizationAndProjectiveFibres
import P.AdditionalResults.T.ThetaGrowthAndHermitianPositivity

namespace PeriodLatticeRealization.ConcreteEstimates.ThetaUniformizationExists

open Transcendence.K AbelianVarietyGalois Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {σ : K →+* ℂ} {m g : ℕ}

private def toProjectiveCoordCover2 (c : importedCharts A.X (Fin m)) : Torsion5.ProjectiveCoordCover A.X (Fin m) :=
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem eq_of_same_chart_coordinates {c : importedCharts A.X (Fin m)} {P Q : CoordinateFamily A σ} {x : Fin m → ℂ}
    (h : c.IsChartCoordinates P.schemeHom x) (k : c.IsChartCoordinates Q.schemeHom x) : P = Q :=
  CoordinateFamily.ext (congrArg (·.left) (Torsion5.ProjectiveCoordCover.FieldInequalityAt.ext (toProjectiveCoordCover2 c) (P := P.hom) (Q := Q.hom) h k))

open Filter Topology in
private theorem eq_zero_of_complex_line_in_discrete {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : DiscreteTopology Λ) {v : Fin g → ℂ}
    (hm : ∀ s : ℂ, s • v ∈ Λ) : v = 0 := by
  have o : IsOpen {s : ℂ | s • v = 0} := by
    have := (discreteTopology_iff_isOpen_singleton_zero.1 hΛ).preimage
      (f := fun s : ℂ => (⟨s • v, hm s⟩ : Λ)) (by fun_prop)
    convert this using 1
    ext s
    simp [Subtype.ext_iff]
  obtain ⟨s, hs, s0⟩ : ∃ s : ℂ, s • v = 0 ∧ s ≠ 0 :=
    have hn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s • v = 0 := nhdsWithin_le_nhds (o.mem_nhds (by simp))
    (hn.and self_mem_nhdsWithin).exists
  exact (smul_eq_zero.1 hs).resolve_left s0

theorem riemannForm_posDef {u : (Fin g → ℂ) →+ CoordinateFamily A σ} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}
    (c : importedCharts A.X (Fin m)) (hΛ : ThetaArithmetic.T.IsFullLattice2 u.ker) (hTheta31 : ThetaArithmetic.T.AuxIndex2 u.ker H ϑ)
    (co : ∀ z, c.IsChartCoordinates (u z).schemeHom (ϑ z)) : H.PosDef := by
  have h₀ : ϑ ≠ 0 := fun e => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [e]; rfl)
  obtain ⟨hKernel, -, hk⟩ := hTheta31.scaled_adjoint_product_nonneg hΛ h₀
  have hu : ∀ v, H *ᵥ v = 0 → u v = 0 := fun v hWitness => by
    have e : ϑ v = ϑ 0 := by simpa using hk v hWitness 0
    have k : c.IsChartCoordinates (u v).schemeHom (ϑ 0) := by rw [← e]; exact co v
    rw [← map_zero u]
    exact eq_of_same_chart_coordinates k (co 0)
  have hWitness : ∀ v, H *ᵥ v = 0 → v = 0 := fun v hWitness =>
    eq_zero_of_complex_line_in_discrete hΛ.1 fun s => hu _ (by rw [mulVec_smul, hWitness, smul_zero])
  exact posDef_iff_dotProduct_mulVec.2 ⟨hKernel.isHermitian, fun v v0 =>
    (hKernel.dotProduct_mulVec_nonneg v).lt_of_ne' fun e => v0 (hWitness v (hKernel.dotProduct_mulVec_zero_iff.1 e))⟩

end PeriodLatticeRealization.ConcreteEstimates.ThetaUniformizationExists
