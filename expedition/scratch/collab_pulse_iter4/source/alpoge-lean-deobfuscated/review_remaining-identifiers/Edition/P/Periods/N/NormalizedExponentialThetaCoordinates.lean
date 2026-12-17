/- Reading edition
Establishes the lattice condition for the kernel of a normalized exponential and
constructs theta functions representing its values in the given projective charts.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.C.CyclotomicAndPeriodGaloisActions
import P.Periods.T.ThetaUniformizationAndProjectiveFibres
import P.AdditionalResults.G.GluingNormalizedThetaRepresentatives

namespace PeriodLatticeRealization.ConcreteEstimates.ThetaUniformizationExists

open Transcendence.K AbelianVarietyGalois Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {σ : K →+* ℂ} {m g : ℕ} {U : A.X.left.Opens}

theorem normalized_exponential_ker_lattice {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ CoordinateFamily A σ} (hu : IsNormalizedExponential t u) :
    ThetaArithmetic.T.IsFullLattice2 u.ker :=
  Hypotheses.exponential_kernel_is_lattice K (diagonalEqualizer.stepFiber.model5 A) U t σ u ⟨hu.1, hu.2, hu.3, hu.4⟩

theorem exists_theta_coordinates {t : Fin g → Γ(A.X.left, U)} {u : (Fin g → ℂ) →+ CoordinateFamily A σ} (c : importedCharts A.X (Fin m))
    (hu : IsNormalizedExponential t u) (hΛ : ThetaArithmetic.T.IsFullLattice2 u.ker) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ), ThetaArithmetic.T.AuxIndex2 u.ker H ϑ ∧
      ∀ z, c.IsChartCoordinates (u z).schemeHom (ϑ z) := by
  classical
  have mem_range_eval_of_supported_on_comp : ∀ z j, ⊤ ≤ (u z).schemeHom ⁻¹ᵁ c.domain j → ev (u z).schemeHom (c.domain j) (c.ratio j j) = 1 := by
    intro z j h
    rw [c.ratio_self2 j]
    simp [ev, h]
  let R : Set (Fin g → ℂ) → ((Fin g → ℂ) → Fin m → ℂ) → Prop := fun W q => ∃ j,
    W = {z | ⊤ ≤ (u z).schemeHom ⁻¹ᵁ c.domain j} ∧ q = fun z i => ev (u z).schemeHom (c.domain j) (c.ratio j i)
  let co : Torsion5.ProjectiveCoordCover A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have hDomainCover : ∀ x, ∃ j, ⊤ ≤ (u x).schemeHom ⁻¹ᵁ c.domain j := fun x => by
    obtain ⟨y, j, hj, -⟩ := co.exists_coords_of_local_ring (u x).schemeHom
    exact ⟨j, hj⟩
  have hKerProp : ThetaArithmetic.T.IsLocalThetaSystem u.ker R := by
    refine ⟨fun x => ?_, fun W q k => ?_, fun W q W' q' k k' => ?_, fun l hl W q k => ?_⟩
    · obtain ⟨j, hj⟩ := hDomainCover x
      exact ⟨_, _, hj, j, rfl, rfl⟩
    · obtain ⟨j, rfl, rfl⟩ := k
      refine ⟨(hu.holomorphic _ (c.ratio j j)).1, differentiableOn_pi.2 fun i => (hu.holomorphic _ (c.ratio j i)).2,
        fun z hz => Filter.Eventually.frequently ?_⟩
      filter_upwards [(hu.holomorphic _ (c.ratio j j)).1.mem_nhds hz] with y hy e
      have := congrFun e j
      rw [mem_range_eval_of_supported_on_comp y j hy] at this
      exact one_ne_zero this
    · obtain ⟨j, rfl, rfl⟩ := k
      obtain ⟨j', rfl, rfl⟩ := k'
      refine ⟨fun z => ev (u z).schemeHom (c.domain j') (c.ratio j' j),
        (hu.holomorphic _ (c.ratio j' j)).2.mono Set.inter_subset_right, fun z hz => funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]
      exact c.ratio_mul ℂ (u z).schemeHom j j' i hz.1 hz.2
    · obtain ⟨j, rfl, rfl⟩ := k
      have e : ∀ z, u (z + l) = u z := fun z => by
        rw [map_add, (AddMonoidHom.mem_ker).1 hl, add_zero]
      exact ⟨j, by ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, e], by funext z; simp only [e]⟩
  obtain ⟨H, ϑ, hHSpec, hThetaSpec⟩ := hKerProp.doubleLowerThreshold hΛ
  refine ⟨H, ϑ, hHSpec, fun z => ?_⟩
  obtain ⟨j, hj⟩ := hDomainCover z
  obtain ⟨d, d0, hd⟩ := hThetaSpec _ _ ⟨j, rfl, rfl⟩ z hj
  have e : ϑ z j = d := by
    rw [hd, Pi.smul_apply, smul_eq_mul, mem_range_eval_of_supported_on_comp z j hj, mul_one]
  refine ⟨j, hj, e ▸ d0.isUnit, fun i => ?_⟩
  rw [e, hd, Pi.smul_apply, smul_eq_mul]

end PeriodLatticeRealization.ConcreteEstimates.ThetaUniformizationExists
