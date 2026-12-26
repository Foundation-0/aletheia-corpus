/- Reading edition
Combines ordered levels with local coordinate descent, canonical height hypotheses,
bounded equality expansions, and supplementary inputs to derive a further reduction
statement.
-/

import P.SpecialPoints.P.PeriodRepresentationCountingBounds
import P.SpecialPoints.U.UniformBoundsForImportedModels
import P.SpecialPoints.H.HomogeneousFormsAndCoordinateEstimates
import P.SpecialPoints.T.TowerBoundsForUniformCoordinates

set_option autoImplicit false
namespace PureShimuraBounds2.FinitenessProof.ChartBounds
open PureShimura2

theorem allFunctions (lv : PureShimura2.F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates) (exists_bezout_on_zero_locus : B.HasBoundedEqualityExpansion) (n1 : Siegel2.F.hNPos4) (a : UniformExplicitBoundsForm) (b : OrderedLevels) : uniformBoundsForModels :=
    fun n L J M s m scaleChain M0 hMono l r θ ζ weightedMonomial => by
  have hModelMono := F.TowerBounds.imported_model_mono weightedMonomial (le_ackermann_bound s)
  have e : Eqns2 L J θ M fun ω => ackermannBound2 (ω + s) := fun Γ u v S => by
    have k : ∀ W, S = orbitSet Γ W → orbitSet (level2 L J M) S = S := by
      rintro W rfl
      exact HasLocalProductExpansion.orbit_eq_saturation.2 fun γ h => HasLocalProductExpansion.orbit_eq_saturation.1 (HasLocalProductExpansion.orbit_is_invariant_family (D := ⟨n, L, J, m⟩) le_rfl W) γ (u h)
    obtain ⟨p, q⟩ := (b n L J M s m scaleChain M0 hMono l r θ ζ weightedMonomial).2 Γ (Q.admissible_of_index (D := ⟨n, L, J, m⟩) lv M0 u v) S
    exact ⟨fun ω c => c.elim fun _ z => Eq.subst (motive := CutOutOverIntegers2 L J θ _) (k _ z.2.2) (p ω c), fun V W o c => c.1.1.elim fun _ z =>
      Eq.subst (motive := fun Z => Comp2 L J Γ W (V ∩ Z)) (k _ z.2.2) (q V W o c)⟩
  exact ⟨a n L J M s m scaleChain M0 hMono l r θ ζ weightedMonomial, e, Q.H.htSpec (D := ⟨n, L, J, m⟩) lv fr ho coordForm exists_bezout_on_zero_locus n1 scaleChain.1 M0 hModelMono (a n L J M (ackermannBound2 s) m
    ⟨scaleChain.1.trans (le_ackermann_bound s), fun i j k => (scaleChain.2 i j k).trans (by exact_mod_cast le_ackermann_bound s)⟩ M0 hMono (l.trans (le_ackermann_bound s)) r θ ζ hModelMono) e⟩
end PureShimuraBounds2.FinitenessProof.ChartBounds
