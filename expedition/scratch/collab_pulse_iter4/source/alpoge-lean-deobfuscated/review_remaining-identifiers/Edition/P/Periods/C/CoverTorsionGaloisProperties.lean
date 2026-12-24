/- Reading edition
Shows torsion of a cover datum is defined over a finite set and that Frobenius-type
automorphisms at good reduction places act trivially on prime-to-p torsion.
-/

import P.Periods.G.GeneralPipelineStatements
import P.Periods.G.GoodReductionOutsideFinitelyManyPlaces
import P.Periods.I.InvariantThetaSystemsAndProjectiveCharts

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module ArithmeticThetaSystem ConcreteEstimates ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm CategoryTheory AlgebraicGeometry
open scoped Polynomial AlgebraicGeometry

namespace coverTorsionProperties

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {m g k : ℕ} {c : importedCharts A.X (Fin m)}
  {u : (Fin g → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))} {Z : ThetaCoordinateUniformization c u k}

theorem action_eq_of_torsion_fixed {X : ArithmeticThetaSystem g k (AbelianVarietyGalois.Invariant2 (e '' K))} (hX : Z.IsLaw2 X) {σ : AbelianVarietyGalois.Invariant2 (e '' K)}
    {s : absoluteGaloisGroup K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : GeometricPoint2 A, n • P = 0 → s • P = P)
    (y : RatCharSpace (Fin g) ⧸ X.lattice) (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  have tor : n • Z.cover (withTensor b) = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← withTensor_nsmul2, ← (hX.periods _)]
    exact ArithmeticThetaSystem.mem_periodLattice_iff5.2 ⟨_, (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy), rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, CoordinateFamily.map A e rfl P = Z.cover (withTensor b) :=
    Hypotheses.exists_geometric_torsion_lift (A := diagonalEqualizer.stepFiber.model5 A) (Hypotheses.torsion_card_of_geometric_torsion Torsion5.geometric_divisibility_and_torsion) rfl n₀ tor
  have fixed : s • P = P := h P (Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 A) e rfl
    ((map_nsmul (CoordinateFamily.map A e rfl) n P).trans ((congrArg (n • ·) hP).trans (tor.trans (map_zero (CoordinateFamily.map A e rfl)).symm))))
  refine (hX.action σ b b).2 ?_
  change (Z.cover (withTensor b)).schemeHom = specMap2 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover (withTensor b)).schemeHom
  rw [← hP]
  conv_lhs => rw [← fixed]
  change specMap2 e ≫ specMap2 (s.1 : AlgNumbers →+* AlgNumbers) ≫ P.schemeHom = specMap2 (σ.1 : ℂ →+* ℂ) ≫ specMap2 e ≫ P.schemeHom
  symm
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (specMap2 · ≫ P.schemeHom) (RingHom.ext hs)

end coverTorsionProperties

theorem cover_torsion_properties : coverTorsionProperties := by
  intro K _ A e m c U t u hu k Z X hX
  refine ⟨fun n n₀ => (Hypotheses.GeometricPointStabilizers.exists_common_finite_support (Hypotheses.GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion (diagonalEqualizer.stepFiber.model5 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E γ σ good frob hs n y hn hy => ?_⟩
  · obtain ⟨s, hs⟩ := ThetaArithmetic.T.exists_restriction_to_algebraic e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact coverTorsionProperties.action_eq_of_torsion_fixed hX hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · have n₀ : n ≠ 0 := by
      rintro rfl
      exact hn (dvd_zero _)
    exact coverTorsionProperties.action_eq_of_torsion_fixed hX hs n₀ (fun P hP => good γ ⟨E, frob⟩ n P (fun d => hn ((place_divides_iff_prime_dvd E n).1 d)) hP) y hy

end PeriodLatticeRealization.UniformExplicitBoundsForm
