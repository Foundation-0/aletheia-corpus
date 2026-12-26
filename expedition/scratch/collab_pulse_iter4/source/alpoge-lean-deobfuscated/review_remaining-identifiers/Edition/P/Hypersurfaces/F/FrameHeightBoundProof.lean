/- Reading edition
Combines a height estimate for weighted models with frames over valuation rings and
algebraic independence to prove a height bound for scaled coordinates, splitting on
whether the number of parameters is zero.
-/

import P.Hypersurfaces.H.HypersurfaceReductionAssembly
import P.Hypersurfaces.H.HomogeneousRepresentationsAndRatioHeights

open MvPolynomial ArithmeticCore ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2

namespace SmoothHypersurfaces2

theorem HomogeneousRepresentationsAndHeights.eval2 (hSpecialize7 : weightedSimplex) {K : Type} [Field K] [CharZero K] {p m : ℕ} {τ : Fin p → K} {f : K} {Y : ImportedModel ℚ K} {Δ : ImportedLogarithmicSpecialAck.WeightedEquationSystem Y} {j : Fin Δ.count}
    {U : ValuationSubring K → Prop} (w0 : Δ.weight j = 0) (alt : ∀ O, Over ℚ O → U O ∨ ∃ w, Δ.IsLocalEquationValue O j w ∧ O.valuation w < 1) (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (hAtZero3 : f ≠ 0) (fr : ∀ O, Over ℚ O → ∃ ρ, Frame ℚ O {z | U O → O.valuation z = 1} τ ρ ∧ ∀ i, f * one2 τ i * ρ ^ m ∈ O) :
    Δ.HasIndependentRegularPowers m τ fun i => f * one2 τ i := by
  refine ⟨p0, (hSpecialize7 ℚ K p m τ f).1 ind hAtZero3, fun i O o => ?_⟩
  obtain ⟨ρ, a, b⟩ := fr O o
  obtain ⟨t, c, z, c1, hcSpec, e⟩ := (hSpecialize7 ℚ K p m τ (f * one2 τ i)).2 O _ ρ o a (b i)
  have l : ∀ a, O.valuation (c a) ^ Δ.level ≤ 1 := fun a => pow_le_one' ((O.valuation_le_one_iff _).2 (c1 a)) _
  rcases alt O o with g | g
  · exact ⟨t, c, z, fun _ _ _ => none, fun a e i => (hcSpec a e i).2 g, fun a => (l a).trans_eq (by simp), e⟩
  · exact ⟨t, c, z, fun _ _ _ => some j, fun _ _ _ => Or.inr ⟨w0, g⟩, fun a => (l a).trans_eq (by simp [w0]), e⟩

theorem frame_height_bound_proof : ImportedLogarithmicSpecialAck.ProjectiveHeightBound → weightedSimplex → BoundaryModelHeightBound → LogFrameSpecializationHeightBound := by
  intro hBoundsPull hSpecialize7 gammaOrbit K ι _ _ _ s p m x ψ τ f gaussValuation chartReciprocalCoord ind hAtZero3 fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ a => a.elim0⟩⟩
  obtain ⟨Y, Δ, j, π, hjSpec, hπ, w0, alt, -, badLocus⟩ := gammaOrbit K ι s x ψ gaussValuation chartReciprocalCoord
  obtain ⟨e, q, c, c0, hq⟩ := HomogeneousRepresentationsAndHeights.forms2 Y.x_zero Y.coordinatesGenerateField fun i => f * one2 τ i
  obtain ⟨G, g, -, hgPreimage, h⟩ := hBoundsPull ℚ K Y Δ p m e τ _ q c (HomogeneousRepresentationsAndHeights.eval2 hSpecialize7 w0 alt p0 ind hAtZero3 fr) hq 1 one_pos
  obtain ⟨u, w, u0, hw, t⟩ := HomogeneousRepresentationsAndHeights.pull hjSpec hπ c0 hAtZero3 (fun i => (hq i).2) hgPreimage
  refine ⟨u, w, u0, hw, fun r => ?_⟩
  obtain ⟨C, h⟩ := h r
  refine ⟨2 * m * r + |C|, fun F _ _ y N hr hy on n good a => ?_⟩
  obtain ⟨t1, t2, htFirstSpec, -, htSecondSpec⟩ := t F y _ rfl on n
  have b := badLocus F y N hy on good
  rw [hr] at b
  rw [htSecondSpec]
  exact HomogeneousRepresentationsAndHeights.bound (h F hr _ ⟨t1, fun P _ _ => t2 P⟩ htFirstSpec) b a

end SmoothHypersurfaces2
