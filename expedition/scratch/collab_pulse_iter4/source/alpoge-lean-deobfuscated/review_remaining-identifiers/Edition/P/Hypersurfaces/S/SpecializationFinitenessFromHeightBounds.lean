/- Reading edition
Combines a height finiteness criterion, a weighted simplex result and polynomial
evaluation bounds to establish the specialization conclusion, treating zero and positive
dimensions separately.
-/

import P.Hypersurfaces.F.FrameHeightBoundProof

open MvPolynomial ArithmeticCore ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2

namespace SmoothHypersurfaces2

theorem specialization_of_height_finiteness : ImportedLogarithmicSpecialAck.FiniteIntegralRatioImage → weightedSimplex → BoundaryModelHeightBound → ValuationFrameSpecialization := by
  intro hBoundsPull hMulEqZeroOfRange gammaOrbit K ι _ _ _ s p m x ψ τ f gaussValuation chartReciprocalCoord ind hIsometryModFour fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ _ _ _ _ => Set.subsingleton_of_subsingleton.finite⟩
  obtain ⟨Y, Δ, j, π, hPiNeZero, hπ, baseIndicator, alt, one_le_valuation_unit_div_pow, -⟩ := gammaOrbit K ι s x ψ gaussValuation chartReciprocalCoord
  obtain ⟨e, q, c, c0, hq⟩ := HomogeneousRepresentationsAndHeights.forms2 Y.x_zero Y.coordinatesGenerateField fun i => f * one2 τ i
  obtain ⟨G, g, -, hgSpec, h⟩ := hBoundsPull ℚ K Y Δ p m e τ _ q c ⟨∅, eq_top_iff.2 fun a _ => IntermediateField.algebraMap_mem _ a⟩ (HomogeneousRepresentationsAndHeights.eval2 hMulEqZeroOfRange baseIndicator alt p0 ind hIsometryModFour fr) c0 hq
  obtain ⟨u, w, u0, hw, t⟩ := HomogeneousRepresentationsAndHeights.pull hPiNeZero hπ c0 hIsometryModFour (fun i => (hq i).2) hgSpec
  refine ⟨u, w, u0, hw, fun F _ _ T fg => (h F T fg).subset ?_⟩
  rintro v ⟨y, on, n, good, hvEq⟩
  obtain ⟨t1, t2, hAdSumTriple, hZilberPink, hAllStatements⟩ := t F y _ rfl on n
  exact ⟨_, ⟨t1, fun P _ _ => t2 P⟩, hAdSumTriple, one_le_valuation_unit_div_pow F T y on good, fun i => by rw [hvEq, hAllStatements, div_mul_cancel₀ _ hZilberPink]⟩

end SmoothHypersurfaces2
