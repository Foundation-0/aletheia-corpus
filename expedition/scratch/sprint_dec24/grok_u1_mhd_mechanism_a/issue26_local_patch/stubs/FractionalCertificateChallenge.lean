-- Local spec only. Insert in namespace Breakdown, after `end SteadyCert` and before
-- `end Breakdown` (mirror FractionalCertificateChallenge.lean:339-341).
-- Do not apply to repos/navier-stokes/. The name must stay Breakdown.fractional_certificate_breakdown,
-- not Breakdown.SteadyCert.fractional_certificate_breakdown.

theorem fractional_certificate_breakdown (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    (h : SteadyCert.FracCertificateHypothesis α) :
    FractionalBreakdownOnSpace α ∧ FractionalBreakdownOnTorus α := by
  sorry
