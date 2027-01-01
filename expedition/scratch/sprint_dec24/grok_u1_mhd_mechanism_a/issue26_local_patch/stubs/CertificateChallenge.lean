-- Local spec only. Insert in namespace Breakdown, immediately before `end Breakdown`
-- (mirror CertificateChallenge.lean:222). Line 221 is blank. `theorem certificate_orbit`
-- is line 219 and its `sorry` is line 220. Do not apply to repos/navier-stokes/.
-- BreakdownOnSpace is already in scope through `import Challenge`.

theorem certificate_breakdown_on_space (h : CertificateHypothesis) : BreakdownOnSpace := by
  sorry
