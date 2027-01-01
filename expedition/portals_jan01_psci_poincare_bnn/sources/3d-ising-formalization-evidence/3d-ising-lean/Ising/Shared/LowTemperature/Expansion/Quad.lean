import Ising.Shared.LowTemperature.Expansion.QuadCore

/-!
# The low-temperature obstruction: quadratic arithmetic (`LT-QUADRATIC-ARITHMETIC`)

`d(m) = ⌊m²/4⌋` satisfies `d(t) - d(t-1) = ⌊t/2⌋`, strict superadditivity `d(a) + d(b) + 2 ≤
d(a + b)` for `a, b ≥ 2`, and the capped convexity bound used in the differential argument.
The proofs are in `LowTQuadCore` (via the exact identity `4 d(m) + (m mod 2) = m²`).
-/

namespace Ising3D

/-- `d(t) - d(t - 1) = ⌊t/2⌋` for `t ≥ 1`. -/
theorem lowT_quad_diff (t : ℕ) (ht : 1 ≤ t) : lowT_d t = lowT_d (t - 1) + t / 2 :=
  lowTG_quad_diff t ht

/-- Strict superadditivity: `d(a) + d(b) + 2 ≤ d(a + b)` for `a, b ≥ 2`. -/
theorem lowT_quad_superadd (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    lowT_d a + lowT_d b + 2 ≤ lowT_d (a + b) :=
  lowTG_quad_superadd a b ha hb

/-- **Capped convexity.** If `R ≤ M`, every entry of `l` is at most `M` and `Σ l ≤ M + R`, then
`Σ d(l_j) ≤ d(M) + d(R)` (including the empty list and `M = 0`). -/
theorem lowT_quad_capped (M R : ℕ) (hR : R ≤ M) (l : List ℕ) (hl : ∀ x ∈ l, x ≤ M)
    (hsum : l.sum ≤ M + R) : (l.map lowT_d).sum ≤ lowT_d M + lowT_d R := by
  -- the hypothesis `R ≤ M` is not needed for this bound
  have _ := hR
  exact lowTG_quad_capped M R l hl hsum

end Ising3D
