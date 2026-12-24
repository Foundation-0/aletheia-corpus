/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open Filter
open scoped Topology

namespace HW

variable (E : WeierstrassCurve ℚ)

/-- Rank of E(ℚ) (cardinal-valued so we need not assume finite generation).
`Point` includes the point at infinity. -/
noncomputable def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

/-- The Euler factor at a rational prime; using mathlib's local polynomial over ℚₚ,
which uses a minimal Weierstrass model, Frobenius trace by point counting in
good reduction, and split multiplicative / multiplicative reduction tests in
bad reduction. -/
noncomputable def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

/-- The Euler product in its half-plane of absolute convergence. -/
def Euler (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

/-- L is the Hasse–Weil L-function: entire continuation of the actual Euler product. -/
def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ Euler E L

def Estimate (L : ℂ → ℂ) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in 𝓝[>] 0, c < x * (logDeriv L (1 + x)).re

end HW

/-- The same continuation gives the upper rank bound and the zero-free half-plane
needed to control the completed function in the lower bound. -/
def Arithmetic : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L, HW.IsLFunction E L →
    (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
    ∃ a : ℕ, analyticOrderAt L 1 = a ∧ HW.pointRank E ≤ a

end OAI.NumberTheory.RankCircuits
