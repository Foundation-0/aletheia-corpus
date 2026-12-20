/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Classic.Stages
public import OAI.NumberTheory.RankCircuits.Arithmetic
public import OAI.NumberTheory.RankCircuits.XL.North.Prime
public import OAI.NumberTheory.RankCircuits.XL.Classic.Song

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL

open Classic

/-- Every rational elliptic curve admits a weight-two cusp form on some
Γ₀(N), with q-expansion matching its full Euler product at *all* primes
and with a Fricke sign, plus some control of level (see
`Classic.Atlas.StrongAt`). No claim here of conductor formula, modular
parametrization, etc.
-/
def Modularity : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ A : Atlas, A.Strong ∧ ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q

end OAI.NumberTheory.RankCircuits.XL
