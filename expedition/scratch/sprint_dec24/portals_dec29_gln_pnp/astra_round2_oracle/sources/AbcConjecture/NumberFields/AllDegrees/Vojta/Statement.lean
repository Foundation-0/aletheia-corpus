import AbcConjecture.NumberFields.Vojta.Statement

namespace AbcNumberFields.DegreeFree
open AbcVojtaHyperbolicity

def VojtaAllPoints : Prop := ∀ (P : AbcVojtaHyperbolicity.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm m k (f i)) →
  ∀ ε > 0, ∃ (U : P.DenseOpen f) (B : ℕ), ∀ d : ℕ,
    P.HeightIneq m k U d ε fun L => B * ((1 + Real.log d) ^ B + L / d)

def VojtaAllDegrees : Prop := ∀ (P : AbcVojtaHyperbolicity.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm m k (f i)) →
  ∀ ε > 0, ∃ (U : P.DenseOpen f) (C : ℝ), ∀ d : ℕ, P.HeightIneq m k U d ε fun L => C * (1 + L)

end AbcNumberFields.DegreeFree
