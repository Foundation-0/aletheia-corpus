import AbcConjecture.NumberFields.Vojta.Statement

namespace AbcNumberFields.Free
open AbcVojtaHyperbolicity

def VojtaLinear : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm m k (f i)) →
  ∀ ε > 0, ∃ (U : P.DenseOpen f) (B : ℝ), ∀ d, ∃ C : ℝ, P.HeightIneq m k U d ε fun L => B * (L / d) + C

end AbcNumberFields.Free
