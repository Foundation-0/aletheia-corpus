module
public import AbcConjecture.NumberFields.Foundations.Statement

@[expose] public section

namespace AbcVojtaHyperbolicity

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def AbcQTower : Prop := ∀ n : ℕ, NatAt (1 / (n + 1)) (tower 10 (2 ^ 15 * (n + 2)) : ℕ)

def UniformTower : Prop := ∀ d n : ℕ, HeightBoundAtDegree d (1 / (n + 1)) (tower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end AbcVojtaHyperbolicity
