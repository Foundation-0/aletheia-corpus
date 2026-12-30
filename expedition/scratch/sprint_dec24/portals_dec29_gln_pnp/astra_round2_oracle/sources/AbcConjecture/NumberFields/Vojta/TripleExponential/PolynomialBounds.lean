module
public import AbcConjecture.NumberFields.Vojta.Effective.Bound

@[expose] public section

namespace AbcNumberFields.V.Four

def fair (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2

def IsMonotoneDominating (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, fair a b ≤ G b

def Step (a : ℕ) (G G' : ℕ → ℕ) : Prop := IsMonotoneDominating a G ∧ ∀ b, G^[9] b ≤ G' b

def PolyDominatingIterateLaws : Prop := ∀ a : ℕ, IsMonotoneDominating a (fair a) ∧ (∀ i b, (fair a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧
  ∀ G, IsMonotoneDominating a G → (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
    (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → Step a G^[9 ^ i] G'

end AbcNumberFields.V.Four
