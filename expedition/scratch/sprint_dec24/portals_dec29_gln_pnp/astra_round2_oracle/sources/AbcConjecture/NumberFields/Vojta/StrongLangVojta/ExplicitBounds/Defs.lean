module
public import AbcConjecture.NumberFields.Vojta.Effective.LangVojta.Statement

@[expose] public section

namespace AbcNumberFields.V.Bounded.ExplicitBounds

open AbcVojtaHyperbolicity NumberField Height Module AbcNumberFields.V.EffectiveHeightInequalities

def northcottBound (d b : ℕ) : ℕ := 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d

def sectionBound (G : ℕ → ℕ) : ℕ → ℕ := jump (jump^[3] G)

def langBound (G : ℕ → ℕ) : ℕ → ℕ := (sectionBound G)^[99]

def coordBound (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := d * (E g * B + E (g + d) * (1 + Δ))

def countOf (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := (northcottBound d (coordBound E g d Δ B) + 1) ^ (g + 1)

def langCount (G : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := countOf (langBound G) g d Δ B

def LangCountWith (E : ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : Charts.Cover P m 0 f),
    PairBounded g P T → CoverBounded g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) → ∀ (d Δ B : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      |(discr F : ℝ)| ≤ Δ →
      {y : Fin (P.M + 1) → F | Specialises P.x y ∧ ¬ Exceptional (E g) (y ∘ T) ∧ P.truncCount y ≤ B}.Finite ∧
      {y : Fin (P.M + 1) → F | Specialises P.x y ∧ ¬ Exceptional (E g) (y ∘ T) ∧ P.truncCount y ≤ B}.ncard ≤
        K g d Δ B

end AbcNumberFields.V.Bounded.ExplicitBounds
