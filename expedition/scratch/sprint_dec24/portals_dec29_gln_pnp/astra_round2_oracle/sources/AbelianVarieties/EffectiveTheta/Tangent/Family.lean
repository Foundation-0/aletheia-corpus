import AbelianVarieties.EffectiveTheta.Tangent.Defs

namespace ThetaBound

open AnalyticThetaSeries.K Matrix

def detPower (g : ℕ) : ℕ := 4 * 4 ^ g

def familyDegree (g : ℕ) : ℕ := (g + 3) * detPower g + 1

abbrev FamilyIndex (g N M : ℕ) : Type :=
  ThetaIndex (Fin g) M ⊕ ThetaIndex (Fin g) M ⊕ (Option (Fin g) → ThetaIndex (Fin g) N) × ThetaIndex (Fin g) M

variable {g : ℕ}

noncomputable def Move.jetRow (γ : Move (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * jet Ω (γ.map a) j

noncomputable def family (N M : ℕ) (a : V (Fin g)) (χ : ThetaIndex (Fin g) 2 → ThetaIndex (Fin g) M)
    (ρ : V (Fin g) → Option (Fin g) → ℂ) : FamilyIndex g N M → ℂ
  | .inl b => ρ (pt b) none ^ familyDegree g
  | .inr (.inl b) => (∏ c, ρ (pt (χ c)) none) ^ 4 * ρ (pt b) none ^ ((g + 2) * detPower g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => ex (sym (pt (I i)) a) * ρ (a + pt (I i)) j).det) ^ detPower g * ρ (pt b) none

def MeetsClasses {M : ℕ} (χ : ThetaIndex (Fin g) 2 → ThetaIndex (Fin g) M) : Prop :=
  ∀ q : V (Fin g), Congruent 4 q 0 → ∃ c, Congruent 2 (pt (χ c)) q

def conjugateBound (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def expansionBound (g : ℕ) : ℕ := familyDegree g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def valueBound (g M R : ℕ) : ℕ := ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ familyDegree g

def systemBound (g M R : ℕ) : ℕ := conjugateBound g M + expansionBound g + 2 ^ familyDegree g * valueBound g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end ThetaBound
