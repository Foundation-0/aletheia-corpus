/- Reading edition
Defines Siegel-type period matrices, the exponential ex, the symplectic pairing,
theta-type functions, the Riemann theta series, theta with real characteristics, level-m
variants and algebraic-valuedness at rational points.
-/

import Mathlib

namespace Transcendence.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev V (n : Type) : Type := (n → ℝ) × (n → ℝ)

def CellAssignment (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def ex (t : ℂ) : ℂ := exp (Real.pi * I * t)

def hcLe2 (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def remaining_condition (Ω : Matrix n n ℂ) (a : V n) : n → ℂ := Ω *ᵥ hcLe2 a.1 + hcLe2 a.2

def sym (a b : V n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def localShiftPoint (l : (n → ℤ) × (n → ℤ)) : V n := (fun i => l.1 i, fun i => l.2 i)

def IsRat (a : V n) : Prop := ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = localShiftPoint l

def IsHolomorphicAtIdentity (Ω : Matrix n n ℂ) (k : ℝ) (F : V n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a, F a = ex (k * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) * f (remaining_condition Ω a)

noncomputable def translateWitt (k : ℝ) (b : V n) (F : V n → ℂ) (a : V n) : ℂ := ex (k * sym b a) * F (a + b)

noncomputable def doubleLowerThreshold (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def thetaChar (Ω : Matrix n n ℂ) (a : V n) : ℂ :=
  ex (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a) * doubleLowerThreshold Ω (remaining_condition Ω a)

abbrev LayeredIndex (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

noncomputable def point2 {m : ℕ} (b : LayeredIndex n m) : V n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def scaledTranslatedThetaChar (m : ℕ) (Ω : Matrix n n ℂ) (a : V n) (b : LayeredIndex n m) : ℂ :=
  translateWitt 1 (point2 b) (thetaChar Ω) ((m : ℝ) • a)

noncomputable def thetaLevel (m : ℕ) (Ω : Matrix n n ℂ) (z : n → ℂ) (b : LayeredIndex n m) : ℂ :=
  ex (hcLe2 (point2 b).1 ⬝ᵥ (remaining_condition Ω (point2 b) + (2 * m : ℂ) • z)) * doubleLowerThreshold Ω ((m :
      ℂ) • z + remaining_condition Ω (point2 b))

def HasAlgebraicRatValues (F : V n → ℂ) : Prop :=
  ∃ c : ℂ, ∀ a, IsRat a → ∃ x : ℂ, IsAlgebraic ℚ x ∧ F a = c * x

end Transcendence.K
