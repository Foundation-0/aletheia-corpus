import Mathlib

namespace AnalyticThetaSeries.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev V (n : Type) : Type := (n → ℝ) × (n → ℝ)

def InSiegelHalfSpace₂ (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def ex (t : ℂ) : ℂ := exp (Real.pi * I * t)

def cx (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def per (Ω : Matrix n n ℂ) (a : V n) : n → ℂ := Ω *ᵥ cx a.1 + cx a.2

def sym (a b : V n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def lat (l : (n → ℤ) × (n → ℤ)) : V n := (fun i => l.1 i, fun i => l.2 i)

def IsRat (a : V n) : Prop := ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = lat l

def Hol (Ω : Matrix n n ℂ) (k : ℝ) (F : V n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a, F a = ex (k * (cx a.1 ⬝ᵥ per Ω a)) * f (per Ω a)

noncomputable def tr (k : ℝ) (b : V n) (F : V n → ℂ) (a : V n) : ℂ := ex (k * sym b a) * F (a + b)

noncomputable def theta (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def ThetaSeriesValue (Ω : Matrix n n ℂ) (a : V n) : ℂ :=
  ex (cx a.1 ⬝ᵥ per Ω a) * theta Ω (per Ω a)

abbrev ThetaIndex (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

noncomputable def pt {m : ℕ} (b : ThetaIndex n m) : V n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def vec (m : ℕ) (Ω : Matrix n n ℂ) (a : V n) (b : ThetaIndex n m) : ℂ :=
  tr 1 (pt b) (ThetaSeriesValue Ω) ((m : ℝ) • a)

noncomputable def hvec (m : ℕ) (Ω : Matrix n n ℂ) (z : n → ℂ) (b : ThetaIndex n m) : ℂ :=
  ex (cx (pt b).1 ⬝ᵥ (per Ω (pt b) + (2 * m : ℂ) • z)) * theta Ω ((m : ℂ) • z + per Ω (pt b))

def AlgFn (F : V n → ℂ) : Prop :=
  ∃ c : ℂ, ∀ a, IsRat a → ∃ x : ℂ, IsAlgebraic ℚ x ∧ F a = c * x

end AnalyticThetaSeries.K
