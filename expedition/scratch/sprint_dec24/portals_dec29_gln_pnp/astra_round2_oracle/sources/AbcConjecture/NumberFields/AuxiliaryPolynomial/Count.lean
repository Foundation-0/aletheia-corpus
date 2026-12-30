import Mathlib

open scoped ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.Auxiliary

def slope (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j
def upper (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def ratio (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))
def total (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ∑' α : Fin m → ℕ, ratio p m T ^ slope p α
def meanPoleCostConditions (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def Room (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * meanPoleCostConditions m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

def MeanDegree : Prop := ∀ (p m : ℕ) (T : ℝ), 2 ≤ p → 0 < T → total p m T ≠ 0 ∧ total p m T ≠ ⊤ ∧ ∃ μ : ℝ, 0 ≤ μ ∧
  p ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ ∧
  ∑' α : Fin m → ℕ, (upper p α : ℝ≥0∞) * ratio p m T ^ slope p α = ENNReal.ofReal μ * total p m T

def DegreeTail : Prop := ∀ (p m g : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α : Fin m → ℕ, (if g < upper p α then ratio p m T ^ slope p α else 0) ≤ m * ratio p m T ^ g * total p m T

def PoleMass : Prop := ∀ (p m D i : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < upper p x.2.2 then ratio p m T ^ slope p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * meanPoleCostConditions m D i T) * total p m T

abbrev Unknown (p m N : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + upper p x.2.1 + upper p x.2.2 ≤ N * p ^ m}
abbrev Low (p m D i : ℕ) : Type := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + upper p x.2.1 < (D + i) * p ^ m}
abbrev Pole (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < upper p x.2.1}

def WeightedCount : Prop := ∀ (q p m D i N : ℕ) (T : ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → Room q m D i N T →
  q * (∑' x : Low p m D i, ratio p m T ^ (slope p x.1.2.1 + slope p x.1.2.2) +
      ∑' x : Pole p m D i, ratio p m T ^ (slope p x.1.2.1 + slope p x.1.2.2)) <
    ∑' x : Unknown p m N, ratio p m T ^ (slope p x.1.2.1 + slope p x.1.2.2)

def RoomThree : Prop := ∀ h t : ℕ, 5 ≤ t →
  Room 3 (2 ^ h) (4 * t * (h + 3)) t (8 * t * (h + 3) + 17 * t) (4 * t / Real.log 2)

def PoleMassOf : Prop := DegreeTail → PoleMass
def WeightedCountOf : Prop := MeanDegree → PoleMass → WeightedCount

end AbcNumberFields.Auxiliary
