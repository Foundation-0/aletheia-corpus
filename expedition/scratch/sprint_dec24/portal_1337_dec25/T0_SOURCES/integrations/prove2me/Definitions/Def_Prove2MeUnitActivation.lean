import Definitions.Def_Prove2MeUnitPlane

open Prove2MeUnitPlane

noncomputable section

namespace Prove2MeUnitActivation

def scale (n : ℕ) : ℝ := (n : ℝ) * (n - 1 : ℝ) / optimum n

def cubeSize (n : ℕ) : ℕ := sSup {j : ℕ | j^3 ≤ n}

def smallDensity (n : ℕ) : ℝ :=
  max 1 ((optimum (cubeSize n) : ℝ) / cubeSize n)

def height (u : ℝ) : ℝ := 1 + Real.log (Real.log (3 + u))

def density (n : ℕ) : ℝ :=
  sSup (insert 1 {z : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧
    (optimum j : ℝ) ≤ scale n ∧ z = (optimum j : ℝ) / j})

variable {n : ℕ}

def earlier (x : Config n) (r : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  r j < r i ∧ sq (x i) (x j) = 1

def three (x : Config n) (r : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∃ j k l : Fin n, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    earlier x r i j ∧ earlier x r i k ∧ earlier x r i l

def two (x : Config n) (r : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∃ j k : Fin n, earlier x r i j ∧ earlier x r i k ∧
    (x j 0 - x i 0) * (x k 1 - x i 1) ≠ (x j 1 - x i 1) * (x k 0 - x i 0)

def jacobian (x : Config n) : Matrix (Fin n × Fin n) (Fin n × Fin 2) ℝ :=
  Matrix.of fun e v =>
    if e ∈ contacts x then
      2 * (x e.1 v.2 - x e.2 v.2) *
        ((if v.1 = e.1 then 1 else 0) - (if v.1 = e.2 then 1 else 0) : ℝ)
    else 0

def OrderedRank (x : Config n) (good : Config n → Equiv.Perm (Fin n) → Fin n → Prop)
    (b : ℝ) : Prop :=
  ∃ (r : Equiv.Perm (Fin n)) (S : Finset (Fin n)), (S.card : ℝ) ≤ b ∧
    (∀ i, i ∉ S → good x r i) ∧ 2 * (n - S.card) ≤ (jacobian x).rank

def Approximation (x : Config n) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (y : Config n) (K : IntermediateField ℚ ℝ),
    Function.Injective y ∧ contacts y = contacts x ∧
    (∀ i, sq (x i) (y i) < ε^2) ∧ (∀ i a, y i a ∈ K) ∧
    FiniteDimensional ℚ K ∧ (Module.finrank ℚ K : ℝ) ≤ Real.exp b

def ErrorBound (n : ℕ) (b : ℝ) : Prop :=
  ∃ g : ℝ, HasExponent n g ∧ 3/2 ≤ (n : ℝ) + g - optimum n ∧
    (n : ℝ) + g - optimum n ≤ b

end Prove2MeUnitActivation
