import Mathlib

open Filter MeasureTheory

noncomputable section

namespace Prove2MeUnitPlane

abbrev Point := Fin 2 → ℝ
abbrev Config (n : ℕ) := Fin n → Point

def sq (p q : Point) : ℝ := (p 0 - q 0)^2 + (p 1 - q 1)^2

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2

def contacts {n : ℕ} (x : Config n) : Finset (Fin n × Fin n) := by
  classical
  exact (pairs n).filter fun e => sq (x e.1) (x e.2) = 1

def optimum (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ x : Config n, Function.Injective x ∧ (contacts x).card = k}

def kernel (t r : ℝ) : ℝ :=
  if r = 0 then 0 else Real.exp (-1 / r) / (t + (r - 1)^2)

def gaussian (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x : Config n, (∏ i : Fin n, Real.exp (-sq (x i) 0 / 2) / (2 * Real.pi)) *
    ∏ e ∈ pairs n, kernel t (sq (x e.1) (x e.2))

def HasExponent (n : ℕ) (g : ℝ) : Prop :=
  Tendsto (fun t : ℝ => Real.log (gaussian n t) / Real.log (1 / t))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds g)

def dyadic (n : ℕ) : ℝ :=
  limsup (fun j : ℕ => Real.log (gaussian n ((1 / 2 : ℝ)^j)) / (Real.log 2 * j)) atTop

end Prove2MeUnitPlane
