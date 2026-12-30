import AbcConjecture.NumberFields.Effective.ScaleStructure.LevelDefs
import AbcConjecture.NumberFields.Effective.IntegerVariables.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Rep
open AbcFoundations AbcFoundations.Heights HCone

variable {A : Arith} {d : Degree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def Fam (S : Lev d n) (Z : σ → IVar) (p m : ℝ) : Prop :=
  S.Most m fun P => ∃ E, HatAt ((P : ℕ) ^ n) Z E p

abbrev PtF (A : Arith) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → NameSampleSpace → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def IsEquivariantAtPrimes (S : Lev d n) (w : PtF A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : GG), Unif (fun ω α => E α ω) → g • w P E = w P fun α => variableMap₂ g (E α)

def Trk (S : Lev d n) (Z : σ → IVar) (w : PtF A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.Most m fun P => ∀ E, HatAt ((P : ℕ) ^ n) Z E p → dist (A.reduceFiltration P y) (w P E) ≤ e

def IsRep (S : Lev d n) (Z : σ → IVar) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  Trk S Z (fun P E => S.ζ P E a) y e p m

def Gam (S : Lev d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * gram σ n S.κ x y * b y

def gd (S : Lev d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(Gam S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def htK (S : Lev d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.aL) +
    Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.Rm : ℝ) ^ 2)

end AbcNumberFields.E.Rep
