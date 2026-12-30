module

public import AbcConjecture.Foundations.Models.LiouvilleClasses

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace SpectralArray

abbrev Leg := Fin 2 × Bool
abbrev Site (g : ℕ) := Fin 2 → Fin g
abbrev Joint (g : ℕ) := Fin 2 × Fin (g + 1) × Fin g
abbrev End (g : ℕ) := Fin 2 × Bool × Fin g

variable {g k : ℕ} {Q : Type}

def arm (s : Site g) (l : Leg) : Joint g := (l.1, if l.2 then (s l.1).succ else (s l.1).castSucc, s l.1.rev)

def port (e : End g) : Joint g := (e.1, if e.2.1 then Fin.last g else 0, e.2.2)

def crossingWiresTensor (Q : Type) [DecidableEq Q] (z : Leg → Q) : ℚ := if ∀ i, z (i, true) = z (i, false) then 1 else 0

def lines (g : ℕ) (Q : Type) [DecidableEq Q] (x : End g → Q) : ℚ :=
  if ∀ i j, x (i, true, j) = x (i, false, j) then 1 else 0

def arr [Fintype Q] [DecidableEq Q] (B : Site g → (Leg → Q) → ℚ) (x : End g → Q) : ℚ :=
  ∑ e : Joint g → Q, if ∀ p, e (port p) = x p then ∏ s, B s fun l => e (arm s l) else 0

def lanes (L : Fin 3 → (Leg → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (z : Leg → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, L (ω i) fun l => z l i else 0

def rest (L : Fin 3 → (Leg → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : Leg → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ i' ∈ M, i' < i
    then ∏ i ∈ Mᶜ, L (ω i) fun l => z l i else 0

abbrev Counts (g k : ℕ) := Site g → Fin 3 → Fin (k + 1)

def block [Fintype Q] [DecidableEq Q] (L : Fin 3 → (Leg → Q) → ℚ) (τ : Counts g k) : (End g → Fin k → Q) → ℚ :=
  arr fun s => lanes L k fun c => τ s c

def kept (g k j A A' : ℕ) : Finset (Fin j → Counts g k) :=
  {τ | (∀ i s, ∑ c, (τ i s c : ℕ) = k) ∧ ∑ i, ∑ s, (τ i s 2 : ℕ) < A ∧ ∑ i, ∑ s, (τ i s 1 : ℕ) < A'}

structure Split [Fintype Q] [DecidableEq Q] (L : Fin 3 → (Leg → Q) → ℚ) (e b : ℝ) : Prop where
  sum : L 0 + L 1 + L 2 = crossingWiresTensor Q
  even : ∀ z, ∃ n : ℤ, L 2 z = 2 * n
  small : ∑ z, |(L 1 z : ℝ)| ≤ e
  le_one : e ≤ 1
  one_le : 1 ≤ b
  first : ∑ z, |(L 0 z : ℝ)| ≤ b
  last : ∑ z, |(L 2 z : ℝ)| ≤ b

noncomputable def sitePos (s : Site g) : E2 := WithLp.toLp 2 fun i => -1 + (2 * (s i : ℝ) + 1) / g

noncomputable def jointPos (e : Joint g) : E2 :=
  WithLp.toLp 2 fun i => if i = e.1 then -1 + 2 * (e.2.1 : ℝ) / g else -1 + (2 * (e.2.2 : ℝ) + 1) / g

abbrev Grid (m : ℕ) := Fin 2 → Fin (4 * m + 1)

noncomputable def gridPos {m : ℕ} (p : Grid m) : E2 := WithLp.toLp 2 fun i => (p i : ℝ) / m - 2

def corner (m : ℕ) (a b : Bool) : Grid m := fun i => if ![a, b] i then Fin.last _ else 0

def target {m : ℕ} (α : Site (2 * m)) (l : Leg) : Grid m := fun i =>
  ⟨if i = l.1 then (if l.2 then α i + 2 * m else α i) else α i + m, by have := (α i).2; split_ifs <;> omega⟩

def home {m : ℕ} (e : End (2 * m)) : Grid m := fun i =>
  ⟨if i = e.1 then (if e.2.1 then 3 * m else m) else e.2.2 + m, by have := e.2.2.2; split_ifs <;> omega⟩

def cell {a h : ℕ} (s : Site (a * h)) : Site a := fun i => (s i).divNat

def coarse {a h : ℕ} (e : End (a * h)) : End a := (e.1, e.2.1, e.2.2.divNat)

def OffDiag {m : ℕ} (d : Grid m → Grid m → ℝ) : Prop :=
  ∀ p q, (∀ a b, (p, q) ≠ (corner m a b, corner m (!a) (!b))) → d p q ≤ dist (gridPos p) (gridPos q)

def diagSum {m : ℕ} (d : Grid m → Grid m → ℝ) : ℝ :=
  d (corner m true true) (corner m false false) + d (corner m true false) (corner m false true)

end SpectralArray

end AbcFoundations
