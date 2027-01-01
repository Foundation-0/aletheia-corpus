import Erdos1183.TreeMatch

/-! Exact counts required of the word. The phase filter is fixed before
testing signs. Its size enters both the ordinary and rare-center terms.
For pairs the unfiltered rare-center estimate on the first row suffices. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α β : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableEq β]
    {P : Node α} {wt : α → ℕ} {v : RunRow} {G : ℕ → β}
    {C F R r k d l : ℕ} {E X Φ : Finset ℕ}

def allowance (Φ : Finset ℕ) (n : ℕ) := Φ.card+Nat.sqrt n+1

def Within (G : ℕ → β) (v : RunRow) (X : Finset ℕ) (d : ℕ) :=
  ∀ j ∈ X, deficit G v j ≤ d

structure Read (P : Node α) (wt : α → ℕ) (G : ℕ → β) (v : RunRow)
    (C F r : ℕ) (E : Finset ℕ) (R : ℕ) : Prop where
  horizontal : Horizontal P wt E F R
  main : ∀ X ⊆ P.levels wt, ∀ d, Within G v X d →
    X.card*2^(v.gaps+1) ≤ C*P.length wt*2^d
  rare : ∀ X ⊆ P.levels wt, ∀ d, Within G v X d →
    (E ∩ X).card*R*2^(v.gaps+1+r) ≤ C*P.length wt*2^d

structure Filtered (P : Node α) (wt : α → ℕ) (G : ℕ → β) (v : RunRow)
    (C : ℕ) (E : Finset ℕ) (R : ℕ) (Φ : Finset ℕ) : Prop where
  main : ∀ X ⊆ P.levels wt, X ⊆ Φ → ∀ d, Within G v X d →
    X.card*2^(v.gaps+1) ≤ C*allowance Φ (P.length wt)*2^d
  rare : ∀ X ⊆ P.levels wt, X ⊆ Φ → ∀ d, Within G v X d →
    (E ∩ X).card*R*2^(v.gaps+1) ≤ C*allowance Φ (P.length wt)*2^d

namespace Read
variable (h : Read P wt G v C F r E R)
include h

theorem ordinary (hc : P.copies ≤ 2^(k+1)) (hx : X ⊆ P.levels wt)
    (hd : Within G v X d) (hl : k+d ≤ v.gaps+l) :
    subtotal P wt X ≤ budget C F * P.length wt * 2^l :=
  h.horizontal.pay (g := 0) hc (h.main X hx d hd) (h.rare X hx d hd)
    (Nat.zero_le _) (by omega)

theorem filtered (hc : P.copies ≤ 2^(k+1)) (hx : X ⊆ P.levels wt)
    (hd : Within G v X d) (hl : k ≤ v.gaps+r)
    (hp : Filtered P wt G v C E R Φ) (hX : X ⊆ Φ)
    (ha : allowance Φ (P.length wt)*2^(r+d) ≤ P.length wt) :
    subtotal P wt X ≤ budget C F * P.length wt := by
  have hm := import_filter (hp.main X hx hX d hd) ha
  have he := import_filter (hp.rare X hx hX d hd) ha
  simpa using h.horizontal.pay (l := 0) hc hm he le_rfl (by omega)

theorem pair (hc : P.copies ≤ 2^(k+1)) (hx : X ⊆ P.levels wt)
    (hd : Within G v X 0) (hl : k ≤ v.gaps+r)
    (hm : X.card*2^(v.gaps+1+r) ≤ C*P.length wt) :
    subtotal P wt X ≤ budget C F * P.length wt := by
  rw [← Nat.mul_one (C * P.length wt),← pow_zero (2:ℕ)] at hm
  simpa using h.horizontal.pay (l := 0) hc hm (h.rare X hx 0 hd) le_rfl (by omega)

end Read
end Erdos1183.Tree.Incoming

