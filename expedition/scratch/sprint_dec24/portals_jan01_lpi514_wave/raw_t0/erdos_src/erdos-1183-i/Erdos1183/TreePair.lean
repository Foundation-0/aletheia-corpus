import Erdos1183.TreeScreen

/-! A pair of coupled secondary lines. All positive deficits are removed
with the single-line estimates. Remaining levels are either paid by a
geometric or distinct-letter test, or yield a repeated-slot match. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α β γ : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] {P : Node α} {wt : α → ℕ} {v w : RunRow}
    {G : ℕ → β} {W : ℕ → γ} {C F r k Q h b u j : ℕ} {A : Slots}

def double (A : Slots) (v w : RunRow) (j : ℕ) :=
  ∃ i ∈ A.near, ∃ x ∈ v.sites j, ∃ y ∈ w.sites j, ∃ z ∈ v.sites j, ∃ t ∈ w.sites j,
    x ≠ z ∧ y ≠ t ∧ x ≠ y ∧ z ≠ t ∧ A.hit i x y ∧ A.hit i z t

def target (A : Slots) (W : ℕ → γ) (v w : RunRow) (j : ℕ) :=
  ManyLetters W v w j ∨ ∃ x ∈ v.sites j, ∃ y ∈ w.sites j, x ≠ y ∧ A.thin x y

def PairTest (P : Node α) (wt : α → ℕ) (G : ℕ → β) (W : ℕ → γ) (v w : RunRow)
    (C r : ℕ) (A : Slots) :=
  ∀ X ⊆ P.levels wt, Within G v X 0 → Within G w X 0 →
    (∀ j ∈ X, target A W v w j) → X.card*2^(v.gaps+1+r) ≤ C*P.length wt

def matchPrice (P : Node α) (wt : α → ℕ) (v w : RunRow) (C F r : ℕ) (A : Slots) :=
  price P wt C F r 1 → ∀ j ∈ P.levels wt, double A v w j → False

def noFar (P : Node α) (wt : α → ℕ) (A : Slots) :=
  ∀ x ∈ P.places wt, ∀ y ∈ P.places wt, A.far x y → False

structure Classify (P : Node α) (wt : α → ℕ) (G : ℕ → β) (W : ℕ → γ)
    (r k : ℕ) (A : Slots) : Prop where
  count : 10*(r+A.near.card+2) ≤ k
  refines : ∀ x y, W x = W y → G x = G y
  split : ∀ x ∈ P.places wt, ∀ y ∈ P.places wt, x ≠ y → W x = W y →
    A.far x y ∨ A.thin x y ∨ ∃ i ∈ A.near, A.hit i x y

namespace Coupled
variable (hp : Coupled P wt Q h b u k v w)
include hp

theorem targeted (hw : Classify P wt G W r k A) (hf : noFar P wt A)
    (hu : k ≤ u+r) (hj : j ∈ P.levels wt)
    (h1 : deficit G v j = 0) (h2 : deficit G w j = 0)
    (h₃ : ¬double A v w j) : target A W v w j := by
  by_contra hn
  apply h₃
  refine hp.repeat_slot hu hw.count hw.refines h1 h2 (fun hm => hn (Or.inl hm)) ?_
  intro x hx y hy hxy he
  have hx' := hp.first.support hj hx
  have hy' := hp.second.support hj hy
  exact ((hw.split x hx' y hy' hxy he).resolve_left (hf x hx' y hy')).resolve_left
    (fun ht => hn (Or.inr ⟨x,hx,y,hy,hxy,ht⟩))


theorem paid (hw : Classify P wt G W r k A) (hf : noFar P wt A)
    (hc : P.copies ≤ 2^(k+1)) (hu : k ≤ u+r)
    (s : Screen P wt G v C F r A) (t : Screen P wt G w C F r A)
    (hs : Rejected P wt v C F r A) (ht : Rejected P wt w C F r A)
    (hd : matchPrice P wt v w C F r A) (hr : PairTest P wt G W v w C r A) :
    P.score ≤ 3*(budget C F*P.length wt) := by
  have hl : k ≤ v.gaps+r := hu.trans (Nat.add_le_add_right hp.first.1 _)
  have hl' : k ≤ w.gaps+r := hu.trans (Nat.add_le_add_right hp.second.1 _)
  let X := (P.levels wt).filter fun j => deficit G v j = 0
  let Y := X.filter fun j => deficit G w j = 0
  have hX : X ⊆ P.levels wt := filter_subset _ _
  have hY : Y ⊆ P.levels wt := (filter_subset _ _).trans hX
  have hv : Within G v Y 0 := fun _ hj => (mem_filter.mp (mem_filter.mp hj).1).2.le
  have hw' : Within G w Y 0 := fun _ hj => (mem_filter.mp hj).2.le
  have he := s.crude hc hl hs
  have hy : subtotal P wt Y ≤ budget C F*P.length wt := by
    refine s.read.pair hc hY hv hl (hr Y hY hv hw' ?_)
    intro j hj
    exact hp.targeted hw hf hu (hY hj) (Nat.eq_zero_of_le_zero (hv _ hj))
      (Nat.eq_zero_of_le_zero (hw' _ hj)) (hd he _ (hY hj))
  have h₁ := s.positive hc hl hs
    (filter_subset (fun j => deficit G v j ≠ 0) (P.levels wt)) (fun _ hj => (mem_filter.mp hj).2)
  have h₂ := t.positive hc hl' ht
    ((filter_subset (fun j => deficit G w j ≠ 0) X).trans hX) (fun _ hj => (mem_filter.mp hj).2)
  rw [← total P wt]
  apply (subtotal_split _ (fun j => deficit G v j = 0)).trans
  have hx := (subtotal_split X (fun j => deficit G w j = 0)).trans (Nat.add_le_add hy h₂)
  exact (Nat.add_le_add hx h₁).trans (by omega)

end Coupled
end Erdos1183.Tree.Incoming

