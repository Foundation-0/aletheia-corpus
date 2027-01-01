import Erdos1183.TreeRead

/-! Deterministic tests for one named row. A phase filter handles the
positive deficits except where an actual slow self match is available.
Only that row is needed for the crude price charged to its match. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α β : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableEq β]
    {P : Node α} {wt : α → ℕ} {v : RunRow} {G : ℕ → β}
    {C F r k Q h b u j : ℕ} {X : Finset ℕ}

structure Slots where
  near : Finset ℕ
  cutoff : ℕ → ℕ
  loss : ℕ → ℕ
  hit : ℕ → ℕ → ℕ → Prop
  thin : ℕ → ℕ → Prop
  far : ℕ → ℕ → Prop

variable {A : Slots}

def single (A : Slots) (v : RunRow) (j d : ℕ) :=
  ∃ i, A.cutoff i ≤ v.step ∧ d ≤ A.loss i ∧
    ∃ x ∈ v.sites j, ∃ y ∈ v.sites j, x ≠ y ∧ A.hit i x y

structure Screen (P : Node α) (wt : α → ℕ) (G : ℕ → β) (v : RunRow)
    (C F r : ℕ) (A : Slots) where
  E : Finset ℕ
  R : ℕ
  Φ : Finset ℕ
  d : ℕ
  read : Read P wt G v C F r E R
  filtered : Filtered P wt G v C E R Φ
  cap : Within G v (P.levels wt) d
  rare : allowance Φ (P.length wt)*2^(r+d) ≤ P.length wt
  off : ∀ j ∈ P.levels wt, deficit G v j ≠ 0 → j ∉ Φ → single A v j d

def price (P : Node α) (wt : α → ℕ) (C F r d : ℕ) :=
  P.score ≤ budget C F * P.length wt * 2^(r+d)

def Rejected (P : Node α) (wt : α → ℕ) (v : RunRow) (C F r : ℕ) (A : Slots) :=
  ∀ j ∈ P.levels wt, ∀ d, single A v j d → price P wt C F r d → False

namespace Screen
variable (H : Screen P wt G v C F r A)
include H

theorem full (hc : P.copies ≤ 2^(k+1)) (hl : k ≤ v.gaps+r) :
    price P wt C F r H.d := by
  unfold price
  rw [← total P wt]
  exact H.read.ordinary hc Subset.rfl H.cap (by omega)

theorem positive (hc : P.copies ≤ 2^(k+1)) (hl : k ≤ v.gaps+r)
    (hb : Rejected P wt v C F r A) (hx : X ⊆ P.levels wt)
    (hp : ∀ j ∈ X, deficit G v j ≠ 0) :
    subtotal P wt X ≤ budget C F * P.length wt := by
  refine H.read.filtered hc hx (fun j hj => H.cap j (hx hj)) hl H.filtered ?_ H.rare
  intro j hj
  by_contra hn
  exact hb j (hx hj) H.d (H.off _ (hx hj) (hp j hj) hn) (H.full hc hl)

theorem combined (hc : P.copies ≤ 2^(k+1)) (hl : k ≤ v.gaps+r)
    (hb : Rejected P wt v C F r A) {l : ℕ} (hu : k ≤ v.gaps+l) :
    P.score ≤ budget C F * P.length wt * 2^l + budget C F * P.length wt := by
  rw [← total P wt]
  refine (subtotal_split _ (fun j => deficit G v j = 0)).trans (Nat.add_le_add ?_ ?_)
  · exact H.read.ordinary (d := 0) hc (filter_subset _ _)
      (fun _ hj => (mem_filter.mp hj).2.le) hu
  · exact H.positive hc hl hb (filter_subset _ _) fun _ hj => (mem_filter.mp hj).2

theorem crude (hc : P.copies ≤ 2^(k+1)) (hl : k ≤ v.gaps+r)
    (hb : Rejected P wt v C F r A) :
    price P wt C F r 1 := by
  apply (H.combined hc hl hb hl).trans
  have hh : 0 < (2:ℕ)^r := Nat.pow_pos (by decide)
  rw [pow_succ,← Nat.mul_assoc,Nat.mul_two]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hh) _

end Screen
end Erdos1183.Tree.Incoming

