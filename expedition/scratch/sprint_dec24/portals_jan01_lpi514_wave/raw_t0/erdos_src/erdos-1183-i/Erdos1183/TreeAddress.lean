import Erdos1183.TreeLive

/-! Finite addresses of an actual child. A child names the previous
shift set for the historical tests, so that it never needs to be
guessed again among all subsets. No order information is required
by the address. -/

namespace Erdos1183.Tree
open Finset Terminal Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

structure Address where
  x : ℕ
  n : ℕ
  shifts : Finset ℕ
  old : Finset ℕ
  deriving DecidableEq

namespace Address
variable {n m x z B : ℕ} {v u : Address} {F : Profile B}
    {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ} {old : Finset ℕ} {T : Tile}

def root (x n : ℕ) : Address := ⟨x,n,{0},∅⟩

noncomputable def address (P : Node α) (wt : α → ℕ) (old : Finset ℕ) : Address :=
  ⟨P.base,P.length wt,P.shifts wt,old⟩

theorem root_eq (wt : α → ℕ) (x : ℕ) :
    address (Node.root α x) wt ∅ = root x (weight wt univ + 1) := by
  simp [address,Node.root,root,Node.shifts,Node.length,Node.traces_nil,weight]

def offsets (v : Address) := (v.shifts ×ˢ range v.n).image fun z => z.1+z.2

theorem offset_mem : z ∈ v.offsets ↔ ∃ s ∈ v.shifts, ∃ i < v.n, s+i = z := by
  simp [offsets,and_assoc,exists_and_left]

def region (v : Address) := v.offsets.image (v.x+·)

theorem region_mem : z ∈ v.region ↔ ∃ s ∈ v.shifts, ∃ i < v.n, v.x+s+i = z := by
  simp [region,offsets,Nat.add_assoc,and_assoc,exists_and_left]

theorem region_eq (P : Node α) (wt : α → ℕ) (old : Finset ℕ) :
    (address P wt old).region = P.footprint wt := by
  ext z
  simp [region_mem,address,Node.mem_footprint,Node.shifts,Node.start]

theorem offsets_card (hs : v.shifts.card ≤ v.n) :
    v.offsets.card ≤ v.n*v.n := by
  refine card_image_le.trans ?_
  rw [card_product,card_range]
  exact Nat.mul_le_mul_right _ hs

def cap (F : Profile B) (m : ℕ) := 2^units (Nat.log 2 m) F.c

theorem cap_pos (F : Profile B) (m : ℕ) : 0 < cap F m := by unfold cap;positivity

theorem cap_big (F : Profile B) (m : ℕ) : m < (cap F m)^F.c := by
  rw [cap,← pow_mul,Nat.mul_comm]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).trans_le
    (two_mono (units_low F.positive.2.2.1 _))

theorem small_card (he : x^F.c ≤ m) : x ≤ cap F m := by
  by_contra! h
  exact (not_lt_of_ge (Nat.pow_le_pow_left h.le F.c)) (he.trans_lt (cap_big _ _))

def sizes (F : Profile B) (v : Address) :=
  (range v.n).filter fun m => 0 < m ∧ v.n ≤ m^F.c

def choices (F : Profile B) (v : Address) (m : ℕ) :=
  v.offsets.powerset.filter fun S => S.card ≤ cap F m

def proposals (F : Profile B) (v : Address) (m : ℕ) :=
  ((range v.n) ×ˢ choices F v m).image fun z => Address.mk (v.x+z.1) m z.2 v.shifts

def Valid (F : Profile B) (v : Address) : Prop :=
  F.Large v.n ∧ v.shifts.card ≤ v.n

noncomputable def children (F : Profile B) (v : Address) :=
  if Valid F v then (sizes F v).biUnion (proposals F v) else ∅

theorem mem_sizes : m ∈ sizes F v ↔ m < v.n ∧ 0 < m ∧ v.n ≤ m^F.c := by
  simp [sizes]

theorem mem_choices {S : Finset ℕ} : S ∈ choices F v m ↔ S ⊆ v.offsets ∧ S.card ≤ cap F m := by
  simp [choices]

theorem length (h : u ∈ proposals F v m) : u.n = m := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  rfl

theorem mem_children :
    u ∈ children F v ↔ Valid F v ∧ ∃ m ∈ sizes F v, u ∈ proposals F v m := by
  by_cases h : Valid F v <;> simp [children,h]

theorem smaller (h : u ∈ children F v) : u.n < v.n := by
  obtain ⟨_,m,hm,hu⟩ := mem_children.mp h
  rw [length hu]
  exact (mem_sizes.mp hm).1

theorem choices_count (h : v.shifts.card ≤ v.n) (F : Profile B) (m : ℕ) :
    (choices F v m).card ≤ binomSum (v.n*v.n) (cap F m) :=
  record_ball (offsets_card h) (fun _ hs => (mem_choices.mp hs).1)
    (fun _ hs => (mem_choices.mp hs).2)

theorem proposals_count (h : v.shifts.card ≤ v.n) (F : Profile B) (m : ℕ) :
    (proposals F v m).card ≤ v.n*binomSum (v.n*v.n) (cap F m) := by
  refine card_image_le.trans ?_
  rw [card_product,card_range]
  exact Nat.mul_le_mul_left _ (choices_count h _ _)

end Address
end Erdos1183.Tree


