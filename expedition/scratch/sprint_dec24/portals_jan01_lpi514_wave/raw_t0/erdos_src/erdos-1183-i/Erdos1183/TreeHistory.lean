import Erdos1183.TreeAddressLegal

/-! A short description of the child envelope. All child shifts
are inherited shifts plus offsets bounded by a power of child length. -/

namespace Erdos1183.Tree
open Address Finset Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {B N L : ℕ} {F : Profile B} {r v : Address}

namespace Address

def Past (F : Profile B) (r : Address) :=
  ∀ t ∈ r.shifts, ∃ y ∈ insert 0 r.old, ∃ j < r.n^F.c, y+j = t

theorem root_past (F : Profile B) (x n : ℕ) (hn : 0 < n) : Past F (root x n) := by
  intro t ht
  have ht' : t = 0 := mem_singleton.mp ht
  exact ⟨0,mem_insert_self _ _,0,Nat.pow_pos hn,ht'.symm⟩

theorem child_past (h : r ∈ children F v) : Past F r := by
  obtain ⟨_,m,hm,hr⟩ := mem_children.mp h
  obtain ⟨⟨x,T⟩,ha,rfl⟩ := mem_image.mp hr
  have hx : T ⊆ v.offsets := (mem_choices.mp (mem_product.mp ha).2).1
  intro t ht
  obtain ⟨y,hy,j,hj,he⟩ := offset_mem.mp (hx ht)
  exact ⟨y,mem_insert_of_mem hy,j,hj.trans_le (mem_sizes.mp hm).2.2,he⟩

structure History where
  x : ℕ
  n : ℕ
  old : Finset ℕ
  deriving DecidableEq

def history (r : Address) : History := ⟨r.x,r.n,r.old⟩

def History.envelope (F : Profile B) (d : History) :=
  ((insert 0 d.old) ×ˢ range (d.n^F.c+d.n)).image fun p => d.x+p.1+p.2

theorem Past.subset (h : Past F r) : r.region ⊆ r.history.envelope F := by
  intro z hz
  obtain ⟨t,ht,i,hi,rfl⟩ := region_mem.mp hz
  obtain ⟨y,hy,j,hj,rfl⟩ := h t ht
  exact mem_image.mpr ⟨(y,j+i),mem_product.mpr ⟨hy,mem_range.mpr (Nat.add_lt_add hj hi)⟩,
    by simp [history,add_assoc]⟩

theorem Legal.envelope (h : Legal F N L r) (hl : 2 ≤ L) :
    (r.history.envelope F).card ≤ r.n^(F.c+3) := by
  refine card_image_le.trans ?_
  rw [card_product,card_range]
  have hn := hl.trans h.enough
  have ht := (card_le_card h.old).trans h.shifts
  have hu : (insert 0 r.old).card ≤ 2*r.n :=
    (card_insert_le ..).trans (by omega)
  have hw : r.n ≤ r.n^F.c := Nat.le_self_pow F.positive.2.2.1.ne' _
  calc
    _ ≤ 2*r.n*(2*r.n^F.c) := Nat.mul_le_mul hu (by change r.n^F.c+r.n ≤ _; omega)
    _ = r.n^F.c*4*r.n := by ring
    _ ≤ r.n^F.c*r.n^2*r.n := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (show 4 ≤ r.n^2 from Nat.pow_le_pow_left hn 2))
    _ = r.n^(F.c+3) := by ring

end Address

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
  {R : Board α β κ Ω ι} {s : Tree.Stage α}

theorem Board.Reached.inherited_offsets (h : R.Reached s) : Past R.F (s.label R.wt) := by
  cases h with
  | start =>
    rw [Board.origin,Stage.label_start]
    exact root_past _ _ _ (Nat.zero_lt_succ _)
  | @down u h _ z _ _ T ht _ => exact child_past (Address.child z h.separated ht u.old)

end
end Erdos1183.Tree


