import Erdos1183.TerminalRunFrame
import Erdos1183.TreeHit

/-! An ordered family of active intervals, including an independent
summand whose activity is permanent. Simultaneous comparability
is controlled by the two endpoint lists. -/

namespace Erdos1183.Terminal.Giant
open Finset
open scoped Classical

structure Window (α : Type*) [PartialOrder α] where
  lo : α → ℕ
  hi : α → ℕ
  left : Monotone lo
  right : Monotone hi
  valid : ∀ x, lo x ≤ hi x

namespace Window

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {V : Window α} {x y : α} {u v t q : ℕ} {A B : Finset α}

def active (V : Window α) (t : ℕ) :=
  univ.filter fun x => V.lo x ≤ t ∧ t ≤ V.hi x

omit [DecidableEq α] in
@[simp] theorem mem_active : x ∈ V.active t ↔ V.lo x ≤ t ∧ t ≤ V.hi x := by
  simp [active]

def Bound (V : Window α) (q : ℕ) : Prop := ∀ t, (V.active t).card ≤ q

def near (V : Window α) (x : α) := V.active (V.lo x) ∪ V.active (V.hi x)
def around (V : Window α) (A : Finset α) := A.biUnion V.near

theorem together (hx : x ∈ V.active t) (hy : y ∈ V.active t) (h : y ≤ x ∨ x ≤ y) :
    y ∈ V.near x := by
  obtain ⟨h1,h2⟩ := mem_active.mp hx
  obtain ⟨h3,h4⟩ := mem_active.mp hy
  rcases h with h | h
  · exact mem_union_left _ (mem_active.mpr ⟨V.left h,h1.trans h4⟩)
  · exact mem_union_right _ (mem_active.mpr ⟨h3.trans h2,V.right h⟩)

theorem neighbor (ha : A ⊆ V.active t) (hx : x ∈ A)
    (hy : y ∈ V.active t) (h : y ≤ x ∨ x ≤ y) : y ∈ V.around A :=
  mem_biUnion.mpr ⟨x,hx,together (ha hx) hy h⟩

theorem Bound.near_size (h : V.Bound q) (x : α) : (V.near x).card ≤ 2*q := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (h _) (h _))

theorem Bound.around_size (h : V.Bound q) (A : Finset α) :
    (V.around A).card ≤ A.card*(2*q) :=
  card_biUnion_le_card_mul _ _ _ fun x _ => h.near_size x

end Window

open _root_.Erdos1183.Tree Run
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β] {x : α} {u v t q : ℕ}

noncomputable def clock (α β : Type*) [PartialOrder α] [PartialOrder β] [Fintype α] :
    Window (α ⊕ β) where
  lo := Sum.elim first (fun _ => 0)
  hi := Sum.elim (fun x => last x + 1) (fun _ => Fintype.card α)
  left := by
    rintro (x|x) (y|y) h
    · exact first_strict.monotone (Sum.inl_le_inl_iff.mp h)
    · exact (Sum.not_inl_le_inr h).elim
    · exact (Sum.not_inr_le_inl h).elim
    · exact le_rfl
  right := by
    rintro (x|x) (y|y) h
    · exact Nat.add_le_add_right (last_strict.monotone (Sum.inl_le_inl_iff.mp h)) 1
    · exact (Sum.not_inl_le_inr h).elim
    · exact (Sum.not_inr_le_inl h).elim
    · exact le_rfl
  valid := by
    rintro (x|x)
    · exact first_le_succ_last x
    · exact Nat.zero_le _

omit [DecidableEq β] in
theorem clock_active (ht : t ≤ Fintype.card α) :
    (clock α β).active t = largeBlock α β t t := by
  ext z
  rcases z with x | x
  · simp [clock,largeBlock]
  · simp [clock,largeBlock,ht]

omit [DecidableEq β] in
theorem clock_bound (hc : Cap α q) : (clock α β).Bound (2*q+1+Fintype.card β) := by
  intro t
  by_cases ht : t ≤ Fintype.card α
  · rw [clock_active ht,largeBlock,card_disjSum,card_univ]
    exact Nat.add_le_add_right (zone_card hc ht) _
  · have he : (clock α β).active t = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro (x|x) h
      · exact ht ((Window.mem_active.mp h).2.trans (last_lt x))
      · exact ht (Window.mem_active.mp h).2
    rw [he,card_empty]
    exact Nat.zero_le _

omit [DecidableEq β] in
theorem persistent (hu : u ≤ t) (hv : t ≤ v) (ht : t ≤ Fintype.card α) :
    largeBlock α β u v ⊆ (clock α β).active t := by
  rw [clock_active ht]
  exact disjSum_mono (body_sub hu hv) Subset.rfl

end Erdos1183.Terminal.Giant
