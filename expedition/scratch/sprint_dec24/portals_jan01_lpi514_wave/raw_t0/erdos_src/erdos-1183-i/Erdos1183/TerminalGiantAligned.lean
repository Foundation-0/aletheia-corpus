import Erdos1183.TerminalGiantOverlap

/-! Ordered giant changes for actual time-window witnesses on a
pair of free rows. W stores the entire positive giant difference;
the two errors are paid on active items only. -/

namespace Erdos1183.Terminal.Giant
open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {V : Window α} {u v t e a h p T q z w j W E : ℕ}
variable {F Y D I J A B : Finset α} {wt : α → ℕ}

def changes (wt : α → ℕ) (T : ℕ) (I J : Finset α) :=
  Tree.heavy wt T ∩ (J \ I)

omit [PartialOrder α] in
@[simp] theorem mem_changes {x : α} :
    x ∈ changes wt T I J ↔ T < wt x ∧ x ∈ J ∧ x ∉ I := by
  simp [changes,Tree.heavy]

structure Aligned (V : Window α) (wt : α → ℕ) (T h p u v : ℕ)
    (I J : Finset α) : Prop where
  left : Observed V wt T h p u v I
  right : Observed V wt T h p u v J
  ordered : Directed wt T I J
  active₁ : I \ J ⊆ V.active v
  active₂ : J \ I ⊆ V.active v
  links : ∀ x ∈ changes wt T I J, ∀ y ∈ changes wt T I J, ∃ z ∈ V.active v,
    (z ≤ x ∨ x ≤ z) ∧ (z ≤ y ∨ y ≤ z)

namespace Aligned
variable (ha : Aligned V wt T h p u v I J)
include ha

theorem support : changes wt T I J ⊆ V.active v :=
  inter_subset_right.trans ha.active₂

theorem close (hb : V.Bound q) (hz : z = a + weight wt I + j)
    (hw : w = a + weight wt J + j) :
    Close (weight wt (changes wt T I J)) (q*T) z w := by
  have h1 : weight wt (I \ J) ≤ q*T := by
    refine cap_weight ?_ ((card_le_card ha.active₁).trans (hb _))
    intro x hx
    exact le_of_not_gt fun h =>
      (mem_sdiff.mp hx).2 (ha.ordered x h (mem_sdiff.mp hx).1)
  have h2 : weight wt ((J \ I) \ Tree.heavy wt T) ≤ q*T := by
    refine cap_weight ?_ ((card_le_card (sdiff_subset.trans ha.active₂)).trans (hb _))
    intro x hx
    exact le_of_not_gt fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h3 := split_weight wt (J \ I) (Tree.heavy wt T)
  have h4 := split_weight wt I J
  have h5 := split_weight wt J I
  rw [inter_comm J I] at h4
  unfold Close changes
  omega

theorem nonempty (hb : V.Bound q) (hz : z = a + weight wt I + j)
    (hw : w = a + weight wt J + j) (hgap : z + q*T < w) :
    (changes wt T I J).Nonempty := by
  have h1 := (ha.close hb hz hw).1
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he,weight,sum_empty] at h1
  omega

theorem leader (hb : V.Bound q) (hne : (changes wt T I J).Nonempty) :
    ∃ x ∈ changes wt T I J, wt x ≤ weight wt (changes wt T I J) ∧
      weight wt (changes wt T I J) ≤ q*wt x := by
  obtain ⟨x,hx,he⟩ := exists_max_image _ wt hne
  exact ⟨x,hx,single_le_sum (f := wt) (fun _ _ => Nat.zero_le _) hx,
    cap_weight he ((card_le_card ha.support).trans (hb _))⟩

theorem nearby {x : α} (hx : x ∈ changes wt T I J) (hA : x ∈ A) :
    changes wt T I J ⊆ V.around (V.around A) := by
  intro y hy
  obtain ⟨z,hz,h₁,h₂⟩ := ha.links x hx y hy
  exact mem_biUnion.mpr ⟨z,mem_biUnion.mpr ⟨x,hA,Window.together (ha.support hx) hz h₁⟩,
    Window.together hz (ha.support hy) h₂.symm⟩

end Aligned

omit [PartialOrder α] [Fintype α] in
theorem lift_diff {X Y : Finset ↥F} {Z : Finset α} {x : α} (hx : x ∈ lift D X Z \ lift D Y Z) :
    ∃ y : ↥F, y.val = x ∧ y ∈ X ∧ y ∉ Y := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have hd : x ∉ D := fun h => hn (mem_union_left _ h)
  have hz : x ∉ Z := fun h => hn (mem_union_right _ (mem_union_right _ h))
  obtain ⟨y,hy,he⟩ := mem_image.mp
    ((mem_union.mp ((mem_union.mp hx).resolve_left hd)).resolve_right hz)
  exact ⟨y,he,hy,fun h => hn (mem_union_right _ (mem_union_left _
    (mem_image.mpr ⟨y,h,he⟩)))⟩

omit [PartialOrder α] [Fintype α] in
theorem lift_move {X Y : Finset ↥F} {Z : Finset α} :
    lift D X Z \ lift D Y Z ⊆ F := by
  intro x hx
  obtain ⟨y,he,_,_⟩ := lift_diff hx
  exact he ▸ y.property

end Erdos1183.Terminal.Giant
