import Erdos1183.TerminalCode
import Erdos1183.TerminalInterface

/-! A valuation together with an exact vector lift. The geometric
hypotheses concern only four-corner relations inside S. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {β : Type*} [AddCommGroup β]
variable {R : ℕ} {S : Finset ℕ} {tag : ℕ → β}
variable {vec : ℕ → Fin R → ℚ} {x y z t : ℕ}

theorem Preserves.sum (h : Preserves S tag)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (ht : t ∈ S) (he : x+t=y+z) :
    tag x + tag t = tag y + tag z :=
  sub_eq_zero.mp (h ⟨x,y,z,t⟩ ⟨hx,hy,hz,ht,he⟩)

structure Modular (S : Finset ℕ) (tag : ℕ → β) (vec : ℕ → Fin R → ℚ) : Prop where
  values : Preserves S tag
  vectors : Preserves S vec
  recover : ∀ x ∈ S, ∀ y ∈ S, tag x = tag y → vec x = vec y → x = y
  orth : ∀ q : Quad, q.In S → tag q.x = tag q.y → tag q.x = tag q.z → tag q.x = tag q.t →
    (vec q.y - vec q.x) ⬝ᵥ (vec q.z - vec q.x) = 0

theorem Modular.repeat_eq (h : Modular S tag vec)
    (hx : x ∈ S) (hy : y ∈ S) (ht : t ∈ S) (he : x+t=y+y)
    (hxy : tag x = tag y) (hxt : tag x = tag t) : x = y := by
  have hu : (vec y - vec x) ⬝ᵥ (vec y - vec x) = 0 :=
    h.orth ⟨x,y,y,t⟩ ⟨hx,hy,hy,ht,he⟩ hxy hxy hxt
  exact h.recover x hx y hy hxy (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hu)).symm

theorem Preserves.shift_eq (h : Preserves S tag)
    (hx : x ∈ S) (hy : y ∈ S) (hxt : x+t ∈ S) (hyt : y+t ∈ S)
    (he : tag x = tag y) : tag (x+t) = tag (y+t) := by
  have hs := h.sum hy hx hyt hxt (by omega)
  rw [he] at hs
  exact add_left_cancel hs

theorem Preserves.shift_sub (h : Preserves S tag)
    (hx : x ∈ S) (hy : y ∈ S) (hxt : x+t ∈ S) (hyt : y+t ∈ S) :
    tag (x+t) - tag (y+t) = tag x - tag y := by
  rw [sub_eq_sub_iff_add_eq_add,add_comm _ (tag y)]
  exact h.sum hy hx hyt hxt (by omega)

variable {α : Type*} [DecidableEq α] {wt : α → ℕ}
variable {X U V W Z : Finset α} {a D : ℕ}

theorem Modular.pairs (h : Modular S tag vec)
    (hs : ∀ U ⊆ X, a+weight wt U ∈ S)
    (hU : U ⊆ X) (hV : V ⊆ X) (hW : W ⊆ X) (hZ : Z ⊆ X)
    (hd : Disjoint (U ∪ V) (W ∪ Z))
    (he : tag (a+weight wt U) = tag (a+weight wt V))
    (hf : tag (a+weight wt W) = tag (a+weight wt Z)) :
    (vec (a+weight wt U) - vec (a+weight wt V)) ⬝ᵥ
      (vec (a+weight wt W) - vec (a+weight wt Z)) = 0 := by
  have hadd : ∀ Y ⊆ U ∪ V, ∀ T ⊆ W ∪ Z, a+weight wt Y+weight wt T ∈ S := by
    intro Y hy T ht
    have hm := hs (Y ∪ T) (union_subset (hy.trans (union_subset hU hV))
      (ht.trans (union_subset hW hZ)))
    rw [weight,sum_union (hd.mono hy ht),← Nat.add_assoc] at hm
    exact hm
  have hvz := hadd V subset_union_right Z subset_union_right
  have huz := hadd U subset_union_left Z subset_union_right
  have hvw := hadd V subset_union_right W subset_union_left
  have huw := hadd U subset_union_left W subset_union_left
  have hzv := hvz
  have hwv := hvw
  rw [Nat.add_right_comm] at hzv hwv
  have hxy := h.values.shift_eq (hs V hV) (hs U hU) hvz huz he.symm
  have hxz := h.values.shift_eq (hs Z hZ) (hs W hW) hzv hwv hf.symm
  have hzt := h.values.shift_eq (hs V hV) (hs U hU) hvw huw he.symm
  rw [Nat.add_right_comm,Nat.add_right_comm a (weight wt W)] at hxz
  rw [← h.vectors.shift_sub (hs U hU) (hs V hV) huz hvz,
    ← h.vectors.shift_sub (hs W hW) (hs Z hZ) hwv hzv]
  rw [Nat.add_right_comm a (weight wt W),Nat.add_right_comm a (weight wt Z)]
  exact h.orth ⟨_,_,_,_⟩ ⟨hvz,huz,hvw,huw,by dsimp; omega⟩ hxy hxz (hxz.trans hzt)

theorem Modular.tests [DecidableEq β] [Fintype β] (h : Modular S tag vec)
    (hs : ∀ U ⊆ X, a+weight wt U ∈ S) (hD : Fintype.card β ≤ 2^D) :
    CodeTests wt X (fun U => tag (a+weight wt U)) (fun U => vec (a+weight wt U)) D := by
  refine ⟨(card_le_univ _).trans hD,?_,?_⟩
  · intro U hu V hv he hf
    exact Nat.add_left_cancel (h.recover _ (hs U hu) _ (hs V hv) he hf)
  · exact fun _ hU _ hV _ hW _ hZ => h.pairs hs hU hV hW hZ

end Erdos1183.Terminal
