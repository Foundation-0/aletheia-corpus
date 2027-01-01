import Erdos1183.TerminalWindow
import Erdos1183.TerminalBox

/-! For ordered pieces the reference weight of non-giants tracks
the actual non-giant contribution within one endpoint list per
side. A long advance forces at least one giant omission. -/

namespace Erdos1183.Terminal.Giant
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]
variable {I J G : Finset α} {wt : α → ℕ} {u v t s q T E : ℕ}

theorem split_weight (wt : α → ℕ) (I G : Finset α) :
    weight wt (I \ G) + weight wt (G ∩ I) = weight wt I := by
  have he : I \ (G ∩ I) = I \ G := by ext; simp
  rw [← he]
  exact sum_sdiff inter_subset_right

omit [DecidableEq α] in
theorem cap_weight (hw : ∀ x ∈ I, wt x ≤ T) (hc : I.card ≤ q) :
    weight wt I ≤ q*T := by
  have hh : weight wt I ≤ ∑ _x ∈ I, T := sum_le_sum hw
  rw [sum_const,Nat.nsmul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ hc)

theorem gap_weight (hw : ∀ x ∈ I \ J, wt x ≤ T) (hc : (I \ J).card ≤ q) :
    weight wt I ≤ weight wt J + q*T := by
  have h := cap_weight hw hc
  have h1 := weight_mono wt (show J ∩ I ⊆ J from inter_subset_left)
  have h2 := split_weight wt I J
  omega

namespace Window

variable [PartialOrder α] [Fintype α] {V : Window α}

structure Between (V : Window α) (u v : ℕ) (I : Finset α) : Prop where
  may : ∀ x ∈ I, V.lo x ≤ v
  must : ∀ x ∉ I, u ≤ V.hi x

theorem Between.bound (hi : V.Between u t I) (hj : V.Between t v J)
    (hb : V.Bound q) (hw : ∀ x ∉ G, wt x ≤ T) :
    weight wt (I \ G) ≤ weight wt (J \ G) + q*T := by
  refine gap_weight (fun x hx => hw x (mem_sdiff.mp (mem_sdiff.mp hx).1).2)
    ((card_le_card ?_).trans (hb t))
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hi',hn⟩ := mem_sdiff.mp hx
  exact mem_active.mpr ⟨hi.may x hi',hj.must x (fun h => hx' (mem_sdiff.mpr ⟨h,hn⟩))⟩

variable {A B : Finset α}

theorem Between.omits (hi : V.Between u v I) (hj : V.Between s t J)
    (ha : V.Between v v A) (hb : V.Between s s B)
    (hc : V.Bound q) (hw : ∀ x ∉ G, wt x ≤ T)
    (he : weight wt J ≤ weight wt I + E)
    (hgap : weight wt (A \ G) + 2*(q*T) + E < weight wt (B \ G)) :
    ∃ x ∈ G, x ∈ I ∧ x ∉ J := by
  by_contra! hn
  have hsub : G ∩ I ⊆ G ∩ J :=
    fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hn _ (mem_inter.mp hx).1 (mem_inter.mp hx).2⟩
  have h1 := hi.bound ha hc hw
  have h2 := hb.bound hj hc hw
  have h3 := weight_mono wt hsub
  have h4 := split_weight wt I G
  have h5 := split_weight wt J G
  omega

end Window

open Run _root_.Erdos1183.Tree

variable {β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq β] {J : Extension α} {M H : ℕ}

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem ref_between (J : Extension α) (ht : t ≤ Fintype.card α) :
    (clock α β).Between t t (liftBlock (J.J t) β) := by
  constructor
  · rintro (x|x) hx
    · exact (J.valid x).1.trans ((J.mem x t ht).mp (inl_mem_disjSum.mp hx))
    · exact Nat.zero_le _
  · rintro (x|x) hx
    · have h : t < J.entry x :=
        lt_of_not_ge fun hn => hx (inl_mem_disjSum.mpr ((J.mem x t ht).mpr hn))
      exact h.le.trans (J.valid x).2
    · exact ht

omit [DecidableEq β] [Fintype β] [PartialOrder β] in
theorem stable_span (h : Run.Stable J wt H M u v) (hm : 0 < M) :
    weight wt (J.J v \ J.J u) < M := by
  have he : weight wt (J.J v \ J.J u) + weight wt (J.J u) = weight wt (J.J v) :=
    sum_sdiff (J.inc h.ordered)
  have h1 := Nat.lt_mul_div_succ (weight wt (J.J v)) hm
  have h2 := Nat.mul_div_le (weight wt (J.J u)) M
  rw [← h.fixed.2.2,Nat.mul_succ] at h1
  omega

end Erdos1183.Terminal.Giant
