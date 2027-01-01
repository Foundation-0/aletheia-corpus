import Erdos1183.TerminalOnly
import Erdos1183.TreeWaves
import Erdos1183.GrowthMotion

/-! Two occurrences per fair letter uniformly above a chosen
cutoff, independent of the actual vertical step. -/

namespace Erdos1183.Terminal.Run
open Finset Word Growth Growth.Design
open scoped Classical
noncomputable section

variable {H m l a i s r j d z : ℕ} {v : Kit H} {U : Layout} {A : Finset ℕ}
variable {β : Type*} {G : ℤ → β}

theorem twice_fair (h : U.Moving m i s) (hd : U.Band i d) (ha : a ≤ i)
    (he : ∀ x y, G x = G y → U.plus m a i x = U.plus m a i y) (z : ℕ) :
    s+1 ≤ 2*keyCount G (row z d s) := by
  let f (t : ℕ) := G ((z:ℤ)+t*d)
  let Y := (row z d s).image fun x : ℕ => G x
  have hm : ∀ t ∈ range (s+1), f t ∈ Y := by
    intro t ht
    refine mem_image.mpr ⟨_,mem_row.mpr ⟨t,Nat.le_of_lt_succ (mem_range.mp ht),rfl⟩,?_⟩
    simp [f]
  have hc : 1*(range (s+1)).card ≤ Y.card*2 := by
    refine Fast.card_by_tag _ _ _ hm ?_
    intro T hT hh
    rw [one_mul]
    rcases T.eq_empty_or_nonempty with h₀|⟨t,ht⟩
    · simp [h₀]
    refine (card_le_card ?_).trans (h.twice ha hd he z (f t))
    exact fun u hu => mem_filter.mpr ⟨hT hu,hh u hu t ht⟩
  rw [one_mul,card_range,mul_comm] at hc
  exact hc

structure FairRange (v : Kit H) (A : Finset ℕ) (m l s : ℕ) : Prop where
  valid : H ≤ l
  top : l+1 < m
  inside : ∀ x ∈ A, x < v.book.D (m-1)
  room : Bits s (stretch l/256)

namespace FairRange

theorem locate (h : FairRange v A m l s) (hr : 0 < r)
    (hd : v.book.D l ≤ d) (hs : row z d r ⊆ A) :
    ∃ i, l ≤ i ∧ i+1 < m ∧ v.book.Band i d := by
  have hu := h.inside _ (hs (mem_row.mpr ⟨1,hr,rfl⟩))
  exact Tree.Remote.locate (v := ⟨z,d,r⟩) h.top hd (by change d < _;omega)

theorem moving (h : FairRange v A m l s) (hr : 0 < r) (hs : r ≤ s)
    (hl : l ≤ i) (hi : i+1 < m) : v.book.Moving m i r := by
  have := rel_stretch hl
  exact v.moving (h.valid.trans hl) hi hr ((h.room.sub hs).mono (by omega))

theorem half (h : FairRange v A m l s) (ha : a ≤ l) (hr : 0 < r) (hs : r ≤ s)
    (hd : v.book.D l ≤ d) (hA : row z d r ⊆ A) :
    r+1 ≤ 2*keyCount (v.book.plus m a l) (row z d r) := by
  obtain ⟨i,hl,hi,hb⟩ := h.locate hr hd hA
  refine twice_fair (h.moving hr hs hl hi) hb (ha.trans hl) ?_ z
  intro x y he
  exact Layout.key_eq.mpr ((Layout.key_eq.mp he).mono le_rfl hl le_rfl)

end FairRange
end
end Erdos1183.Terminal.Run
