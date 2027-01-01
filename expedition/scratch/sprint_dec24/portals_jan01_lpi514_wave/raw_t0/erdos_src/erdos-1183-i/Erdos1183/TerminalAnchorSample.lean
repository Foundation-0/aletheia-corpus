import Erdos1183.TerminalAnchorFour
import Mathlib.Data.Fin.Tuple.Basic

/-! Extract an ordered sample under a common anchor by appending
one row at a time. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open Word.Layout.Rows
open scoped Classical
noncomputable section

variable {P : World} {i n d t q : ℕ} {J S A : Finset ℕ}

theorem append {x : Fin q → ℕ} {y : ℕ}
    (hx : ∀ j, x j ∈ J ∧ (oldTimes P i n d x j).card ≤ 3)
    (hy : y ∈ J) (hr : (repeats P i n d x y).card ≤ 3) :
    ∃ z : Fin (q+1) → ℕ, ∀ j, z j ∈ J ∧ (oldTimes P i n d z j).card ≤ 3 := by
  let z : Fin (q+1) → ℕ := Fin.snoc x y
  have hz : z (Fin.last q) = y := by simp [z]
  have hu (j : Fin q) : z j.castSucc = x j := by simp [z]
  refine ⟨z,fun j => Fin.lastCases ?_ (fun k => ?_) j⟩
  · refine ⟨by rwa [hz],le_trans (card_le_card ?_) hr⟩
    intro r hs
    obtain ⟨a,b,hb,c,hc⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨a,⟨b.val,hb⟩,c,?_⟩
    rw [hz,show b = (⟨b.val,hb⟩ : Fin q).castSucc from rfl,hu] at hc
    exact hc
  · refine ⟨by rw [hu];exact (hx _).1,le_trans (card_le_card ?_) (hx k).2⟩
    intro r hs
    obtain ⟨a,b,hb,c,hc⟩ := mem_filter.mp hs
    have hb' : b.val < q := lt_trans (show b.val < k.val from hb) k.isLt
    refine mem_filter.mpr ⟨a,⟨b.val,hb'⟩,hb,c,?_⟩
    rw [hu,show b = (⟨b.val,hb'⟩ : Fin q).castSucc from rfl,hu] at hc
    exact hc

namespace FixedAt
variable (h : FixedAt P i d t J) (f : Fees P i)
include h f

theorem extract (hl : n ≤ length P i d) (hq : q ≤ 2^(4*i)) (hc : ¬ Cheap i d n J.card) :
    ∃ x : Fin q → ℕ, ∀ j, x j ∈ J ∧ (oldTimes P i n d x j).card ≤ 3 := by
  induction q with
  | zero => exact ⟨Fin.elim0,fun j => Fin.elim0 j⟩
  | succ q ih =>
    obtain ⟨x,hx⟩ := ih (by omega)
    have hy : ∃ y ∈ J, (repeats P i n d x y).card ≤ 3 := by
      by_contra! h'
      exact hc (h.four f hl (hl.trans h.sized.late) (by omega : q ≤ 2^(4*i)) x h')
    obtain ⟨y,hy,hr⟩ := hy
    exact append hx hy hr

theorem sample (hl : n ≤ length P i d) (hq : q ≤ 2^(4*i)) (ht : t < n)
    (hf : ∀ y ∈ J, (World.Ray.mk i y d n).Fits P S)
    (ha : ∀ y ∈ J, ∀ r < n, y+r*d ∈ A) (hc : ¬ Cheap i d n J.card) :
    ∃ x : Fin q → ℕ, (∀ j, x j ∈ J) ∧ Anchored P S A i n d t x := by
  have hn : length P i d ≤ n + budget i*i := le_of_not_gt fun hh => hc (h.distant f hh.le)
  obtain ⟨x,hx⟩ := h.extract f hl hq hc
  have hm (j : Fin q) := (hx j).1
  exact ⟨x,hm,ht,fun _ => ⟨hl,hn⟩,fun j => hf _ (hm j),fun j => ha _ (hm j),
    fun j k => h.span _ (hm j) _ (hm k),fun j k => h.common _ (hm j) _ (hm k),
    fun j => (hx j).2⟩

end FixedAt
end
end Erdos1183.Terminal.Run.Anchor
