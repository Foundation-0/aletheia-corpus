import Erdos1183.CleanEvent
import Erdos1183.CleanCompiledPass

/-!
Changing the admission mask at an old origin is harmless if all masks
from W onwards and the entering word are unchanged. An old admission
shortage already certifies many errors outside every smaller mask.
-/
namespace Erdos1183.Near
open Finset
open scoped Classical
noncomputable section

variable {s k : ℕ} {z : Word s} {o p : Origin s}

theorem Origin.guarded.remask
    (hg : o.guarded z k)
    (h₀ : p.quota 0 ≤ (p.mask 0).card)
    (hq : p.quota = o.quota)
    (hl : p.large = o.large)
    (hw : p.word = o.word)
    (hm : ∀ j, j+1 < k → p.mask (j+1) = o.mask (j+1)) :
    p.guarded z k := by
  intro j hj hc
  cases j with
  | zero => exact Or.inl h₀
  | succ j =>
    rw [p.off,hw,hm j hj,hq,hl]
    by_cases h : o.quota 0 ≤ (o.mask 0).card
    · have he : o.covered (j+1) := by
        intro a ha
        cases a with
        | zero => exact h
        | succ a =>
          simpa only [hq,hm a (ha.trans hj)] using hc (a+1) ha
      simpa only [o.off] using hg _ hj he
    · have hd := (hg 0 (by omega) (fun _ ha => by omega)).resolve_left h
      rw [o.off] at hd
      refine Or.inr (hd.trans_le (card_le_card ?_))
      have hs : o.mask (j+1) ⊆ o.mask 0 :=
        Subset.trans (o.masks.nested (Nat.zero_le j)) o.entered
      exact fun _ hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
        fun h' => (mem_sdiff.mp hi).2 (hs h')⟩

namespace Schedule

theorem Scale.admitted_all {J i : ℕ} {R : ℝ} (v : Scale J i s R) :
    quota J i s R 0 ≤ (univ : Sites s).card := by
  simp only [card_univ,Fintype.card_fin]
  apply Nat.cast_le (α := ℝ) |>.mp
  have hu := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) s) (Zrate_le J)
  linarith only [v.z_round,hu,Nat.cast_nonneg (α := ℝ) (quota J i s R 0)]

end Schedule
end
end Erdos1183.Near
