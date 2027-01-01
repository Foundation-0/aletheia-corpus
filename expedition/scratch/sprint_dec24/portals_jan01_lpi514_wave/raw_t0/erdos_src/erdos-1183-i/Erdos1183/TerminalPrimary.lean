import Erdos1183.TerminalPeaksLift

/-! The primary progression is selected on the exact support of the
heavy projection and takes its step from a bounded-divisor expansion
of the relevant weights. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {F : Finset α} {E : Finset (Finset α)}
variable {S D : Finset ℕ} {Q b d A e n L U : ℕ} {ok : ℕ → Prop}

def stepSet (D : Finset ℕ) (Q e : ℕ) : Prop := ∃ d ∈ D, Step d Q e

theorem stepSet.pos (h : stepSet D Q e) : 0 < e := by
  obtain ⟨d,_,hd⟩ := h
  exact hd.pos

theorem stepSet.range (hd : ∀ d ∈ D, L ≤ d ∧ d < U) (hQ : 0 < Q)
    (h : stepSet D Q e) : L ≤ Q*e ∧ e < U := by
  obtain ⟨d,hm,h⟩ := h
  obtain ⟨hl,hu⟩ := hd d hm
  by_cases hpos : 0 < d
  · exact ⟨hl.trans (Nat.le_of_dvd (Nat.mul_pos hQ h.pos) h.multiple),
      (Nat.le_of_dvd hpos h.divisor).trans_lt hu⟩
  · have hd0 := Nat.eq_zero_of_not_pos hpos
    rw [hd0] at h
    have heq := zero_dvd_iff.mp h.multiple
    exact (Nat.ne_of_gt (Nat.mul_pos hQ h.pos) heq).elim

structure Primary (S : Finset ℕ) (ok : ℕ → Prop) (b d A : ℕ) : Prop where
  step : ok d
  support : Terminal.row b d A ⊆ S
  cap : ∀ e, ok e → RowBound S e A

theorem Primary.exists_of_row (ho : ∀ e, ok e → 0 < e)
    (he : ok e) (hr : row b e n ⊆ S) :
    ∃ t d A, Primary S ok t d A ∧ n ≤ A := by
  let T := (range (S.card+1)).filter fun m => ∃ v f, ok f ∧ row v f m ⊆ S
  have hm : ∀ v f m, ok f → row v f m ⊆ S → m ∈ T := by
    intro v f m hf hr
    have hcard := card_le_card hr
    rw [row_card (ho f hf)] at hcard
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),v,f,hf,hr⟩
  have hn := hm b e n he hr
  have hne : T.Nonempty := ⟨_,hn⟩
  obtain ⟨t,d,hd,hs⟩ := (mem_filter.mp (max'_mem T hne)).2
  refine ⟨t,d,T.max' hne,⟨hd,hs,?_⟩,le_max' _ _ hn⟩
  intro f hf v m h
  exact le_max' _ _ (hm _ _ _ hf h)

omit [Fintype α] in
theorem HasPeaks.primary (hp : HasPeaks wt E F D b) (hN : E.Nonempty)
    (hd : ∀ d ∈ D, 0 < d) (Q : ℕ) :
    ∃ t d A, Primary (idealWeights (inducedWeight wt F)) (stepSet D Q) t d A ∧ b ≤ A := by
  obtain ⟨I,hi⟩ := hN
  obtain ⟨d,hD,H,hp,hcard⟩ := hp.rich _ (mem_image_of_mem _ hi)
  have hatt : Attached (inducedWeight wt F) d b
      (weight (inducedWeight wt F) (Tree.restrict F I \ H)) H.card :=
    ⟨_,_,hp.cube,hcard,rfl,rfl⟩
  have hstep : stepSet D Q d := ⟨d,hD,Step.initial (hd d hD) Q⟩
  obtain ⟨t,e,A,hp,hc⟩ := Primary.exists_of_row (fun _ h => h.pos) hstep hatt.subset
  exact ⟨t,e,A,hp,hcard.trans hc⟩

end Erdos1183.Terminal
