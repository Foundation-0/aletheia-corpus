import Erdos1183.CleanSeries
import Erdos1183.CleanReplay

/-!
The same private-trial bound applies to an original row or the first
promotion. A shortage certificate may always be moved to the complement
of the last entering mask. The earlier shortage index is then irrelevant.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s m b L : ℕ} {K ι : Type*} {a : Series s K ι} {z : Word s}

theorem Origin.guarantee {o : Origin s} (hg : o.guarded z (o.last+1)) :
    o.quota o.last ≤ (o.mask o.last).card ∨
    o.large < (errors o.word z \ o.mask o.last).card := by
  rcases o.fork hg with hc|⟨j,hj,_,_,he⟩
  · exact Or.inl (hc o.last (Nat.lt_succ_self _))
  have hn : o.mask o.last ⊆ o.mask j := by
    have hp := o.positive
    cases j with
    | zero =>
      generalize o.last = k at *
      cases k with
      | zero => omega
      | succ k => exact Subset.trans (o.masks.nested (Nat.zero_le _)) o.entered
    | succ j =>
      generalize o.last = k at *
      cases k with
      | zero => omega
      | succ k => exact o.masks.nested (by omega)
  refine Or.inr (he.trans_le (card_le_card ?_))
  intro i hi
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, fun h => (mem_sdiff.mp hi).2 (hn h)⟩

namespace Series

def swept (a : Series s K ι) (x : ι → Bool) := select univ a.loss x

def Tracks (a : Series s K ι) (x : ι → Bool) (h : ℕ) (gs : List (Step s)) :=
  ∀ g ∈ gs, ∀ i ∈ g.masks.trial h, ∃ k ∈ a.later i, x k = true

theorem Tracks.touched_sub {x : ι → Bool} {h : ℕ} {gs : List (Step s)}
    (ht : a.Tracks x h gs) : touched h gs ⊆ a.swept x := by
  intro i hi
  obtain ⟨g,hg,hi⟩ := mem_touched.mp hi
  exact mem_filter.mpr ⟨mem_univ _,ht g hg _ hi⟩

def slips (a : Series s K ι) (x : ι → Bool) (w z : Word s) (I : Sites s) (m : ℕ) :=
  (errors (flip w (I ∩ draw a.first x)) z \ a.swept x).card ≤ m

theorem slips.coin {x : ι → Bool} {w : Word s} {I : Sites s} (h : a.slips x w z I m) :
    (select I (a.saved (some (opposite w z))) x).card ≤ m := by
  apply le_trans (card_le_card _) h
  intro i hi
  obtain ⟨hi,hs,hn⟩ := mem_filter.mp hi
  have he : i ∈ select I (fun i => ask (a.first i) (opposite w z i)) x :=
    mem_filter.mpr ⟨hi,hs⟩
  rw [ask_mismatch] at he
  exact mem_sdiff.mpr ⟨(mem_inter.mp he).2, fun h' => hn (mem_filter.mp h').2⟩

theorem slips.short {x : ι → Bool} {w : Word s} {I : Sites s} (h : a.slips x w z I m) :
    (select (errors w z \ I) (a.saved none) x).card ≤ m := by
  apply le_trans (card_le_card _) h
  intro i hi
  obtain ⟨hi,_,hn⟩ := mem_filter.mp hi
  rw [← errors_off w z (show I ∩ draw a.first x ⊆ I from inter_subset_left)] at hi
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, fun h' => hn (mem_filter.mp h').2⟩

theorem failure {x : ι → Bool} {h : ℕ} {gs : List (Step s)} {w : Word s}
    {E I : Sites s} (hp : 0 < h) (ho : ordered h gs) (ht : a.Tracks x h gs)
    (he : E = I ∩ draw a.first x)
    (hf : ¬ (run (State.clear (flip w E) h) gs).Good z m) :
    a.slips x w z I m := by
  subst E
  refine le_trans (card_le_card ?_) (outside_later ho hp le_rfl _ hf)
  intro i hi
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun h' => (mem_sdiff.mp hi).2 (ht.touched_sub h')⟩

theorem original {x : ι → Bool} {o : Origin s} {gs : List (Step s)}
    (ho : ordered o.last gs) (ht : a.Tracks x o.last gs)
    (he : o.masks.trial o.last = draw a.first x)
    (hf : ¬(run o.initial gs).Good z m) :
    a.slips x o.word z (o.mask o.last) m :=
  failure o.positive ho ht (o.extend.trans (by rw [he])) hf

theorem promotion {x : ι → Bool} {g : Step s} {q : State s} {gs : List (Step s)}
    (h : g.promotes q) (hw : g.last ≤ q.level+1)
    (ho : ordered g.last gs) (ht : a.Tracks x g.last gs)
    (he : g.masks.trial g.last = draw a.first x)
    (hf : ¬(run (g.evolve q) gs).Good z m) :
    g.threshold ≤ (g.masks.through q.level).card ∧
    a.slips x q.word z (g.masks.through q.level) m := by
  have hl := h.1
  have hp : 0 < g.last := by omega
  rw [g.evolve_refresh (Or.inr h)] at hf
  refine ⟨h.2.2,failure hp ho ht ?_ hf⟩
  rw [Step.edit,g.masks.extend_eq hp,show g.last-1 = q.level by omega,he]

end Series
end
end Erdos1183.Near
