import Erdos1183.CleanStep

/-!
Persistence and one-time promotion along an arbitrary finite history.
The union of future erasures is overestimated by a fixed prefix trial
at every later height, independently of promotion status.
-/
namespace Erdos1183.Near
open Finset
open scoped Classical
noncomputable section

variable {s a b m n : ℕ} {q : State s} {z : Word s} {L : List (Step s)}

def run (q : State s) : List (Step s) → State s
  | [] => q
  | g :: gs => run (g.evolve q) gs

def ordered (b : ℕ) : List (Step s) → Prop
  | [] => True
  | g :: gs => b ≤ g.last ∧ ordered g.last gs

def touched (a : ℕ) : List (Step s) → Sites s
  | [] => ∅
  | g :: gs => g.masks.trial a ∪ touched a gs

theorem run_append (q : State s) (L K : List (Step s)) :
    run q (L ++ K) = run (run q L) K := by
  induction L generalizing q with
  | nil => rfl
  | cons g gs ih => exact ih (g.evolve q)

theorem mem_touched {i : Fin s} :
    i ∈ touched a L ↔ ∃ g ∈ L, i ∈ g.masks.trial a := by
  induction L with
  | nil => simp [touched]
  | cons g gs ih => simp [touched, ih]

theorem run_survives (h : ordered b L) (hq : q.level ≤ b) (ha : a ≤ q.level) (hp : 0 < a)
    (z : Word s) : q.openErrors z \ touched a L ⊆ (run q L).openErrors z := by
  induction L generalizing b q with
  | nil => simp [run, touched]
  | cons g gs ih =>
    have h₀ := hq.trans h.1
    have h₁ := g.level_mono h₀
    refine Subset.trans ?_ (ih h.2 h₁.2 (ha.trans h₁.1))
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    rw [touched, mem_union, not_or] at hn
    exact mem_sdiff.mpr ⟨g.off_gate h₀ ha hp z (mem_sdiff.mpr ⟨hi, hn.1⟩), hn.2⟩

theorem outside_later (h : ordered b L) (ha : 0 < a) (hb : a ≤ b)
    (w : Word s) (hfail : ¬ (run (State.clear w a) L).Good z m) :
    (errors w z \ touched a L).card ≤ m := by
  have ht := run_survives (q := State.clear w a) h hb le_rfl ha z
  rw [State.clear_errors] at ht
  exact (card_le_card ht).trans (Nat.le_of_not_gt hfail)

theorem shortage_outside_later (h : ordered b L) (ha : 0 < a) (hb : a ≤ b)
    (w : Word s) {N E : Sites s} (he : E ⊆ N)
    (hfail : ¬ (run (State.clear (flip w E) a) L).Good z m) :
    ((errors w z \ N) \ touched a L).card ≤ m := by
  refine le_trans (card_le_card ?_) (outside_later h ha hb _ hfail)
  rw [← errors_off w z he]
  intro i hi
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hi).1).1,(mem_sdiff.mp hi).2⟩

/-- A row may cross one fast boundary only while live. -/
def shortLive (a : ℕ) (L : List (Step s)) :=
  ∀ g ∈ L, g.live = true → g.last ≤ a+1

theorem run_level (hs : shortLive a L) (hq : q.level ≤ a+1) :
    (run q L).level ≤ a+1 := by
  induction L generalizing q with
  | nil => exact hq
  | cons g gs ih =>
    apply ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    by_cases hr : g.refresh q
    · rw [g.evolve_refresh hr]
      rcases hr with he|hp
      · exact (show g.last ≤ a+1 from he ▸ hq)
      · exact hs g (List.mem_cons_self ..) hp.2.1
    · rw [g.evolve_erase hr]
      exact hq

/-- The initiating promotion is found without knowing the result of its final trial.
The suffix bound applies to *any* eventual failure, including that very step. -/
theorem activation_witness (ho : ordered b L) (hs : shortLive a L)
    (hq : q.level = a) (hb : a ≤ b) (hnew : a < (run q L).level) :
    ∃ (pre : List (Step s)) (g : Step s) (post : List (Step s)),
      L = pre ++ g :: post ∧ (run q pre).level = a ∧
      g.promotes (run q pre) ∧ g.last = a+1 ∧
      g.threshold ≤ (g.masks.through a).card ∧ ordered (a+1) post ∧
      run q L = run (State.clear (flip (run q pre).word g.edit) (a+1)) post := by
  induction L generalizing q b with
  | nil => simp [run,hq] at hnew
  | cons g gs ih =>
    have h₀ := hb.trans ho.1
    by_cases h : g.promotes q
    · have h₁ := hs g (List.mem_cons_self ..) h.2.1
      have h₂ := h.1
      have hg : g.last = a+1 := by omega
      refine ⟨[],g,gs,rfl,hq,h,hg,?_,?_,?_⟩
      · rw [← hq]
        exact h.2.2
      · rw [← hg]
        exact ho.2
      · change run (g.evolve q) gs = run (State.clear (flip q.word g.edit) (a+1)) gs
        rw [g.evolve_refresh (Or.inr h), hg]
    · have hg : (g.evolve q).level = a := by
        by_cases hr : g.refresh q
        · rw [g.evolve_refresh hr]
          rcases hr with he|he
          · exact he.symm.trans hq
          · exact (h he).elim
        · rw [g.evolve_erase hr]
          exact hq
      obtain ⟨pre,u,post,he,hlev,hp,hl,ht,hord,hw⟩ :=
        ih ho.2 (fun u hu => hs u (List.mem_cons_of_mem _ hu)) hg h₀ hnew
      exact ⟨g::pre,u,post,by simp [he],hlev,hp,hl,ht,hord,hw⟩

theorem promoted_failure (ho : ordered b L) (hs : shortLive a L)
    (hq : q.level = a) (hb : a ≤ b) (hnew : a < (run q L).level)
    (hf : ¬(run q L).Good z m) :
    ∃ (pre : List (Step s)) (g : Step s) (post : List (Step s)),
      L = pre ++ g :: post ∧ g.last = a+1 ∧ g.threshold ≤ (g.masks.through a).card ∧
      (errors (flip (run q pre).word g.edit) z \ touched (a+1) post).card ≤ m := by
  obtain ⟨pre,g,post,he,_,_,hl,ht,hord,hw⟩ := activation_witness ho hs hq hb hnew
  rw [hw] at hf
  exact ⟨pre,g,post,he,hl,ht,outside_later hord (Nat.succ_pos a) le_rfl _ hf⟩

end
end Erdos1183.Near
