import Erdos1183.CleanOrigin

/-!
At the old level test for erasure whenever the row is eligible.
The final trial is tested only for same-level or promoted rows.
The trigger in the final case uses only the preceding prefix.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s n m t b : ℕ} {z : Word s} {q : State s} {g : Step s}

namespace Step

def eraseTest {K : Type*} (g : Step s) (q : State s) (z : Word s) (n m : ℕ)
    (key : Fin s → K) :=
  (Test.erase key (g.masks.through (q.level-1)) q z m g.live g.threshold).active
    (q.level < g.last ∧ q.Good z n)

def refreshTest {K : Type*} (g : Step s) (q : State s) (z : Word s) (n m : ℕ)
    (key : Fin s → K) :=
  (Test.settle key (g.masks.through (g.last-1)) q.word z m).active
    (g.refresh q ∧ q.Good z n)

def checked {κ : ℕ → Type*} (g : Step s) (q : State s) (z : Word s) (n m : ℕ)
    (key : ∀ h, Fin s → κ h) (x : ∀ h, κ h → Bool) :=
  (∀ h, 0 < h → h ≤ g.last → g.masks.trial h = draw (key h) (x h)) ∧
  x q.level ∉ (g.eraseTest q z n m (key q.level)).bad ∧
  x g.last ∉ (g.refreshTest q z n m (key g.last)).bad

theorem preserves {κ : ℕ → Type*} {key : ∀ h, Fin s → κ h} {x : ∀ h, κ h → Bool}
    (h : g.checked q z n m key x) (hp : 0 < q.level) (hl : q.level ≤ g.last)
    (hq : q.Good z n) : (g.evolve q).Good z m := by
  by_cases hr : g.refresh q
  · exact Test.apply_refresh (hp.trans_le hl) (h.1 _ (hp.trans_le hl) le_rfl) hr
      (Test.pass h.2.2 ⟨hr,hq⟩)
  · have ht := lt_of_le_of_ne hl (fun he => hr (Or.inl he))
    exact Test.apply_erase hp hl (h.1 _ hp hl) hr (Test.pass h.2.1 ⟨ht,hq⟩)

variable {K : Type*} [Fintype K] [DecidableEq K] {key : Fin s → K} {p : ℝ}

theorem erase_risk (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : Double key)
    (hgap : 16*((n:ℝ)+1)*p ≤ (n:ℝ)+1-m) :
    (g.eraseTest q z n m key).demand hp ≤ Real.exp (-((n:ℝ)+1-m)/8) :=
  Test.active_bound hp _ _ (Real.exp_pos _).le fun h =>
    Test.demand_erase hp hk h.2 hgap _

theorem same_risk (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : Double key)
    (hgap : 16*((n:ℝ)+1)*p ≤ (n:ℝ)+1-m) :
    (g.refreshTest q z n m key).demand hp ≤ Real.exp (-((n:ℝ)+1-m)/8) :=
  Test.active_bound hp _ _ (Real.exp_pos _).le fun h =>
    Test.demand_same hp hk h.2 hgap

theorem promotion_risk (hp : p ∈ Set.Icc (0:ℝ) 1) (hp' : p ≤ 1/2)
    (hk : Double key) (hl : q.level < g.last) (hw : g.live = true → g.last ≤ q.level+1)
    (hm : (m : ℝ) ≤ g.threshold*p/2) :
    (g.refreshTest q z n m key).demand hp ≤ Real.exp (-(g.threshold*p)/32) := by
  refine Test.active_bound hp _ _ (Real.exp_pos _).le fun h => ?_
  have ha := h.1.resolve_left (ne_of_lt hl)
  exact Test.demand_promotion hp hp' hk ha (hw ha.2.1) hm

end Step

variable {κ : ℕ → ℕ → Type*}

structure Replay (s : ℕ) (κ : ℕ → ℕ → Type*) where
  key : ∀ t h, Fin s → κ t h
  x : ∀ t h, κ t h → Bool
  allowance : ℕ → ℕ

namespace Replay

def checked (r : Replay s κ) (z : Word s) : ℕ → State s → List (Step s) → Prop
  | _, _, [] => True
  | t, q, g::gs =>
    g.checked q z (r.allowance t) (r.allowance (t+1)) (r.key t) (r.x t) ∧
    r.checked z (t+1) (g.evolve q) gs

theorem secure {r : Replay s κ} {L : List (Step s)} (h : r.checked z t q L)
    (ho : ordered b L) (hp : 0 < q.level) (hq : q.level ≤ b)
    (hstart : q.Good z (r.allowance t)) :
    (run q L).Good z (r.allowance (t+L.length)) := by
  induction L generalizing b t q with
  | nil => simpa [run] using hstart
  | cons g gs ih =>
    have hl := hq.trans ho.1
    have hn := g.level_mono hl
    have hc := ih h.2 ho.2 (hp.trans_le hn.1) hn.2 (g.preserves h.1 hp hl hstart)
    simp only [run,List.length_cons]
    rw [show t + (gs.length+1) = t+1+gs.length by omega]
    exact hc

theorem entire {o : Origin s} {r : Replay s κ} {L : List (Step s)}
    {K : Type*} {key : Fin s → K} {x : K → Bool}
    (hm : r.allowance t ≤ o.large) (hg : o.guarded z (o.last+1))
    (ht : o.masks.trial o.last = draw key x)
    (hf : x ∉ (o.finalTest z (r.allowance t) key).bad)
    (ho : ordered o.last L) (h : r.checked z t o.initial L) :
    r.allowance (t+L.length) < (errors (run o.initial L).word z).card :=
  (secure h ho o.positive le_rfl (o.finish hm hg ht hf)).actual

end Replay
end
end Erdos1183.Near
