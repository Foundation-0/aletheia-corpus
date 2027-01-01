import Erdos1183.TreeHighClose
import Erdos1183.TreeStopClose
import Erdos1183.TreeContract

/-! Close both tree decisions and settle all their crossing costs.
The outstanding tests are attached only to actual pending vertices,
and have no dependence on a subsequently selected policy. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Neighbourhood Terminal.Run Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {m L H B Q : ℕ} {v : Kit H}

def charge (v : Kit H) (m c Q : ℕ) (wt : α → ℕ) (s : Tree.Stage α) :=
  Remote.fees (Remote.global v m c) wt Q s + Sweep.fees v m c wt s

theorem charge_nn (v : Kit H) (m c Q : ℕ) (wt : α → ℕ) (s : Tree.Stage α) :
    0 ≤ charge v m c Q wt s :=
  add_nonneg (Remote.fees_nn ..) (Sweep.fees_nn ..)

structure Vetted (R : Board α β κ Ω ι) (v : Kit H) (m Q : ℕ) (e₀ : ℕ → ℕ) (L : ℕ) : Prop where
  active : ∀ s, R.Pending e₀ L s → R.F.Light s.P R.wt →
    ∃ (P : Recipe) (u : BandPlan H R.B R.F.c P) (S : Finset ℕ),
      u.Early ∧ BandPlan.AtNode R u v m S s ∧ u.Checks v m S ∧
      P.b = Nat.log 2 P.N / sliceBase R.B R.F.R ∧ (P.coefficient:ℝ)+1 ≤ R.rate
  heavy : ∀ s, R.Pending e₀ L s → ¬ R.F.Light s.P R.wt →
    ∃ (P : Recipe) (u : BandPlan H R.B R.F.c P) (r : u.StopPlan v m R.F.stop)
      (S : Finset ℕ), P.Q = Q ∧ u.Early ∧ BandPlan.StopTests R r S s ∧
      (Incoming.quoteCost r.C (fibreCost r.k 1):ℝ) ≤ R.rate+1 ∧
      ((8*P.coefficient:ℕ):ℝ) ≤ R.rate+1

namespace Vetted
variable (h : Vetted R v m Q e₀ L)
include h

theorem frugal : Frugal R H e₀ L := by
  intro s hs
  by_cases hl : R.F.Light s.P R.wt
  · obtain ⟨P,u,_,he,t,_⟩ := h.active s hs hl
    exact ⟨P,u,t.length,he,t.cap_active hs⟩
  obtain ⟨P,u,_,_,_,he,t,_⟩ := h.heavy s hs hl
  exact ⟨P,u,t.node.length,he,t.node.cap_active hs⟩

theorem close (hg : R.Gate e₀ L f) (hc : R.cross = charge v m R.F.c Q R.wt) :
    R.High e₀ L ∧ R.Stop e₀ L ∧ ∀ p : R.Policy, Nonempty (Board.Settlement p 2) := by
  have hz (s : Tree.Stage α) : Remote.fees (Remote.global v m R.F.c) R.wt Q s ≤ R.cross s := by
    rw [hc]
    exact le_add_of_nonneg_right (Sweep.fees_nn ..)
  have hm (s : Tree.Stage α) : Sweep.fees v m R.F.c R.wt s ≤ R.cross s := by
    rw [hc]
    exact le_add_of_nonneg_left (Remote.fees_nn ..)
  refine ⟨?_,?_,?_⟩
  · intro s hp l
    obtain ⟨P,u,S,he,t,ht,hb,hr⟩ := h.active s hp l.light
    exact t.active hg hp (hz s) (hm s) he ht hr l (t.cutoff l hb)
  · intro s hp hl
    obtain ⟨P,u,r,S,hq,_,t,h₁,h₂⟩ := h.heavy s hp hl
    exact t.close hg hp hl (hq.symm ▸ hz s) h₁ h₂
  intro p
  have hu := Remote.standard v p hg h.frugal.remote hz
  have ha := Sweep.portion v m p hg h.frugal.angular
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact ⟨(hu.combine ha).finish (fun s => (congrFun hc s).le)⟩

end Vetted
end
end Erdos1183.Tree.Compare
