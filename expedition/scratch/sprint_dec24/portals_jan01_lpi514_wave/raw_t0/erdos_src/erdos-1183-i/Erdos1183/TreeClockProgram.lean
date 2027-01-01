import Erdos1183.TreeClockQuery

/-! Every remaining deterministic test is on a finite address and
a word, with no mention of an underlying poset. The same crossing
payments work for all choices of clocks meeting the stated margins. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Address Erdos1183.Tree.Dyadic Terminal Terminal.Run Growth Growth.Design Word Incoming
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f g : ℕ → ℕ → ℝ}
    {H B c n m L N Q j : ℕ} {v : Kit H} {C : Catalogue β κ Ω ι} {F : Profile B}
    {r : Address} {word : ℕ → Bool} {color : Bool} {rate : ℝ} {ω : Ω}

structure Program (v : Kit H) (m Q : ℕ) (F : Profile B) (C : Catalogue β κ Ω ι)
    (e₀ : ℕ → ℕ) (N L : ℕ) (ω : Ω) (word : ℕ → Bool) (f : ℕ → ℕ → ℝ) (rate : ℝ) : Prop where
  active : ∀ r b, Address.Eligible F e₀ N L word b f r → C.Passes ω r →
    ∃ q : Query H B F.c r.n, q.Active F v m r word b rate
  heavy : ∀ r b, Address.Eligible F e₀ N L word b f r → C.Passes ω r →
    ∀ j, lg r.n/F.stop ≤ j → j*F.c ≤ lg r.n →
      ∃ q : Query H B F.c r.n, q.Heavy F v m Q j r word b rate

namespace Program

theorem majorant (h : Program v m Q F C e₀ N L ω word f rate) (hf : ∀ x n, f x n ≤ g x n) :
    Program v m Q F C e₀ N L ω word g rate :=
  ⟨fun _ _ hr => h.active _ _ (hr.smaller hf),fun _ _ hr => h.heavy _ _ (hr.smaller hf)⟩

theorem close (p : Program v m Q R.F R.C e₀ R.N L R.sample R.word f R.rate)
    (hg : R.Gate e₀ L f) (hc : R.cross = charge v m R.F.c Q R.wt) :
    R.High e₀ L ∧ R.Stop e₀ L ∧ ∀ z : R.Policy, Nonempty (Board.Settlement z 2) := by
  have hz (s : Tree.Stage α) : Remote.fees (Remote.global v m R.F.c) R.wt Q s ≤ R.cross s := by
    rw [hc]
    exact le_add_of_nonneg_right (Sweep.fees_nn ..)
  have hm (s : Tree.Stage α) : Sweep.fees v m R.F.c R.wt s ≤ R.cross s := by
    rw [hc]
    exact le_add_of_nonneg_left (Remote.fees_nn ..)
  have hf : Frugal R H e₀ L := by
    intro s hs
    obtain ⟨q,hq⟩ := p.active _ _ (hs.eligible hg) hs.passes
    exact ⟨q.recipe,q.plan,rfl,q.z.early q.h,((Query.ready hq.check hs).full hg hs
      (hz s)).cap_active hs⟩
  refine ⟨?_,?_,?_⟩
  · intro s hs l
    obtain ⟨q,hq⟩ := p.active _ _ (hs.eligible hg) hs.passes
    exact hq.high hg hs (hz s) (hm s) l
  · intro s hs hl
    obtain ⟨h₁,h₂⟩ := stop_count hs.reached hl
    obtain ⟨q,hq⟩ := p.heavy _ _ (hs.eligible hg) hs.passes _ h₁ h₂
    exact hq.stop hg hs hl (hz s)
  intro z
  have hu := Remote.standard v z hg hf.remote hz
  have ha := Sweep.portion v m z hg hf.angular
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact ⟨(hu.combine ha).finish (fun s => (congrFun hc s).le)⟩

theorem contract (h : Program v m Q F C e₀ N L ω word f rate) :
    Contract F C e₀ N L ω word f 2 rate := by
  intro α _ _ _ wt x b hw hfit _ hp
  let R : Board α β κ Ω ι :=
    ⟨B,F,C,N,x,wt,word,b,ω,Defect.bill N f,rate,charge v m F.c Q wt,hw,hfit,hp⟩
  refine ⟨R.cross,charge_nn v m F.c Q wt,?_⟩
  intro hg
  exact close (R := R) h hg rfl

end Program
end
end Erdos1183.Tree.Compare.Clock
