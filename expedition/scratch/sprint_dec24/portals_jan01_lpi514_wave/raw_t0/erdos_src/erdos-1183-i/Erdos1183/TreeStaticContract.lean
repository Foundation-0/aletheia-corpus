import Erdos1183.TreeStaticRows
import Erdos1183.TreeHistory

/-! A tree contract whose only residual hypotheses concern actual
legal addresses and the fixed scalar margins at the root. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Terminal Terminal.Run Growth Growth.Design Word Remote Incoming
open Erdos1183.Tree.Dyadic Filter
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f g : ℕ → ℕ → ℝ}
    {H B n m N k L Q τ J C : ℕ} {v : Kit H} {r : Address} {S : Finset ℕ}
    {F : Profile B} {A : Setup F} {D : Recipe.Tuning} {w : ℕ → Bool} {b : Bool}

variable {cat : Catalogue β κ Ω ι} {ω : Ω} {K : ℝ}

structure Ready (A : Setup F) (v : Kit H) (m τ : ℕ) (cat : Catalogue β κ Ω ι)
    (e₀ : ℕ → ℕ) (N L : ℕ) (ω : Ω) (w : ℕ → Bool) (f : ℕ → ℕ → ℝ) : Prop where
  enough : A.rate ≤ L
  top : idx (N+1) < m
  roof : N < v.book.D (m-1)
  scales : ∀ n ≥ L, A.Scales H n
  tested : ∀ r b, Address.Eligible F e₀ N L w b f r → Address.Past F r → cat.Passes ω r →
    Remote.Truncated v.book m (padAt r.n) r.region → Served A v m τ r w b

namespace Ready
variable {W : Setup R.F}

theorem majorant (p : Ready A v m τ cat e₀ N L ω w f) (h : ∀ x n, f x n ≤ g x n) :
    Ready A v m τ cat e₀ N L ω w g :=
  {p with tested := fun r b hr => p.tested r b (hr.smaller h)}

theorem close (p : Ready W v m τ R.C e₀ R.N L R.sample R.word f)
    (hg : R.Gate e₀ L f) (hc : R.cross = Compare.charge v m R.F.c W.heavy.Q R.wt) :
    R.High e₀ L ∧ R.Stop e₀ L ∧ ∀ z : R.Policy, Nonempty (Board.Settlement z 2) := by
  have hr : (W.rate:ℝ) ≤ R.rate := le_trans
    (by exact_mod_cast p.enough.trans (Nat.lt_two_pow_self.le : L ≤ 2^L)) hg.large
  have hz (s : Tree.Stage α) : Remote.fees (Remote.global v m R.F.c) R.wt W.heavy.Q s ≤ R.cross s := by
    rw [hc]
    exact le_add_of_nonneg_right (Sweep.fees_nn ..)
  have hm (s : Tree.Stage α) : Sweep.fees v m R.F.c R.wt s ≤ R.cross s := by
    rw [hc]
    exact le_add_of_nonneg_left (Remote.fees_nn ..)
  have hi (s : Tree.Stage α) (hs : R.Pending e₀ L s) :
      Served W v m τ (s.label R.wt) R.word R.color := by
    refine p.tested _ _ (hs.eligible hg) hs.reached.inherited_offsets hs.passes ?_
    rw [Stage.label,Address.region_eq]
    have h := p.scales _ hs.big
    have z := h.good (idx (s.P.length R.wt)) (by omega) le_rfl
    exact truncate hg hs (hz s) (z.hidden.trans z.exact_le) z.enough
  have hf : Frugal R H e₀ L := fun s hs =>
    (hi s hs).cap hg hs (hz s)
  refine ⟨?_,?_,?_⟩
  · intro s hs l
    exact (hi s hs).high hg hs (hz s) (hm s) hr l
  · intro s hs hl
    exact (hi s hs).stop hg hs (hz s) hr p.top p.roof hl
  intro z
  have hu := Remote.standard v z hg hf.remote hz
  have ha := Sweep.portion v m z hg hf.angular
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact ⟨(hu.combine ha).finish (fun s => (congrFun hc s).le)⟩

theorem contract (p : Ready A v m τ cat e₀ N L ω w f) :
    Contract F cat e₀ N L ω w f 2 K := by
  intro α _ _ _ wt x b hw hfit _ hp
  let R : Board α β κ Ω ι :=
    ⟨B,F,cat,N,x,wt,w,b,ω,Defect.bill N f,K,Compare.charge v m F.c A.heavy.Q wt,hw,hfit,hp⟩
  refine ⟨R.cross,Compare.charge_nn v m F.c A.heavy.Q wt,?_⟩
  intro hg
  exact close (R := R) p hg rfl

end Ready
end
end Erdos1183.Tree.Compare.Clock.Setup



