import Erdos1183.TreeClosure
import Erdos1183.TreeTrial

/-! Board-local witnesses yield the uniform crossing allowance of two.
The deterministic obligation is restricted to laws of positive mass
and to actual roots on which none of the catalogue tests fires. -/

namespace Erdos1183.Tree.Compare
open Finset Address Erdos1183.Tree.Dyadic Growth Growth.Design
open scoped Classical BigOperators

variable {β κ Ω ι : Type} {B N L H m Q : ℕ} {v : Kit H}
    {F : Profile B} {C : Catalogue β κ Ω ι} {e₀ : ℕ → ℕ}
    {ω : Ω} {w : ℕ → Bool} {f : ℕ → ℕ → ℝ} {K : ℝ}

def Verified (v : Kit H) (m Q : ℕ) (F : Profile B) (C : Catalogue β κ Ω ι)
    (e₀ : ℕ → ℕ) (N L : ℕ) (ω : Ω) (w : ℕ → Bool) (f : ℕ → ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ (α : Type) [PartialOrder α] [Fintype α] [DecidableEq α]
    (wt : α → ℕ) (x : ℕ) (b : Bool)
    (hw : ∀ y, 0 < wt y) (hfit : (Node.root α x).Feasible wt w b N),
    L ≤ weight wt univ+1 →
    ∀ hp : ¬ (C.system F).fails (N+1) (root x (weight wt univ+1)) ω,
      let R : Board α β κ Ω ι :=
        ⟨B,F,C,N,x,wt,w,b,ω,Defect.bill N f,K,charge v m F.c Q wt,hw,hfit,hp⟩
      R.Gate e₀ L f → Vetted R v m Q e₀ L

theorem Verified.contract (h : Verified v m Q F C e₀ N L ω w f K) :
    Contract F C e₀ N L ω w f 2 K := by
  intro α _ _ _ wt x b hw hfit hl hp
  refine ⟨charge v m F.c Q wt,charge_nn v m F.c Q wt,?_⟩
  intro hg
  exact (h α wt x b hw hfit hl hp hg).close hg rfl

end Erdos1183.Tree.Compare

