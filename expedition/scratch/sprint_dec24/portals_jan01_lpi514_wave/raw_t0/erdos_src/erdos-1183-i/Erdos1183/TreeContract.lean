import Erdos1183.TreePending
import Erdos1183.TreeLaunch

/-! Numeric thresholds and the terminal obligations on genuine boards.
The one-window tests and projection bounds now dispatch every ordinary
move; crossing settlements may be chosen after the policy. -/

namespace Erdos1183.Tree
open Finset Address Erdos1183.Tree.Dyadic Terminal
open scoped Classical BigOperators

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {B N L : ℕ} {e₀ : ℕ → ℕ}
    {F : Profile B} {C : Catalogue β κ Ω ι}
    {H K : ℝ} {w : ℕ → Bool} {ω : Ω} {f : ℕ → ℕ → ℝ}

theorem Dyadic.Profile.exponent_le (F : Profile B) : exponent B+4 ≤ F.c := by
  have hu := F.positive.1
  have hv : 0 < sliceRate B F.U := by unfold sliceRate; positivity
  have hl : 2*B ≤ sliceBase B F.U := (Nat.le_mul_of_pos_right _ hv).trans
    (Nat.le_mul_of_pos_left _ hv)
  have h₁ := F.row
  have h₂ := F.ratio
  have h₃ := F.gain
  unfold exponent
  omega

def Contract (F : Profile B) (C : Catalogue β κ Ω ι)
    (e₀ : ℕ → ℕ) (N L : ℕ) (ω : Ω) (w : ℕ → Bool) (f : ℕ → ℕ → ℝ) (H K : ℝ) : Prop :=
  ∀ (α : Type) [PartialOrder α] [Fintype α] [DecidableEq α]
    (wt : α → ℕ) (x : ℕ) (b : Bool)
    (hw : ∀ y, 0 < wt y) (hfit : (Node.root α x).Feasible wt w b N),
    L ≤ weight wt univ+1 →
    ∀ hp : ¬ (C.system F).fails (N+1) (root x (weight wt univ+1)) ω,
      ∃ cross : Stage α → ℝ,
      let R : Board α β κ Ω ι := ⟨B,F,C,N,x,wt,w,b,ω,Defect.bill N f,K,cross,hw,hfit,hp⟩
      (∀ v, 0 ≤ R.cross v) ∧
      (R.Gate e₀ L f →
        R.High e₀ L ∧ R.Stop e₀ L ∧ ∀ p : R.Policy, Nonempty (Board.Settlement p H))

theorem Contract.handles (h : Contract F C e₀ N L ω w f H K)
    (hs : C.Projection F N L) (hc : F.Covers e₀ N L w f)
    (hf : ∀ x n, 0 ≤ f x n) (hL : F.floor (exponent B) ≤ L) (hK : (2:ℝ)^L ≤ K) :
    Handles F C N (exponent B) ω w (Defect.bill N f) H K := by
  intro α _ _ _ wt x b hw hfit
  let P := Node.root α x
  have few : P.copies ≤ P.length wt := by
    have hh : P.copies = 1 := by simp [P,Node.copies,Node.root,Node.traces_nil]
    rw [hh]
    exact Nat.succ_pos _
  rcases Node.close_or hw few hfit hf hc hK with hz|⟨hl,hh,_⟩
  · exact .inl hz
  refine .inr ⟨hh,?_⟩
  intro hp
  obtain ⟨cross,hn,ht⟩ := h α wt x b hw hfit hl hp
  let R : Board α β κ Ω ι :=
    ⟨B,F,C,N,x,wt,w,b,ω,Defect.bill N f,K,cross,hw,hfit,hp⟩
  have hg : R.Gate e₀ L f := ⟨hL,hf,rfl,hK,hn,hc⟩
  obtain ⟨hh,ht,hs'⟩ := ht hg
  let p : R.Policy := hg.policy hs hh ht
  obtain ⟨pay⟩ := hs' p
  exact ⟨cross,⟨⟨p,pay⟩⟩⟩

end Erdos1183.Tree
