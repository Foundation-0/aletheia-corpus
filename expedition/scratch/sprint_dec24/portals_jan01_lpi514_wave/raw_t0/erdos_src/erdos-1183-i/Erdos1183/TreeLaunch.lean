import Erdos1183.TreeFinish
import Erdos1183.TreeWordRisk
import Erdos1183.Asymptotic

/-! Entry condition for the full finite transfer. The local defect
bill must dominate roots lacking a polynomial envelope. Every other
root with a passed address needs a board policy and a settlement. -/

namespace Erdos1183.Tree
open Finset Address Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {β κ Ω ι Θ : Type} {B N N₀ k : ℕ}
    {F : Profile B} {C : Catalogue β κ Ω ι}
    {H K D R : ℝ} {w : ℕ → Bool} {ω : Ω} {f : ℕ → ℝ}

def Handles (F : Profile B) (C : Catalogue β κ Ω ι)
    (N k : ℕ) (ω : Ω) (w : ℕ → Bool) (f : ℕ → ℝ) (H K : ℝ) : Prop :=
  ∀ (α : Type) [PartialOrder α] [Fintype α] [DecidableEq α]
    (wt : α → ℕ) (x : ℕ) (b : Bool)
    (hw : ∀ y, 0 < wt y) (hfit : (Node.root α x).Feasible wt w b N),
      let P := Node.root α x
      (P.score:ℝ) ≤ (K+1) * ((P.length wt:ℝ) + P.cost wt f) ∨
      (P.score ≤ P.length wt ^ k ∧
        ∀ hp : ¬ (C.system F).fails (N+1) (root x (weight wt univ+1)) ω,
        ∃ cross : Stage α → ℝ,
          Nonempty (Board.Finish
            ⟨B,F,C,N,x,wt,w,b,ω,f,K,cross,hw,hfit,hp⟩ H))

theorem Handles.ready (h : Handles F C N k ω w f H K) :
    Defect.Ready (C.system F) (N+1) k root N ω w f (2*H) (K+1) := by
  intro α _ _ _ wt x b hw hfit
  rcases h α wt x b hw hfit with ht | ⟨hs,hb⟩
  · exact .inl ht
  refine .inr ⟨hs,?_⟩
  intro hp
  obtain ⟨_,⟨q⟩⟩ := hb hp
  exact q.done

variable [Fintype Ω] [Fintype Θ]
    {ν : Law Θ} {law : Θ → Law Ω} {cat : Θ → Catalogue β κ Ω ι}
    {price : Θ → β → ℝ} {quick : Θ → Address → Finset β}
    {localFee : Θ → Ω → ℕ → ℕ → ℝ}
    {word : Θ → Ω → ℕ → Bool}

theorem Catalogue.Backed.good (h : Catalogue.Backed F law cat price quick N k R)
    (hR : 0 ≤ R) (hH : 0 ≤ H) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hf : ∀ θ ω x n, 0 ≤ localFee θ ω x n)
    (hc : Defect.Budget ν law localFee N D)
    (hi : ∀ θ, 0 < ν.mass θ → ∀ ω, 0 < (law θ).mass ω →
      Handles F (cat θ) N k ω (word θ ω)
        (Defect.bill N (Catalogue.pay cat F N k localFee θ ω)) H K) :
    GoodWord N (2*H) (K+1) (2*(D+2*(R+1)+1)) :=
  h.select (word := word) hR (by positivity) (by linarith) hD hf hc
    (fun θ ht ω hw => (hi θ ht ω hw).ready)

open Asymptotics Filter

theorem theta_of_good (hH : 0 ≤ H) (hK : 0 ≤ K)
    (h : ∀ N ≥ N₀, GoodWord N H K D) :
    (fun n : ℕ => (Erdos1183.f n : ℝ)) =Θ[atTop] erdos_1183.parts.i.answer :=
  theta_of_words (linear_words hK hH h)

end Erdos1183.Tree

