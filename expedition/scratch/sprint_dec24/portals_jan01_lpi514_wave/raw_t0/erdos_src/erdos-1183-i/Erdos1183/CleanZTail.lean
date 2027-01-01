import Erdos1183.CleanZPrior

/-!
Literal moments with projected prior comparisons give a complete
finite supermask pass. Inactive rows incur no previous observations.
-/
namespace Erdos1183.Near.Opening.Grid
open Finset Law Schedule Remote
open scoped Classical
noncomputable section

variable {Ω W M ι τ A β Ξ Y σ K : Type*} {κ : ι → Type*} {J n Q : ℕ}
  [∀ i, Fintype (κ i)] [DecidableEq M] [DecidableEq W]
  {v : Grid Ω τ W M ι κ J} {k : W}
  [Fintype Ω] [Fintype Ξ] [Fintype Y] [Fintype A] [DecidableEq A] [Fintype τ]
  {μ : Law Ω} {c t u fee : ℝ}

structure Check (v : Grid Ω τ W M ι κ J) (μ : Law Ω) (k : W)
    (Q : ℕ) (c t u fee : ℝ) (β Ξ Y A : Type*) [Fintype Ξ] [Fintype Y] [Fintype A]
    [DecidableEq A] : Prop where
  threshold : 0 < t
  funding : Funding Q u c t fee
  sum : ∀ l : List τ, l.length < Q → ∑ j, v.price k l j ≤ Real.exp (-u)
  report : ∀ h : List τ, h.length = Q → v.present k h → Nonempty (v.Report μ h c β Ξ Y A)

variable [Fintype ι] [DecidableEq ι]

theorem Check.tail (hm : v.marginals μ) (a : v.Check μ k Q c t u fee β Ξ Y A) :
    μ.P (Stage.overflow v.stage v.hits t k) ≤ fee := by
  exact (literal_tail (Y := Stage.anchored v.stage v.hits k) a.threshold
    (Real.exp_pos c).le (Real.exp_pos _).le (Stage.anchored_nn k)
    (fun _ hx => le_of_lt hx) (v.price_nn k) a.sum
    (fun h hh => leaf hm (a.report h hh))).trans a.funding.paid

variable [DecidableEq τ] [Fintype W] [Fintype σ] [DecidableEq σ] [DecidableEq K]
    {r : σ → Restriction K} {block : Ω → ι → Finset W}

theorem solve (hm : v.marginals μ) (a : ∀ k, v.Check μ k Q c t u fee β Ξ Y A)
    (q : ∀ x, Pins (v.stage x).law (witnessRate J) K)
    (w : Witnesses r J n) (hs : Levy.charge J ≤ 1/2)
    (size : ∀ x, 0 < μ.mass x → ∀ j, ((v.stage x).scope j).Nonempty ∧
      Levy.charge J*((v.stage x).scope j).card ≤ 1/2)
    (inc : ∀ x, 0 < μ.mass x → ∀ j, ∀ i ∈ (v.stage x).scope j,
      ∃ k ∈ v.hits x j, k ∈ block x i)
    (width : ∀ x, 0 < μ.mass x → ∀ i, t*(block x i).card ≤ Levy.charge J/8)
    (total : ∑ _ : W, fee < 1) :
    ∃ ρ, Stage.Result μ (fun x => (v.stage x).blend ((q x).stage r))
      (Stage.survived μ v.stage v.hits t) (Levy.charge J) (1-∑ _ : W, fee) ρ :=
  Stage.direct (S := v.stage) (hits := v.hits) (block := block)
    (fee := fun _ => fee) (t := t) (μ := μ) q w hs size inc width (fun k => (a k).tail hm) total

end
end Erdos1183.Near.Opening.Grid
