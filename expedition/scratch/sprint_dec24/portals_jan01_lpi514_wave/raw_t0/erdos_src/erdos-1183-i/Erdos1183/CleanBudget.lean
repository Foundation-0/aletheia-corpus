import Erdos1183.CleanLiteral
import Erdos1183.CleanCopies
import Erdos1183.CleanBank

/-!
The interface between an upper-history comparison and the one-row
estimates. Each full list is treated with its own old process before
the union over the next row. The residual product law can vary with
the frozen exterior.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {τ Ω K : Type*} [Fintype τ] [Fintype Ω] [Fintype K] [DecidableEq K]
  {μ : Law Ω} {p t u : ℝ} {hp : p ∈ Set.Icc (0:ℝ) 1}
  {test : τ → Ω → Test K}

def replicas (hp : p ∈ Set.Icc (0:ℝ) 1) (test : τ → Ω → Test K)
    (h : List τ) (x : Ω) :=
  (many (toss K hp) h.length).P (simultaneous (fun j => (test j x).bad) h)

def Budget (μ : Law Ω) (hp : p ∈ Set.Icc (0:ℝ) 1) (test : τ → Ω → Test K)
    (t u : ℝ) : Prop :=
  ∃ (k : ℕ) (c b : ℝ) (price : List τ → τ → ℝ),
    0 ≤ c ∧ 0 ≤ b ∧ c * (b/t)^k ≤ u ∧
    (∀ h j, 0 ≤ price h j) ∧
    (∀ h : List τ, h.length < k → ∑ j, price h j ≤ b) ∧
    (∀ h : List τ, h.length = k → μ.E (replicas hp test h) ≤ c * ledger price h)

theorem Budget.tail (h : Budget μ hp test t u) (ht : 0 < t) :
    μ.P {x | t < ∑ j, (test j x).demand hp} ≤ u := by
  obtain ⟨k,c,b,price,hc,hb,hcap,hn,hs,hleaf⟩ := h
  refine le_trans (literal_tail (Y := fun j x => (test j x).demand hp) ht hc hb
    (fun _ _ => (toss K hp).P_nn _) (fun _ hx => le_of_lt hx) hn hs ?_) hcap
  intro l hl
  refine le_trans (le_of_eq (μ.E_congr ?_)) (hleaf l hl)
  intro x
  exact (independent_copies (toss K hp) (fun j => (test j x).bad) l).symm

variable {Ξ Y ι : Type*} [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]

theorem budget_of_comparison {k : ℕ} {c b : ℝ}
    {price : List τ → τ → ℝ}
    (ρ : Law Ξ) (ν : Ξ → Law Y) (p₀ : Ξ → Y → Bank ι)
    (A : Ξ → Y → List τ → τ → Set (ι → Bool))
    (bill : Ξ → Y → List τ → τ → ℝ)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hcap : c * (b/t)^k ≤ u)
    (hn : ∀ h j, 0 ≤ price h j)
    (hs : ∀ h : List τ, h.length < k → ∑ j, price h j ≤ b)
    (compare : ∀ h : List τ, h.length = k → μ.E (replicas hp test h) ≤
      c * ρ.E (fun ξ => (ν ξ).E (fun y => (p₀ ξ y).law.E (literal (A ξ y) h))))
    (nn : ∀ ξ y h j, 0 ≤ bill ξ y h j)
    (step : ∀ ξ y, ∀ h : List τ, h.length < k → ∀ j,
      (p₀ ξ y).law.E (fun x => literal (A ξ y) h x * ind (A ξ y h j) x) ≤
      bill ξ y h j * (p₀ ξ y).law.E (literal (A ξ y) h))
    (average : ∀ ξ, ∀ h : List τ, h.length = k →
      (ν ξ).E (fun y => ledger (bill ξ y) h) ≤ ledger price h) :
    Budget μ hp test t u := by
  refine ⟨k,c,b,price,hc,hb,hcap,hn,hs,?_⟩
  intro h hh
  refine (compare h hh).trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine le_trans ?_ (ρ.E_const (ledger price h)).le
  apply ρ.E_mono
  intro ξ
  refine le_trans ?_ (average ξ h hh)
  apply (ν ξ).E_mono
  exact fun y => literal_le (nn ξ y) hh.le (step ξ y)

end
end Erdos1183.Near
