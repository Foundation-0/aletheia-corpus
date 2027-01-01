import Erdos1183.CleanBudget
import Erdos1183.CleanAverage

/-!
A weighted full-list comparison. A deterministic multiplier at one
factor can replace a uniform current bound, or pay for changing to
the sparse occupied-part pattern before any history is exposed.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {τ Ω : Type*} [Fintype Ω] {μ : Law Ω} {h : List τ} {k : ℕ}
  {mark price : List τ → τ → ℝ} {A : List τ → τ → Set Ω}

theorem charged_le (hn : ∀ l j, 0 ≤ price l j) (hm : ∀ l j, 0 ≤ mark l j)
    (hh : h.length ≤ k)
    (step : ∀ l : List τ, l.length < k → ∀ j,
      mark l j * μ.E (fun x => literal A l x * ind (A l j) x) ≤
      price l j * μ.E (literal A l)) :
    ledger mark h * μ.E (literal A h) ≤ ledger price h := by
  induction h with
  | nil => simp [literal,ledger]
  | cons j h ih =>
    rw [List.length_cons] at hh
    rw [ledger,ledger]
    calc
      _ = ledger mark h * (mark h j * μ.E (literal A (j::h))) := by ring
      _ ≤ ledger mark h * (price h j * μ.E (literal A h)) :=
        mul_le_mul_of_nonneg_left (step h hh j) (ledger_nn hm h)
      _ = price h j * (ledger mark h * μ.E (literal A h)) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih (by omega)) (hn h j)

variable [Fintype τ] {Ξ Y ι : Type*} [Fintype Ξ] [Fintype Y] [Fintype ι]
    [DecidableEq ι] {X : τ → Ω → ℝ} {c b t u : ℝ}

theorem charge_tail {B : Set Ω} (ht : 0 < t)
    (ρ : Law Ξ) (ν : Ξ → Law Y) (p₀ : Ξ → Y → Bank ι)
    (event : Ξ → Y → List τ → τ → Set (ι → Bool))
    (bill : Ξ → Y → List τ → τ → ℝ)
    (hx : ∀ j x, 0 ≤ X j x) (bad : ∀ x ∈ B, t ≤ ∑ j, X j x)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hcap : c * (b/t)^k ≤ u)
    (hn : ∀ l j, 0 ≤ price l j) (hm : ∀ l j, 0 ≤ mark l j)
    (hs : ∀ l : List τ, l.length < k → ∑ j, price l j ≤ b)
    (compare : ∀ l : List τ, l.length = k →
      μ.E (fun x => (l.map (fun j => X j x)).prod) ≤
      c * ρ.E (fun ξ => (ν ξ).E (fun y => ledger mark l *
        (p₀ ξ y).law.E (literal (event ξ y) l))))
    (nn : ∀ ξ y l j, 0 ≤ bill ξ y l j)
    (step : ∀ ξ y, ∀ l : List τ, l.length < k → ∀ j,
      mark l j * (p₀ ξ y).law.E
        (fun x => literal (event ξ y) l x * ind (event ξ y l j) x) ≤
        bill ξ y l j * (p₀ ξ y).law.E (literal (event ξ y) l))
    (average : ∀ ξ, ∀ l : List τ, l.length = k →
      (ν ξ).E (fun y => ledger (bill ξ y) l) ≤ ledger price l) :
    μ.P B ≤ u := by
  refine le_trans (literal_tail ht hc hb hx bad hn hs ?_) hcap
  intro l hl
  refine (compare l hl).trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine le_trans ?_ (ρ.E_const (ledger price l)).le
  apply ρ.E_mono
  intro ξ
  refine le_trans ?_ (average ξ l hl)
  apply (ν ξ).E_mono
  exact fun y => charged_le (nn ξ y) hm hl.le (step ξ y)

end
end Erdos1183.Near
