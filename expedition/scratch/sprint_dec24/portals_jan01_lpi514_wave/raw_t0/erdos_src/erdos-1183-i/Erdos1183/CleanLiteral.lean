import Erdos1183.Greedy

/-!
A full literal moment without rejections. Each next row is priced
relative to the ordered earlier rows. The comparison with a prior
product is needed only for a complete list. Prices may have been
integrated over an old process after the list was fixed.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {τ Ω : Type*} {price : List τ → τ → ℝ} {h : List τ}
  {A : List τ → τ → Set Ω} {c b t : ℝ} {k : ℕ}

def ledger (price : List τ → τ → ℝ) : List τ → ℝ
  | [] => 1
  | j::h => price h j * ledger price h

def literal (A : List τ → τ → Set Ω) : List τ → Ω → ℝ
  | [], _ => 1
  | j::h, x => literal A h x * ind (A h j) x

theorem ledger_nn (hn : ∀ h j, 0 ≤ price h j) (h : List τ) : 0 ≤ ledger price h := by
  induction h with
  | nil => exact zero_le_one
  | cons j h ih => exact mul_nonneg (hn h j) ih

theorem literal_nn (A : List τ → τ → Set Ω) (h : List τ) (x : Ω) :
    0 ≤ literal A h x := by
  induction h with
  | nil => exact zero_le_one
  | cons j h ih => exact mul_nonneg ih (ind_nn _ _)

def priorScope {ι : Type*} [DecidableEq ι] (S : List τ → τ → Finset ι) : List τ → Finset ι
  | [] => ∅
  | j::h => priorScope S h ∪ S h j

theorem literal_reads {ι : Type*} {κ : ι → Type*} [DecidableEq ι]
    {S : List τ → τ → Finset ι} {B : List τ → τ → Set (∀ i, κ i)}
    (hr : ∀ h j, Reads (S h j) (ind (B h j))) (h : List τ) :
    Reads (priorScope S h) (literal B h) := by
  induction h with
  | nil => exact fun _ _ _ => rfl
  | cons j h ih => exact ih.mul (hr h j)

variable [Fintype Ω] {μ : Law Ω}

theorem literal_le (hn : ∀ h j, 0 ≤ price h j) (hh : h.length ≤ k)
    (step : ∀ l : List τ, l.length < k → ∀ j,
      μ.E (fun x => literal A l x * ind (A l j) x) ≤ price l j * μ.E (literal A l)) :
    μ.E (literal A h) ≤ ledger price h := by
  induction h with
  | nil => simp [literal,ledger]
  | cons j h ih =>
    rw [List.length_cons] at hh
    exact (step h hh j).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (hn h j))

variable [Fintype τ] {Y : τ → Ω → ℝ}

omit [Fintype Ω] in
theorem plain_prunes (Y : τ → Ω → ℝ) (k : ℕ) (hn : ∀ j x, 0 ≤ Y j x) :
    Prunes (fun _ => univ) (fun x => ∑ j, Y j x) 0
      (fun h x => (h.map (fun j => Y j x)).prod) k := by
  intro h _ x
  rw [sub_zero,max_eq_left (sum_nonneg (fun j _ => hn j x)),mul_comm,sum_mul]
  exact le_of_eq (sum_congr rfl fun _ _ => rfl)

theorem plain_prices (hc : 0 ≤ c) (hn : ∀ h j, 0 ≤ price h j)
    (hs : ∀ l : List τ, l.length < k → ∑ j, price l j ≤ b) :
    Prices (fun _ => univ) (fun l => c * ledger price l) b k := by
  apply Prices.scale _ hc
  intro h hh
  simp only [ledger,← sum_mul]
  rw [mul_comm (ledger price h)]
  exact mul_le_mul_of_nonneg_right (hs h hh) (ledger_nn hn h)

theorem literal_tail {B : Set Ω} (ht : 0 < t) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hy : ∀ j x, 0 ≤ Y j x)
    (bad : ∀ x ∈ B, t ≤ ∑ j, Y j x)
    (hn : ∀ h j, 0 ≤ price h j)
    (hs : ∀ l : List τ, l.length < k → ∑ j, price l j ≤ b)
    (leaf : ∀ h : List τ, h.length = k →
      μ.E (fun x => (h.map (fun j => Y j x)).prod) ≤ c * ledger price h) :
    μ.P B ≤ c * (b / t)^k := by
  have hbound := pruned_tail (μ := μ) (B := B) ht.le
    (fun x hx => by rw [zero_add]; exact bad x hx) (fun x => ind_le B x)
    (plain_prunes Y k hy) (plain_prices hc hn hs) hb leaf
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos ht k)]
  simpa [ledger] using hbound

end
end Erdos1183.Near
