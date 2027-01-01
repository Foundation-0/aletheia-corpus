import Erdos1183.CleanOldFees
import Erdos1183.CleanEventNow
import Erdos1183.CleanEventShort
import Erdos1183.CleanOriginal
import Erdos1183.CleanPromotion

/-!
Five concrete ways to pay the next literal event of a comparison
tuple. The old-hit ledger is nonempty only for actual fresh signs.
No probabilistic inequality on the bad event is a field of Evidence.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

inductive Price where
  | zero
  | now (R : ℝ) (i t : ℕ)
  | original (R : ℝ) (i : ℕ)
  | raised (R : ℝ) (i age : ℕ)
  | short (R : ℝ) (i s : ℕ)
  | fresh (R : ℝ) (s : ℕ)

def Price.base : Price → ℝ
  | .zero => 0
  | .now R i t => Real.exp (-presentLoss R i t)
  | .original R i => Real.exp (-coarseLoss R i)
  | .raised R i age => age * Real.exp (-extraLoss R i)
  | .short R i s => (1/2:ℝ)^s * Real.exp (-coarseLoss R i)
  | .fresh R s => Event.basePrice s R

def Price.upper (q : Price) :=
  match q with
  | .fresh R s => (1/2:ℝ)^s * Real.exp (R/128)
  | _ => q.base

theorem Price.base_nn (q : Price) : 0 ≤ q.base := by
  cases q <;> simp only [base,Event.basePrice] <;> positivity

theorem Price.upper_nn (q : Price) : 0 ≤ q.upper := by
  cases q <;> simp only [upper,base] <;> positivity

variable {ι α Y : Type*} [DecidableEq ι] [DecidableEq α]

inductive Evidence (κ : ℕ → ℕ → Type*) [∀ t h, Fintype (κ t h)]
    (p : Bank ι) (old : Finset ι) (b : Fees α Y) (y : Y) :
    Set (ι → Bool) → Price → Finset α → Prop
  | unused (q : Price) (h : q.base ≤ q.upper) : Evidence κ p old b y ∅ q ∅
  | now {s : ℕ} (r : Event s ι κ) (a : r.Copy p old) :
      Evidence κ p old b y r.bad (.now r.R r.i r.t) ∅
  | original {s : ℕ} (r : Event s ι κ) (a : r.Original p old) :
      Evidence κ p old b y r.bad (.original r.R r.i) ∅
  | raised {s : ℕ} (r : Event s ι κ) (a : r.Promotion p old) :
      Evidence κ p old b y r.bad (.raised r.R r.i r.age) ∅
  | short {s : ℕ} (r : Event s ι κ) (a : r.Short p old) :
      Evidence κ p old b y r.bad (.short r.R r.i s) ∅
  | fresh {s : ℕ} (r : Event s ι κ) (a : r.Actual p old)
      {S : Finset α} (h : a.Allocated b y S) :
      Evidence κ p old b y r.bad (.fresh r.R s) S

namespace Evidence
variable {κ : ℕ → ℕ → Type*} [∀ t h, Fintype (κ t h)]
  {p : Bank ι} {old : Finset ι} {b : Fees α Y} {y : Y}
  {B : Set (ι → Bool)} {q : Price} {S : Finset α}

theorem step [Fintype ι] (h : Evidence κ p old b y B q S)
    {f : (ι → Bool) → ℝ} (hf : Reads (κ := fun _ => Bool) old f) (hn : ∀ x, 0 ≤ f x) :
    p.law.E (fun x => f x * ind B x) ≤
      q.base * (∏ i ∈ S, b.actual y i) * p.law.E f := by
  cases h with
  | unused q _ =>
    have he := mul_nonneg q.base_nn (p.law.E_nn hn)
    simpa [ind,cut] using he
  | now r a => rw [prod_empty,mul_one]; exact a.price hf hn
  | original r a => rw [prod_empty,mul_one]; exact a.price hf hn
  | raised r a => rw [prod_empty,mul_one]; exact a.price hf hn
  | short r a => rw [prod_empty,mul_one]; exact a.price hf hn
  | fresh r a h =>
    exact (a.price hf hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.paid (Price.base_nn (.fresh r.R _))) (p.law.E_nn hn))

theorem bound (h : Evidence κ p old b y B q S) :
    q.base * (∏ i ∈ S, b.average i) ≤ q.upper := by
  cases h with
  | unused q he => rw [prod_empty,mul_one]; exact he
  | fresh r a h =>
    refine (mul_le_mul_of_nonneg_left h.small (Price.base_nn _)).trans_eq ?_
    rw [Price.base,Event.basePrice,mul_assoc,← Real.exp_add,Price.upper]
    congr 2
    ring
  | _ => rw [prod_empty,mul_one]; exact le_rfl

end Evidence
end
end Erdos1183.Near.Schedule
