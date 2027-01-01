import Erdos1183.CleanYCharge
import Erdos1183.CleanRemoteInvoice

/-!
A concrete record for a single first-conditioned Y slab. The
stratification by band and error counts can vary with the record.
Counts and overheads are measured in bits.
-/
namespace Erdos1183.Near.Remote
open Finset Law Growth Growth.Time
open scoped Classical
noncomputable section

variable {A J n i : ℕ} {b : ℝ}
    {K τ α : Type*} [DecidableEq K]

theorem Bill.fits (a : Bill A J n i b) {r : Restriction K}
    (hp : 0 < r.length) (hl : r.length ≤ 2^(i+10)) (hd : Double r.key)
    (hc : r.cap = quota b n) :
    r.Fit (remoteRate J) (charge A J) := by
  have hn : 0 ≤ r.cap := hc.symm ▸ quota_nn a.pos n
  have h₁ : (r.length:ℝ) ≤ Real.exp ((i:ℝ)+10) := by
    refine (show (r.length:ℝ) ≤ 2^(i+10) by exact_mod_cast hl).trans ?_
    simpa using Schedule.Levy.two (i+10)
  refine ⟨hp,?_,hd,(by linarith only [a.active.rate]),hn,?_⟩
  · refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-exponent A J)).le).trans ?_
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.mpr (show -exponent A J + ((i:ℝ)+10) ≤ -1
      by linarith only [a.pace,a.active.ample,a.active.rate])).trans ?_
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  exact h₁.trans ((Real.exp_le_exp.mpr (by linarith only [a.pace] :
    (i:ℝ)+10 ≤ remoteRate J)).trans
      (le_mul_of_one_le_right (Real.exp_pos _).le (le_add_of_nonneg_right hn)))

variable [Fintype τ]

structure Records (r : τ → Restriction K) (A J n : ℕ) (α : Type*) where
  active : Active A J n
  height : τ → ℕ
  amount : τ → ℝ
  floor : ∀ j, (budget (height j):ℝ) ≤ 1048576*height j*amount j
  lo : ∀ j, A ≤ height j
  hi : ∀ j, height j ≤ 2*A
  positive : ∀ j, 0 < (r j).length
  short : ∀ j, (r j).length ≤ 2^(height j+10)
  double : ∀ j, Double (r j).key
  cap : ∀ j, (r j).cap = quota (amount j) n
  classes : Finset α
  rows : α → Finset τ
  cost : α → ℕ
  tags : ℕ
  cover : ∀ j, ∃ a ∈ classes, j ∈ rows a
  headers : classes.card ≤ 2^tags
  through : ∀ a ∈ classes, ∀ k, (incident r (rows a) k).card ≤ 2^(cost a)
  price : ∀ a ∈ classes, ∀ j ∈ rows a,
    (cost a:ℝ) + tags ≤ allowance (height j) (amount j)

namespace Records
variable {r : τ → Restriction K} (v : Records r A J n α)

omit [Fintype τ] in
theorem bill (j : τ) : Bill A J n (v.height j) (v.amount j) :=
  ⟨v.active,v.lo _,v.hi _,v.floor _⟩

def invoice : Invoice r (remoteRate J) (exponent A J) α where
  classes := v.classes
  rows := v.rows
  cost x := v.cost x
  tags := v.tags
  cover := v.cover
  heads := (show (v.classes.card:ℝ) ≤ 2^v.tags by exact_mod_cast v.headers).trans
    (Schedule.Levy.two _)
  count a ha k :=
    (show ((incident r (v.rows a) k).card:ℝ) ≤ 2^v.cost a by exact_mod_cast v.through a ha k).trans
      (Schedule.Levy.two _)
  pay a ha j hj := by
    rw [v.cap]
    linarith only [v.price _ ha _ hj,(v.bill j).pay]

include v
theorem solve [DecidableEq τ] [Fintype K] :
    ∃ μ : Law (K → Bool), (∀ x, 0 < μ.mass x → ∀ j, (r j).keeps x) ∧
      Controls μ (rate_nn J) (charge A J) :=
  v.invoice.solve (rate_nn _) v.active.small fun j =>
    (v.bill j).fits (v.positive j) (v.short j) (v.double j) (v.cap j)

end Records
end
end Erdos1183.Near.Remote
