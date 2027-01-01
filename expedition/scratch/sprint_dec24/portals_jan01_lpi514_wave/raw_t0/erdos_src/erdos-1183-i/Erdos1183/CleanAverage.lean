import Erdos1183.CleanOldCost
import Erdos1183.CleanLiteral

/-!
Old-process averaging for a complete ordered list. Each fresh site
receives a different index. Repeated factors have an empty site set.
The mixed-hit input therefore charges only sites of the fresh terms.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {τ Ω α β : Type*} [DecidableEq α]
  {sites : List τ → τ → Finset α} {h : List τ} {base : List τ → τ → ℝ}

def Distinct (sites : List τ → τ → Finset α) : List τ → Prop
  | [] => True
  | j::h => Disjoint (priorScope sites h) (sites h j) ∧ Distinct sites h

def perSite (base : List τ → τ → ℝ) (sites : List τ → τ → Finset α)
    (charge : α → ℝ) (h : List τ) (j : τ) :=
  base h j * ∏ i ∈ sites h j, charge i

theorem ledger_sites (hdis : Distinct sites h) (base : List τ → τ → ℝ) (charge : α → ℝ) :
    ledger (perSite base sites charge) h =
      ledger base h * ∏ i ∈ priorScope sites h, charge i := by
  induction h with
  | nil => simp [ledger,priorScope]
  | cons j h ih =>
    rw [ledger,perSite,ledger,priorScope,prod_union hdis.1,ih hdis.2]
    ring

theorem ledger_mono {p q : List τ → τ → ℝ}
    (hn : ∀ h j, 0 ≤ p h j) (hle : ∀ h j, p h j ≤ q h j) (h : List τ) :
    ledger p h ≤ ledger q h := by
  induction h with
  | nil => exact le_rfl
  | cons j h ih =>
    exact mul_le_mul (hle h j) ih (ledger_nn hn h) ((hn h j).trans (hle h j))

variable [Fintype Ω] [Nonempty β] {μ : Law Ω}
  {ts : α → Finset β} {A : α → β → Set Ω} {z w : α → β → ℝ}

theorem Selected.ledger (hsel : Selected μ (priorScope sites h) ts A z)
    (hdis : Distinct sites h) (hb : ∀ l j, 0 ≤ base l j)
    (hw : ∀ i ∈ priorScope sites h, ∀ t ∈ ts i, 0 ≤ w i t)
    (hz : ∀ i ∈ priorScope sites h, ∀ t ∈ ts i, 0 ≤ z i t) :
    μ.E (fun y => ledger (perSite base sites
        (fun i => 1 + ∑ t ∈ ts i, w i t * ind (A i t) y)) h) ≤
      ledger (perSite base sites (fun i => Real.exp (∑ t ∈ ts i, w i t * z i t))) h := by
  simp only [ledger_sites hdis]
  rw [Law.E_mul,← Real.exp_sum]
  exact mul_le_mul_of_nonneg_left (hsel.average hw hz) (ledger_nn hb h)

end
end Erdos1183.Near
