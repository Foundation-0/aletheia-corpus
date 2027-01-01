import Erdos1183.CleanJoint

/-!
A query inequality for selected old-Y hits pays an entire product of
fresh-site factors. The first-conditioning price is used once per
chosen site, independent of the number of summands left unchosen.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {Ω α β : Type*} [Fintype Ω] {μ : Law Ω}
  {I : Finset α} {ts : α → Finset β} {A : α → β → Set Ω}
  {z w : α → β → ℝ}

def Selected (μ : Law Ω) (I : Finset α) (ts : α → Finset β)
    (A : α → β → Set Ω) (z : α → β → ℝ) :=
  ∀ J ⊆ I, ∀ sel : α → β, (∀ i ∈ J, sel i ∈ ts i) →
    μ.P {x | ∀ i ∈ J, x ∈ A i (sel i)} ≤ ∏ i ∈ J, z i (sel i)

omit [Fintype Ω] in
theorem ind_all (J : Finset α) (B : α → Set Ω) (x : Ω) :
    (∏ i ∈ J, ind (B i) x) = ind {y | ∀ i ∈ J, y ∈ B i} x := by
  by_cases h : ∀ i ∈ J, x ∈ B i
  · have hh : x ∈ {y | ∀ i ∈ J, y ∈ B i} := h
    rw [ind_of_mem hh]
    exact prod_eq_one fun i hi => ind_of_mem (h i hi)
  · have hh : x ∉ {y | ∀ i ∈ J, y ∈ B i} := h
    rw [ind_of_notMem hh]
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    exact prod_eq_zero (f := fun j => ind (B j) x) hi (ind_of_notMem he)

theorem Selected.joint (h : Selected μ I ts A z)
    (hw : ∀ i ∈ I, ∀ t ∈ ts i, 0 ≤ w i t) :
    Joint μ (fun _ => 1) 1 I ts (fun i t x => w i t * ind (A i t) x)
      (fun i t => w i t * z i t) := by
  intro J hj sel hs
  simp only [one_mul,prod_mul_distrib]
  rw [Law.E_mul]
  have hn : 0 ≤ ∏ i ∈ J, w i (sel i) :=
    prod_nonneg fun i hi => hw i (hj hi) _ (hs i hi)
  apply mul_le_mul_of_nonneg_left _ hn
  rw [show (fun x => ∏ i ∈ J, ind (A i (sel i)) x) = _ from
      funext (ind_all J (fun i => A i (sel i)))]
  exact h J hj sel hs

def oldBill (I : Finset α) (ts : α → Finset β) (A : α → β → Set Ω)
    (w : α → β → ℝ) (x : Ω) :=
  ∏ i ∈ I, (1 + ∑ t ∈ ts i, w i t * ind (A i t) x)

theorem Selected.average [DecidableEq α] [Nonempty β] (h : Selected μ I ts A z)
    (hw : ∀ i ∈ I, ∀ t ∈ ts i, 0 ≤ w i t)
    (hz : ∀ i ∈ I, ∀ t ∈ ts i, 0 ≤ z i t) :
    μ.E (oldBill I ts A w) ≤ Real.exp (∑ i ∈ I, ∑ t ∈ ts i, w i t * z i t) := by
  have he := (h.joint hw).expand
  simp only [one_mul] at he
  refine he.trans ?_
  rw [Real.exp_sum]
  refine prod_le_prod₀ ?_ ?_
  · intro i hi
    exact add_nonneg zero_le_one (sum_nonneg fun t ht => mul_nonneg (hw _ hi _ ht)
      (hz _ hi _ ht))
  · intro i _
    rw [add_comm]
    exact Real.add_one_le_exp _

end
end Erdos1183.Near
