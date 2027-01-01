import Erdos1183.Chernoff

/-! Finite Bernoulli trials and upper tails at arbitrary nonnegative slopes. -/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} [DecidableEq ν] {Ω : Type*} [Fintype Ω]


def coin (p : ℝ) (h : p ∈ Set.Icc (0:ℝ) 1) : Law Bool where
  mass b := if b then p else 1-p
  nonneg b := by cases b <;> simp [h.1,h.2]
  total := by rw [Fintype.sum_bool]; simp

theorem coin_E {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) (f : Bool → ℝ) :
    (coin p h).E f = p * f true + (1-p)*f false := by rw [E,Fintype.sum_bool]; rfl

@[simp] theorem coin_yes {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) :
    (coin p h).P {b | b = true} = p := by
  rw [P,coin_E]; simp [ind,cut]

@[simp] theorem coin_no {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) :
    (coin p h).P {b | b = false} = 1-p := by
  rw [P,coin_E]; simp [ind,cut]

theorem hit_mgf (μ : Law Ω) {f : Ω → ℝ} {M t : ℝ} {H : Set Ω}
    (ht : 0 ≤ t) (hf : ∀ x, f x ≤ M * ind H x) :
    μ.E (fun x => Real.exp (t * f x)) ≤ Real.exp (Real.exp (t*M) * μ.P H) := by
  apply le_trans _ (Real.add_one_le_exp _)
  rw [P,← μ.E_mul,← μ.E_const 1, ← μ.E_add]
  apply μ.E_mono
  intro x
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf x) ht)
  by_cases h : x ∈ H
  · rw [ind_of_mem h,mul_one] at he ⊢
    exact he.trans (le_add_of_nonneg_right zero_le_one)
  · rw [ind_of_notMem h,mul_zero,mul_zero,Real.exp_zero] at he
    simpa [ind_of_notMem h] using he

variable {a : Type*} {s : Finset a} {q : a → Finset ι} {f : a → (∀ i, κ i) → ℝ}
    {B : Set (∀ i, κ i)}

theorem weighted_upper_tail (p : ∀ i, Law (κ i)) {M t m u : ℝ}
    {H : a → Set (∀ i, κ i)}
    (ht : 0 ≤ t) (hr : ∀ j ∈ s, Reads (q j) (f j)) (hd : Separate s q)
    (hf : ∀ j ∈ s, ∀ x, f j x ≤ M * ind (H j) x)
    (hm : ∑ j ∈ s, (product p).P (H j) ≤ m)
    (bad : ∀ x ∈ B, u ≤ ∑ j ∈ s, f j x) :
    (product p).P B ≤ Real.exp (Real.exp (t*M)*m - t*u) := by
  refine (exp_tail p hr hd (fun x hx => mul_le_mul_of_nonneg_left (bad x hx) ht)
    (u := fun j => Real.exp (t*M) * (product p).P (H j))
    (fun j hj => hit_mgf _ ht (hf j hj))).trans ?_
  rw [← mul_sum,Real.exp_le_exp]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le) le_rfl

theorem upper_tail (p : ∀ i, Law (κ i)) {t m u : ℝ}
    (ht : 0 ≤ t) (hr : ∀ j ∈ s, Reads (q j) (f j)) (hd : Separate s q)
    (hf : ∀ j ∈ s, ∀ x, f j x = 0 ∨ f j x = 1)
    (hm : ∑ j ∈ s, (product p).E (f j) ≤ m)
    (bad : ∀ x ∈ B, u ≤ ∑ j ∈ s, f j x) :
    (product p).P B ≤ Real.exp (Real.exp t*m - t*u) := by
  let H := fun j => {x | f j x = 1}
  have he : ∀ j ∈ s, ind (H j) = f j := by
    intro j hj
    funext x
    rcases hf j hj x with h | h <;> simp [ind,H,cut,h]
  have hprob : ∑ j ∈ s, (product p).P (H j) ≤ m := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hm
    intro j hj
    rw [P,he j hj]
  simpa only [mul_one] using weighted_upper_tail p (M := 1) ht hr hd
    (fun j hj x => by rw [he j hj,one_mul]) hprob bad

end
end Erdos1183.Law
