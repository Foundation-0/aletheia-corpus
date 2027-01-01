import Erdos1183.Factors

/-! Lower tails allow bounded weights (in particular two copies per site).
No independence beyond disjoint support of different variables is used. -/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} [DecidableEq ν] {Ω : Type*} [Fintype Ω]


theorem exp_neg_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x^2 := by
  have h : Real.exp (-x) * (x+1) ≤ 1 := by
    convert mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le using 1
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  apply le_of_mul_le_mul_right _ (show 0 < x+1 by positivity)
  calc
    _ ≤ 1 := h
    _ ≤ 1 + x^3 := le_add_of_nonneg_right (pow_nonneg hx 3)
    _ = _ := by ring

theorem lower_mgf (μ : Law Ω) {f : Ω → ℝ} {M t : ℝ}
    (ht : 0 ≤ t) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) :
    μ.E (fun x => Real.exp (-t * f x)) ≤
      Real.exp ((-t + t^2 * M) * μ.E f) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [← μ.E_mul, ← μ.E_const 1, ← μ.E_add]
  apply μ.E_mono
  intro x
  have h := exp_neg_quad (mul_nonneg ht (hf x).1)
  rw [neg_mul]
  refine h.trans ?_
  have he := mul_le_mul_of_nonneg_left (hf x).2
    (mul_nonneg (sq_nonneg t) (hf x).1)
  linarith only [he]

variable {a : Type*} {s : Finset a} {q : a → Finset ι} {f : a → (∀ i, κ i) → ℝ}
    {B : Set (∀ i, κ i)}

theorem lower_tail (p : ∀ i, Law (κ i)) {M e m : ℝ}
    (hM : 0 < M) (he : 0 ≤ e) (he' : e ≤ 1)
    (hr : ∀ j ∈ s, Reads (q j) (f j)) (hd : Separate s q)
    (hf : ∀ j ∈ s, ∀ x, 0 ≤ f j x ∧ f j x ≤ M)
    (hm : m ≤ ∑ j ∈ s, (product p).E (f j))
    (bad : ∀ x ∈ B, ∑ j ∈ s, f j x ≤ (1-e)*m) :
    (product p).P B ≤ Real.exp (-(e^2)*m/(4*M)) := by
  let t := e/(2*M)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t * M ≤ 1 := by
    have h : t * M = e/2 := by unfold t; field_simp
    linarith only [h,he']
  have hs : -t + t^2 * M ≤ 0 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht' ht]
  refine (exp_tail p (slope := -t) (t := -t * ((1-e)*m))
    (u := fun j => (-t + t^2 * M) * (product p).E (f j))
    hr hd (fun x hx => mul_le_mul_of_nonpos_left (bad x hx) (neg_nonpos.mpr ht))
    (fun j hj => lower_mgf _ ht (hf j hj))).trans ?_
  rw [← mul_sum,Real.exp_le_exp]
  refine le_trans (sub_le_sub (mul_le_mul_of_nonpos_left hm hs) le_rfl) ?_
  · unfold t
    apply le_of_eq
    field_simp
    ring

end
end Erdos1183.Law
