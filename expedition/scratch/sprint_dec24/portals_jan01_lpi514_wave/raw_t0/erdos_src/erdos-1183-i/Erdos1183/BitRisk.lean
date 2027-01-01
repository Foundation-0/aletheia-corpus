import Erdos1183.LocalLemma
import Erdos1183.Chernoff
import Erdos1183.CleanSurvive

/-! A local lemma in terms of incidence counts and integer sizes.
All events have the same upper bound for this application. -/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} [DecidableEq ν] {Ω : Type*} [Fintype Ω]


def Priced (μ π : Law (∀ i, κ i)) (δ : ℝ) : Prop :=
  ∀ (q : Finset ι) (f : (∀ i, κ i) → ℝ), Reads q f → (∀ x, 0 ≤ f x) →
    μ.E f ≤ Real.exp (δ*q.card) * π.E f

theorem priced_risk {μ : Law (∀ i, κ i)} {δ : ℝ} {B : Set (∀ i, κ i)}
    {q : Finset ι} (hr : Reads q (fun x => x ∈ B))
    (hu : μ.P B ≤ 1/8) (hd : δ*q.card ≤ 1/2) :
    Risk μ δ B (4*μ.P B) := by
  apply basicRisk (Near.readInd hr)
  have h : Real.exp (δ*q.card) ≤ 2 := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-(δ*q.card)))
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    linarith only [Real.add_one_le_exp (-(δ*q.card)),hd]
  have hx := μ.P_nn B
  have hq := exp_neg_quad (show 0 ≤ (4:ℝ)*μ.P B by positivity)
  nlinarith only [hq,mul_le_mul_of_nonneg_right h hx,mul_le_mul_of_nonneg_right hu hx]

theorem bits {p : ∀ i, Law (κ i)} {s : Finset ν}
    {B : ν → Set (∀ i, κ i)} {read : ν → Finset ι} {u l d : ℕ}
    (hr : ∀ a ∈ s, Reads (κ := κ) (read a) (fun x => x ∈ B a))
    (hp : ∀ a ∈ s, (product p).P (B a) * 2^d ≤ 1)
    (hc : ∀ i, (s.filter fun a => i ∈ read a).card ≤ u)
    (hd : ∀ a ∈ s, 2 * (read a).card ≤ 2^l)
    (hu : 4*u*2^l ≤ 2^d) (hn : 3 ≤ d) :
    ∃ μ : Law (∀ i, κ i),
      (∀ x, 0 < μ.mass x → x ∈ avoid B s) ∧ Priced μ (product p) (1/2^l) := by
  let π := product p
  let D := fun a => 4*π.P (B a)
  have hD : ∀ a ∈ s, 0 ≤ D a := fun a _ => mul_nonneg (by norm_num) (π.P_nn _)
  have hP (a : ν) (ha : a ∈ s) : π.P (B a) ≤ 1/2^d :=
    (le_div_iff₀ (by positivity)).mpr (hp a ha)
  have hl : Load s read D (1/2^l) := by
    intro i
    refine (sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left
      (hP a (mem_filter.mp ha).1) (by norm_num : (0:ℝ) ≤ 4))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc i)) (by positivity)).trans ?_
    have h : (4:ℝ)*u*2^l ≤ 2^d := by exact_mod_cast hu
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]
  refine localLemma hr hD hl ?_
  intro a ha
  apply priced_risk (hr a ha)
  · exact (hP a ha).trans (one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (Nat.pow_le_pow_right (n := 2) (by decide) hn)))
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast hd a ha

end
end Erdos1183.Law
