import Erdos1183.CleanPattern

/-!
Pointwise consequences of first-conditioning query bounds. Only one
entry at a time is estimated inside a slab. The intersection across
independent groups is controlled by the sum of relative errors.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {Ω ι α : Type*} {κ : ι → Type*} {p e δ : ℝ}

theorem exp_small_linear (hd : 0 ≤ δ) (hu : δ ≤ 1/2) : Real.exp δ ≤ 1+2*δ := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-δ))
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have he := Real.add_one_le_exp (-δ)
  have hg := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+2*δ by positivity)
  nlinarith only [hg,mul_le_mul_of_nonneg_left hu hd]

def Relative [Fintype Ω] (μ : Law Ω) (A : Set Ω) (p e : ℝ) :=
  (1-e)*p ≤ μ.P A ∧ μ.P A ≤ (1+e)*p

theorem relative_query [Fintype Ω] {μ : Law Ω} {F : Ω → Bool}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ e)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hs : 2*δ ≤ e*p)
    (hy : μ.P {x | F x = true} ≤ Real.exp δ * p)
    (hn : μ.P {x | F x = false} ≤ Real.exp δ * (1-p)) :
    Relative μ {x | F x = true} p e := by
  have he₀ := exp_small_linear hd hu
  have hn₀ := (mul_le_mul_of_nonneg_left hp.2 he)
  constructor
  · have hm := mul_le_mul_of_nonneg_right he₀ (sub_nonneg.mpr hp.2)
    linarith only [hm,hn,hs,part_complement μ F,mul_nonneg hd hp.1]
  · refine hy.trans (mul_le_mul_of_nonneg_right ?_ hp.1)
    linarith only [he₀,hs,hn₀]

theorem relative_product {I : Finset α} {ε : α → ℝ}
    (he : ∀ i ∈ I, 0 ≤ ε i) (hs : ∑ i ∈ I, ε i ≤ 1/2) :
    1/2 ≤ (∏ i ∈ I, (1-ε i)) ∧ (∏ i ∈ I, (1+ε i)) ≤ 2 := by
  have hr : ∀ i ∈ I, ε i ≤ 1 := by
    intro i hi
    exact (single_le_sum he hi).trans (hs.trans (by norm_num))
  have hlow : 1 - ∑ i ∈ I, ε i ≤ ∏ i ∈ I, (1-ε i) := by
    clear hs
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      have hne : ∀ j ∈ I, 0 ≤ ε j := fun _ hj => he _ (mem_insert_of_mem hj)
      have hnr : ∀ j ∈ I, ε j ≤ 1 := fun _ hj => hr _ (mem_insert_of_mem hj)
      have hx := sub_nonneg.mpr (hr i (mem_insert_self ..))
      rw [sum_insert hi,prod_insert hi]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hne hnr) hx)
      linarith only [mul_nonneg (he i (mem_insert_self ..)) (sum_nonneg hne)]
  refine ⟨le_trans (by linarith only [hs]) hlow,?_⟩
  have h₀ : 0 ≤ ∑ i ∈ I, ε i := sum_nonneg he
  refine le_trans ?_ ((exp_small_linear h₀ hs).trans (by linarith only [hs]))
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun _ hi => add_nonneg zero_le_one (he _ hi)) ?_
  intro i _
  rw [add_comm]
  exact Real.add_one_le_exp _

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]

theorem marginal (μ : ∀ i, Law (κ i)) {I : Finset α} {A : α → Set (∀ i, κ i)}
    {q : α → Finset ι} {nom ε : α → ℝ}
    (hr : ∀ i ∈ I, Reads (q i) (fun x => x ∈ A i)) (hd : Separate I q)
    (hn : ∀ i ∈ I, 0 ≤ nom i) (hp : ∀ i ∈ I, Relative (product μ) (A i) (nom i) (ε i))
    (he : ∀ i ∈ I, 0 ≤ ε i) (hs : ∑ i ∈ I, ε i ≤ 1/2) :
    (∏ i ∈ I, nom i)/2 ≤ (product μ).P {x | ∀ i ∈ I, x ∈ A i} ∧
    (product μ).P {x | ∀ i ∈ I, x ∈ A i} ≤ 2 * ∏ i ∈ I, nom i := by
  have hmass : (product μ).P {x | ∀ i ∈ I, x ∈ A i} =
      ∏ i ∈ I, (product μ).P (A i) := by
    rw [P,← funext (ind_all I A)]
    exact factors μ (fun i hi => readInd (hr i hi)) hd
  rw [hmass]
  have hnn := prod_nonneg hn
  obtain ⟨hl,hu⟩ := relative_product he hs
  constructor
  · rw [div_eq_mul_one_div,mul_comm]
    refine (mul_le_mul_of_nonneg_right hl hnn).trans ?_
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ ?_ (fun i hi => (hp i hi).1)
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr ((single_le_sum he hi).trans
      (hs.trans (by norm_num)))) (hn i hi)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hnn)
    rw [← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => (product μ).P_nn _) (fun i hi => (hp i hi).2)

end
end Erdos1183.Near
