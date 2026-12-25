import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite product Bernoulli measures

Elementary expectation, union bound and Bernstein estimates used for the random colour results.
-/

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of a configuration of independent bits of mean `p`. -/
def wt (p : ℝ) (ξ : ι → Bool) : ℝ := ∏ i, if ξ i then p else 1 - p

/-- Expectation over independent bits of mean `p`. -/
def Ex (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ := ∑ ξ, wt p ξ * f ξ

open Classical in
/-- Probability of an event over independent bits of mean `p`. -/
noncomputable def Pr (p : ℝ) (E : (ι → Bool) → Prop) : ℝ := Ex p fun ξ => if E ξ then 1 else 0

/-- The real value of a bit. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

lemma bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]

lemma bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

variable {p : ℝ}

lemma wt_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (ξ : ι → Bool) : 0 ≤ wt p ξ :=
  prod_nonneg fun i _ => by split <;> linarith

/-- Expectation of a product of functions of the individual bits. -/
lemma Ex_prod (p : ℝ) (f : ι → Bool → ℝ) :
    Ex p (fun ξ => ∏ i, f i (ξ i)) = ∏ i, (p * f i true + (1 - p) * f i false) := by
  have h := Fintype.prod_sum (fun i (b : Bool) => (if b then p else 1 - p) * f i b)
  simp only [Fintype.sum_bool] at h
  simp only [Bool.false_eq_true, ite_true, ite_false] at h
  unfold Ex wt
  rw [h]
  exact sum_congr rfl fun ξ _ => (prod_mul_distrib).symm

lemma Ex_const (p c : ℝ) : Ex p (fun _ : ι → Bool => c) = c := by
  have h := Ex_prod (ι := ι) p (fun _ _ => 1)
  simp only [prod_const_one, mul_one] at h
  have h1 : (p + (1 - p)) = 1 := by ring
  rw [h1, prod_const_one] at h
  unfold Ex at h ⊢
  simp only [mul_one] at h
  rw [← sum_mul, h, one_mul]

lemma Ex_add (p : ℝ) (f g : (ι → Bool) → ℝ) :
    Ex p (fun ξ => f ξ + g ξ) = Ex p f + Ex p g := by
  unfold Ex
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma Ex_sub (p : ℝ) (f g : (ι → Bool) → ℝ) :
    Ex p (fun ξ => f ξ - g ξ) = Ex p f - Ex p g := by
  unfold Ex
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma Ex_const_mul (p c : ℝ) (f : (ι → Bool) → ℝ) :
    Ex p (fun ξ => c * f ξ) = c * Ex p f := by
  unfold Ex
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma Ex_mul_const (p c : ℝ) (f : (ι → Bool) → ℝ) :
    Ex p (fun ξ => f ξ * c) = Ex p f * c := by
  unfold Ex
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma Ex_sum {κ : Type*} (p : ℝ) (s : Finset κ) (f : κ → (ι → Bool) → ℝ) :
    Ex p (fun ξ => ∑ k ∈ s, f k ξ) = ∑ k ∈ s, Ex p (f k) := by
  unfold Ex
  simp_rw [mul_sum]
  rw [sum_comm]

lemma Ex_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : (ι → Bool) → ℝ} (h : ∀ ξ, f ξ ≤ g ξ) :
    Ex p f ≤ Ex p g :=
  sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (h ξ) (wt_nonneg h0 h1 ξ)

lemma Ex_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : (ι → Bool) → ℝ} (h : ∀ ξ, 0 ≤ f ξ) :
    0 ≤ Ex p f :=
  sum_nonneg fun ξ _ => mul_nonneg (wt_nonneg h0 h1 ξ) (h ξ)

lemma abs_Ex_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    |Ex p f| ≤ Ex p (fun ξ => |f ξ|) := by
  unfold Ex
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun ξ _ => by rw [abs_mul, abs_of_nonneg (wt_nonneg h0 h1 ξ)]

/-- Jensen's inequality for powers. -/
lemma pow_Ex_le (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : (ι → Bool) → ℝ} (h : ∀ ξ, 0 ≤ f ξ) (k : ℕ) :
    (Ex p f) ^ k ≤ Ex p (fun ξ => f ξ ^ k) := by
  have hs : ∑ ξ : ι → Bool, wt p ξ = 1 := by
    simpa [Ex] using Ex_const (ι := ι) p 1
  have := (convexOn_pow k).map_sum_le (t := (univ : Finset (ι → Bool))) (w := wt p) (p := f)
    (fun ξ _ => wt_nonneg h0 h1 ξ) hs (fun ξ _ => h ξ)
  simpa [Ex, smul_eq_mul] using this

open Classical in
lemma Pr_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : (ι → Bool) → Prop) : 0 ≤ Pr p E :=
  Ex_nonneg h0 h1 fun ξ => by split <;> norm_num

open Classical in
lemma Pr_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {E F : (ι → Bool) → Prop} (h : ∀ ξ, E ξ → F ξ) :
    Pr p E ≤ Pr p F := by
  refine Ex_mono h0 h1 fun ξ => ?_
  by_cases he : E ξ
  · simp [he, h ξ he]
  · simp only [he, ite_false]; split <;> norm_num

open Classical in
lemma Pr_compl (p : ℝ) (E : (ι → Bool) → Prop) : Pr p E = 1 - Pr p (fun ξ => ¬ E ξ) := by
  have : Pr p E + Pr p (fun ξ => ¬ E ξ) = 1 := by
    unfold Pr
    rw [← Ex_add]
    refine Eq.trans ?_ (Ex_const (ι := ι) p 1)
    congr 1
    funext ξ
    by_cases h : E ξ <;> simp [h]
  linarith

open Classical in
/-- Union bound over a finite set of events. -/
lemma Pr_exists_le (h0 : 0 ≤ p) (h1 : p ≤ 1) {κ : Type*} (s : Finset κ)
    (E : κ → (ι → Bool) → Prop) : Pr p (fun ξ => ∃ k ∈ s, E k ξ) ≤ ∑ k ∈ s, Pr p (E k) := by
  unfold Pr
  rw [← Ex_sum]
  refine Ex_mono h0 h1 fun ξ => ?_
  split
  · rename_i h
    obtain ⟨k, hk, hE⟩ := h
    have h2 := single_le_sum (f := fun k => if E k ξ then (1:ℝ) else 0)
      (fun j _ => by split <;> norm_num) hk
    simpa [hE] using h2
  · exact sum_nonneg fun _ _ => by split <;> norm_num

open Classical in
lemma Pr_or_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (E F : (ι → Bool) → Prop) :
    Pr p (fun ξ => E ξ ∨ F ξ) ≤ Pr p E + Pr p F := by
  unfold Pr
  rw [← Ex_add]
  refine Ex_mono h0 h1 fun ξ => ?_
  by_cases hE : E ξ <;> by_cases hF : F ξ <;> simp [hE, hF]

/-- Exponential moment of a centred weighted sum of bits. -/
lemma Ex_exp_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (w : ι → ℝ) (s : ℝ) (h : ∀ i, |s * w i| ≤ 1) :
    Ex p (fun ξ => Real.exp (s * ∑ i, w i * (bit (ξ i) - p)))
      ≤ Real.exp (s ^ 2 * p * ∑ i, w i ^ 2) := by
  have e : (fun ξ : ι → Bool => Real.exp (s * ∑ i, w i * (bit (ξ i) - p)))
      = fun ξ => ∏ i, Real.exp (s * w i * (bit (ξ i) - p)) := by
    funext ξ
    rw [mul_sum, Real.exp_sum]
    exact prod_congr rfl fun i _ => by rw [mul_assoc]
  rw [e, Ex_prod p (fun i b => Real.exp (s * w i * (bit b - p))), mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · have := Real.exp_pos (s * w i * (bit true - p))
    have := Real.exp_pos (s * w i * (bit false - p))
    have : (0:ℝ) ≤ 1 - p := by linarith
    positivity
  · have key : ∀ x : ℝ, |x| ≤ 1 → Real.exp x ≤ 1 + x + x ^ 2 := by
      intro x hx
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
      linarith
    have hb : ∀ b : Bool, |bit b - p| ≤ 1 := by
      intro b; rw [abs_le]; have := bit_le_one b; have := bit_nonneg b
      constructor <;> linarith
    have hx : ∀ b : Bool, |s * w i * (bit b - p)| ≤ 1 := by
      intro b
      rw [abs_mul]
      exact (mul_le_mul (h i) (hb b) (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have k1 := key _ (hx true)
    have k2 := key _ (hx false)
    have hp1 : (0:ℝ) ≤ 1 - p := by linarith
    have step : p * Real.exp (s * w i * (bit true - p))
        + (1 - p) * Real.exp (s * w i * (bit false - p))
        ≤ 1 + (s * w i) ^ 2 * (p * (1 - p)) := by
      refine (add_le_add (mul_le_mul_of_nonneg_left k1 h0)
        (mul_le_mul_of_nonneg_left k2 hp1)).trans (le_of_eq ?_)
      simp only [bit, Bool.false_eq_true, ite_true, ite_false]
      ring
    refine step.trans ?_
    have hle : (s * w i) ^ 2 * (p * (1 - p)) ≤ s ^ 2 * p * w i ^ 2 := by
      have : p * (1 - p) ≤ p := by nlinarith [mul_nonneg h0 h0]
      refine (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans (le_of_eq (by ring))
    have := Real.add_one_le_exp (s ^ 2 * p * w i ^ 2)
    linarith

open Classical in
/-- Markov's inequality for the exponential. -/
lemma Pr_gt_le_exp (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : (ι → Bool) → ℝ) (a s : ℝ) (hs : 0 ≤ s) :
    Pr p (fun ξ => a < f ξ) ≤ Real.exp (-(s * a)) * Ex p (fun ξ => Real.exp (s * f ξ)) := by
  unfold Pr
  rw [← Ex_const_mul]
  refine Ex_mono h0 h1 fun ξ => ?_
  rw [← Real.exp_add]
  split
  · rename_i h
    apply Real.one_le_exp
    nlinarith [mul_le_mul_of_nonneg_left h.le hs]
  · exact (Real.exp_pos _).le

/-- Bernstein's inequality for weights in `[0, 2]`. -/
lemma Pr_bernstein (h0 : 0 ≤ p) (h1 : p ≤ 1) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw2 : ∀ i, w i ≤ 2) {τ t : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    Pr p (fun ξ => τ * p * (∑ i, w i) + 4 * t / τ < |∑ i, w i * (bit (ξ i) - p)|)
      ≤ 2 * Real.exp (-t) := by
  have one : ∀ σ : ℝ, |σ| = 1 →
      Pr p (fun ξ => τ * p * (∑ i, w i) + 4 * t / τ < σ * ∑ i, w i * (bit (ξ i) - p))
        ≤ Real.exp (-t) := by
    intro σ hσ
    refine (Pr_gt_le_exp h0 h1 _ _ (τ / 4) (by positivity)).trans ?_
    have e : (fun ξ : ι → Bool => Real.exp (τ / 4 * (σ * ∑ i, w i * (bit (ξ i) - p))))
        = fun ξ => Real.exp (τ / 4 * σ * ∑ i, w i * (bit (ξ i) - p)) := by
      funext ξ; rw [mul_assoc]
    rw [e]
    have hh : ∀ i, |τ / 4 * σ * w i| ≤ 1 := by
      intro i
      rw [abs_mul, abs_mul, hσ, abs_of_nonneg (by positivity : (0:ℝ) ≤ τ / 4),
        abs_of_nonneg (hw0 i), mul_one]
      nlinarith [hw2 i, hw0 i]
    refine (mul_le_mul_of_nonneg_left (Ex_exp_le h0 h1 w _ hh) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hsq : ∑ i, w i ^ 2 ≤ 2 * ∑ i, w i := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by nlinarith [hw2 i, hw0 i]
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    have hW : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw0 i
    have e1 : τ / 4 * (τ * p * (∑ i, w i) + 4 * t / τ)
        = τ ^ 2 * p * (∑ i, w i) / 4 + t := by field_simp
    have e2 : (τ / 4 * σ) ^ 2 * p * ∑ i, w i ^ 2 = τ ^ 2 * p * (∑ i, w i ^ 2) / 16 := by
      rw [mul_pow, hσ2]; ring
    rw [e1, e2]
    have : τ ^ 2 * p * (∑ i, w i ^ 2) ≤ τ ^ 2 * p * (2 * ∑ i, w i) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have : 0 ≤ τ ^ 2 * p * (∑ i, w i) := by positivity
    linarith
  refine (Pr_mono h0 h1 (F := fun ξ =>
    (τ * p * (∑ i, w i) + 4 * t / τ < 1 * ∑ i, w i * (bit (ξ i) - p)) ∨
    (τ * p * (∑ i, w i) + 4 * t / τ < (-1) * ∑ i, w i * (bit (ξ i) - p))) ?_).trans ?_
  · intro ξ h
    rw [one_mul, neg_one_mul]
    exact lt_abs.1 h
  · refine (Pr_or_le h0 h1 _ _).trans ?_
    have a := one 1 abs_one
    have b := one (-1) (by simp)
    linarith

/-- Factorisation of expectations of functions of distinct bits. -/
lemma Ex_prod_injOn {κ : Type*} [DecidableEq κ] (p : ℝ) (s : Finset κ) (e : κ → ι)
    (he : Set.InjOn e s) (f : κ → Bool → ℝ) :
    Ex p (fun ξ => ∏ k ∈ s, f k (ξ (e k))) = ∏ k ∈ s, (p * f k true + (1 - p) * f k false) := by
  classical
  let g : ι → Bool → ℝ := fun i b => ∏ k ∈ s.filter (fun k => e k = i), f k b
  have h1 : ∀ ξ : ι → Bool, ∏ k ∈ s, f k (ξ (e k)) = ∏ i, g i (ξ i) := by
    intro ξ
    rw [← prod_fiberwise s e (fun k => f k (ξ (e k)))]
    exact prod_congr rfl fun i _ => prod_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
  have h2 : ∀ i, p * g i true + (1 - p) * g i false
      = ∏ k ∈ s.filter (fun k => e k = i), (p * f k true + (1 - p) * f k false) := by
    intro i
    by_cases h : (s.filter fun k => e k = i) = ∅
    · simp only [g, h, prod_empty]; ring
    · obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.2 h
      have hsing : (s.filter fun k => e k = i) = {k} := by
        refine eq_singleton_iff_unique_mem.2 ⟨hk, fun k' hk' => ?_⟩
        rw [mem_filter] at hk hk'
        exact he hk'.1 hk.1 (hk'.2.trans hk.2.symm)
      simp only [g, hsing, prod_singleton]
  simp_rw [h1]
  rw [Ex_prod p g]
  simp_rw [h2]
  exact prod_fiberwise s e (fun k => p * f k true + (1 - p) * f k false)

lemma Ex_bit (p : ℝ) (i : ι) : Ex p (fun ξ => bit (ξ i)) = p := by
  have := Ex_prod_injOn (ι := ι) (κ := Unit) p {()} (fun _ => i) (by simp [Set.InjOn])
    (fun _ b => bit b)
  simpa [bit] using this

end RandomCayleyIndependence
