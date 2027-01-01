import Erdos1183.LocalLemma

/-! A moment bound for nonnegative sums on overlapping sets of variables.
The incidental overlap cost uses the sum of all bounds on a variable. -/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} [DecidableEq ν] {Ω : Type*} [Fintype Ω]

omit [Fintype ι] [∀ i, Fintype (κ i)] in
theorem Reads.mul {q r : Finset ι} {f g : (∀ i, κ i) → ℝ}
    (hf : Reads q f) (hg : Reads r g) : Reads (q ∪ r) (fun x => f x * g x) := by
  intro x y h
  dsimp only
  rw [hf.mono subset_union_left x y h,hg.mono subset_union_right x y h]

variable {p : ∀ i, Law (κ i)} {s : Finset ν} {read : ν → Finset ι}
    {Y : ν → (∀ i, κ i) → ℝ} {w : ν → ℝ} {q : Finset ι} {b : ℝ}
    {f : (∀ i, κ i) → ℝ}

theorem weighted_sum (p : ∀ i, Law (κ i))
    (hr : ∀ a ∈ s, Reads (read a) (Y a))
    (hy : ∀ a ∈ s, ∀ x, 0 ≤ Y a x ∧ Y a x ≤ w a)
    (hw : ∀ a ∈ s, 0 ≤ w a)
    (hl : Load s read w b) (hq : Reads q f) (hf : ∀ x, 0 ≤ f x) :
    ∑ a ∈ s, (product p).E (fun x => f x * Y a x) ≤
      (product p).E f * ((product p).E (fun x => ∑ a ∈ s, Y a x) + b * q.card) := by
  let μ := product p
  let T := s.filter fun a => Disjoint (read a) q
  have ht : T ⊆ s := filter_subset _ _
  rw [← sum_sdiff ht]
  calc
    _ ≤ (∑ a ∈ s \ T, μ.E f * w a) + (∑ a ∈ T, μ.E f * μ.E (Y a)) := by
      apply add_le_add
      · apply sum_le_sum
        intro a ha
        rw [mul_comm (μ.E f),← μ.E_mul]
        apply μ.E_mono
        intro x
        rw [mul_comm (f x)]
        exact mul_le_mul_of_nonneg_right (hy a (mem_sdiff.mp ha).1 x).2 (hf x)
      · apply le_of_eq
        exact sum_congr rfl fun a ha => factor p hq (hr a (ht ha)) (mem_filter.mp ha).2.symm
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum, ← mul_add, add_comm (∑ a ∈ s \ T, w a)]
      apply mul_le_mul_of_nonneg_left _ (μ.E_nn hf)
      refine add_le_add ?_ (hl.touch hw q)
      rw [μ.E_sum s Y]
      exact sum_le_sum_of_subset_of_nonneg ht (fun a ha _ => μ.E_nn (fun x => (hy a ha x).1))

omit [DecidableEq ν] in
theorem moment_expand (μ : Law Ω) (A : Set Ω) (r : Finset ν)
    (F : Ω → ℝ) (Z : ν → Ω → ℝ) (k : ℕ) :
    μ.E (cut A (fun x => F x * (∑ a ∈ r, Z a x)^(k+1))) =
      ∑ a ∈ r, μ.E (cut A (fun x => F x * Z a x * (∑ j ∈ r, Z j x)^k)) := by
  rw [← μ.E_sum r (fun a => cut A (fun x => F x * Z a x * (∑ j ∈ r, Z j x)^k))]
  apply μ.E_congr
  intro x
  by_cases h : x ∈ A
  · simp only [cut, h, ite_true, ← sum_mul, ← mul_sum, pow_succ']
    ring
  · simp [cut,h]

theorem sum_moment (p : ∀ i, Law (κ i))
    {m L : ℕ} {A : Set (∀ i, κ i)} {δ : ℝ}
    (hc : Controlled (product p) A δ) (hd : 0 ≤ δ) (hb : 0 ≤ b)
    (hr : ∀ a ∈ s, Reads (read a) (Y a))
    (hy : ∀ a ∈ s, ∀ x, 0 ≤ Y a x ∧ Y a x ≤ w a)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hl : Load s read w b)
    (hm : ∀ a ∈ s, (read a).card ≤ m) (k : ℕ)
    (hq : Reads q f) (hf : ∀ x, 0 ≤ f x) (hs : q.card + k*m ≤ L) :
    (product p).E (cut A (fun x => f x * (∑ a ∈ s, Y a x)^k)) ≤
      ((product p).P A * Real.exp (δ*L)) * (product p).E f *
      ((product p).E (fun x => ∑ a ∈ s, Y a x) + b*L)^k := by
  let μ := product p
  let B := μ.E (fun x => ∑ a ∈ s, Y a x) + b*L
  let C := μ.P A * Real.exp (δ*L)
  have bn : 0 ≤ B := add_nonneg (μ.E_nn (fun x => sum_nonneg
    (fun a ha => (hy a ha x).1))) (mul_nonneg hb (Nat.cast_nonneg _))
  have cn : 0 ≤ C := mul_nonneg (μ.P_nn _) (Real.exp_pos _).le
  induction k generalizing q f with
  | zero =>
    simp only [pow_zero,mul_one]
    simp only [zero_mul,add_zero] at hs
    exact (hc q f hq hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
         (Nat.cast_le.mpr hs) hd)) (μ.P_nn _)) (μ.E_nn hf))
  | succ k ih =>
    rw [moment_expand]
    rw [Nat.succ_mul] at hs
    calc
      _ ≤ ∑ a ∈ s, C * μ.E (fun x => f x * Y a x) * B^k := by
        apply sum_le_sum
        intro a ha
        refine ih (hq.mul (hr a ha)) (fun x => mul_nonneg (hf x) (hy a ha x).1) ?_
        have he := (card_union_le q (read a)).trans (Nat.add_le_add_left (hm a ha) _)
        omega
      _ = C * (∑ a ∈ s, μ.E (fun x => f x * Y a x)) * B^k := by rw [← sum_mul,← mul_sum]
      _ ≤ C * (μ.E f * B) * B^k := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg bn k)
        apply mul_le_mul_of_nonneg_left _ cn
        refine (weighted_sum p hr hy hw hl hq hf).trans ?_
        apply mul_le_mul_of_nonneg_left _ (μ.E_nn hf)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
           (Nat.cast_le.mpr (show q.card ≤ L by omega)) hb)
      _ = C * μ.E f * B^(k+1) := by rw [pow_succ']; ring


/-- A bad event implies a nonnegative sum is at least one. Its price
depends on its mean, total incidence and local scope, even if the event itself
looks at the entire table. -/
theorem momentRisk (p : ∀ i, Law (κ i))
    {m : ℕ} {B : Set (∀ i, κ i)} {δ d : ℝ}
    (hd : 0 ≤ δ) (hb : 0 ≤ b)
    (hr : ∀ a ∈ s, Reads (read a) (Y a))
    (hy : ∀ a ∈ s, ∀ x, 0 ≤ Y a x ∧ Y a x ≤ w a)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hl : Load s read w b)
    (hm : ∀ a ∈ s, (read a).card ≤ m) (k : ℕ)
    (bad : ∀ x ∈ B, 1 ≤ ∑ a ∈ s, Y a x)
    (hp : Real.exp (δ*(↑(k*m) : ℝ)) *
      ((product p).E (fun x => ∑ a ∈ s, Y a x) + b*(↑(k*m) : ℝ))^k ≤
      1 - Real.exp (-d)) : Risk (product p) δ B d := by
  intro A hA
  let μ := product p
  have h := sum_moment p (L := k*m) hA hd hb hr hy hw hl hm k
    (q := ∅) (f := fun _ => 1) (fun _ _ _ => rfl) (by simp) (by simp)
  simp only [one_mul,E_const,mul_one,mul_assoc] at h
  calc
    _ ≤ μ.E (cut A (fun x => (∑ a ∈ s, Y a x)^k)) := by
      apply μ.E_mono
      intro x
      by_cases ha : x ∈ A
      · by_cases hx : x ∈ B
        · simpa [ind,cut,ha,hx] using one_le_pow₀ (bad x hx) (n := k)
        · simp only [ind,cut,Set.mem_inter_iff,hx,and_false,ite_false,ha,ite_true]
          exact pow_nonneg (sum_nonneg fun a ha' => (hy a ha' x).1) _
      · simp [ind,cut,ha]
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left hp (μ.P_nn _))


end
end Erdos1183.Law
