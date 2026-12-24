import Mathlib

namespace Transfer
open Finset

/-- Retain the comparison against the cap in the tilted minimization. -/
theorem retained {m M t b c : ℝ} (hb : 0 < b) (hm : 0 < m)
    (hmM : m ≤ M) (hhalf : M ≤ 2*m) (hc : 2*b ≤ c)
    (ht : t - c*m ≤ b*M - c*M) :
    t/(b*M) + M/m ≤ 2 := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have h : t ≤ b*M - 2*b*(M-m) := by
    nlinarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hmM)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hm.le,
    mul_nonneg hb.le (mul_nonneg (sub_nonneg.mpr hmM) (sub_nonneg.mpr hhalf))]

/-- A common choice of weights is necessary on the two sides. -/
theorem paired {ι : Type*} (s : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∀ i ∈ s, x i + y i ≤ 2)
    (hn : 0 ≤ ∑ i ∈ s, w i * y i) :
    (∑ i ∈ s, w i * x i) * (∑ i ∈ s, w i * y i) ≤ (∑ i ∈ s, w i)^2 := by
  have h : (∑ i ∈ s, w i * x i) + (∑ i ∈ s, w i * y i) ≤ 2 * ∑ i ∈ s, w i := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_add, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hs i hi) (hw i hi)
  nlinarith [mul_le_mul_of_nonneg_right h hn, sq_nonneg ((∑ i ∈ s, w i) - (∑ i ∈ s, w i * y i))]

/-- Scalar square completion, summed over orthogonal coordinates when needed. -/
theorem schur (z T : ℝ) {u h : ℝ} (hu : 0 < u) (_hh : 0 < h) :
    (z^2/u + h*(z+T)^2) * (1+h*u) = h*T^2 + ((1+h*u)*z+h*u*T)^2/u := by
  field_simp
  ring

/-- Trace-penalized missing-mode certificate. s indexes the retained coordinates,
    x is their deviation from c, l is the number missing. -/
theorem missing {ι : Type*} (s : Finset ι) (x : ι → ℝ) (l c : ℝ) :
    2*l*c^2*((s.card:ℝ)+l+2) ≤ ((s.card:ℝ)+2) *
      (((∑ i ∈ s, x i) - l*c)^2 + 2*((∑ i ∈ s, (x i)^2) + l*c^2)) := by
  have h : 0 ≤ ∑ i ∈ s, (2*x i + ((∑ j ∈ s, x j) - l*c))^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp only [add_sq, mul_pow, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul] at h
  have h' : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (x i - x j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul] at h'
  linarith only [h,h']

/-- A positive compression must dominate leakage on the very same probes. -/
theorem gap {a b p n d : ℝ} (h : b + d < a) (hp : a ≤ p) (hn : n ≤ b) :
    d < p - n := by linarith

end Transfer
#print axioms Transfer.retained
#print axioms Transfer.paired
#print axioms Transfer.schur
#print axioms Transfer.missing
#print axioms Transfer.gap

namespace Transfer

/-- The same nonzero observation cannot live in two disjoint packets. -/
theorem uniqueSupport {X W : Type*} [Zero W] (J : X → Set W)
    (sep : ∀ i j, i ≠ j → ∀ w ∈ J i, w ∈ J j → w = 0)
    {i j : X} {w : W} (hw : w ≠ 0) (hi : w ∈ J i) (hj : w ∈ J j) : i = j := by
  by_contra h
  exact hw (sep i j h w hi hj)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem complete (z t : H) {u h : ℝ} (hu : 0 < u) :
    (‖z‖^2/u + h*‖z+t‖^2)*(1+h*u) =
    h*‖t‖^2 + ‖(1+h*u) • z + (h*u) • t‖^2/u := by
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs]
  field_simp
  ring

/-- The witness can vary with ε. No fixed widths or uniform rates are needed. -/
theorem obstruction (t : H) (D : ℝ)
    (cost : ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (h u : ℝ) (z : H),
      0 < k ∧ 0 < h ∧ 0 < u ∧
      (‖z‖^2/u + h*‖z+(k:ℝ) • t‖^2)*(1+h*u) ≤ h*(k:ℝ)^2*(D+ε)) :
    ‖t‖^2 ≤ D := by
  by_contra! bad
  obtain ⟨k,h,u,z,hk,hh,hu,price⟩ := cost ((‖t‖^2-D)/2) (by linarith)
  rw [complete z _ hu, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at price
  have nonneg := div_nonneg (sq_nonneg ‖(1+h*u) • z + (h*u) • (k:ℝ) • t‖) hu.le
  have hmul : 0 < h*(k:ℝ)^2 := by positivity
  have strict := mul_lt_mul_of_pos_left
    (show D+(‖t‖^2-D)/2 < ‖t‖^2 by linarith) hmul
  linarith only [price, nonneg, strict]

/-- Strict separation rules out a nonzero vector mapping to torsion. -/
theorem noTorsionRelation {L A : Type*} [AddCommGroup L] [IsAddTorsionFree L]
    [AddCommGroup A] (P : L →+ A) (U : L →+ H) (D : L → ℝ)
    (gap : ∀ v, v ≠ 0 → D v < ‖U v‖^2)
    (cost : ∀ v, v ≠ 0 → P v = 0 → ∀ ε : ℝ, 0 < ε →
      ∃ (k : ℕ) (h u : ℝ) (z : H), 0 < k ∧ 0 < h ∧ 0 < u ∧
        (‖z‖^2/u + h*‖z+(k:ℝ) • U v‖^2)*(1+h*u) ≤ h*(k:ℝ)^2*(D v+ε))
    (v : L) (n : ℕ) (hn : 0 < n) (rel : n • P v = 0) : v = 0 := by
  have hv : n • v = 0 := by
    by_contra h
    exact (gap _ h).not_ge (obstruction _ _ (cost _ h (by rw [map_nsmul, rel])))
  exact IsAddTorsionFree.nsmul_right_injective hn.ne' (by simpa using hv : n • v = n • (0:L))

end Transfer
#print axioms Transfer.uniqueSupport
#print axioms Transfer.complete
#print axioms Transfer.obstruction
#print axioms Transfer.noTorsionRelation
