import PCurvature.Units.WeightedDegree

namespace PCurvatureTheory.Diag.Micro
open MvPolynomial Matrix
open scoped PowerSeries
variable {K ι κ : Type*} [Field K] {w : ι → ℕ} {d d' c : ℤ} {f g : MvPolynomial ι K}

theorem low_le (h : Low w d f) (e : d ≤ d') : Low w d' f := fun m hm => (h m hm).trans e

theorem low_zero : Low w d (0 : MvPolynomial ι K) := by simp [Low]

theorem low_C (x : K) (h : 0 ≤ d) : Low w d (C x) := fun m hm => by
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hm)
  simpa using h

theorem low_X (i : ι) : Low w (2 * w i) (X i : MvPolynomial ι K) := by
  simp [Low, support_X, Finsupp.weight_single]

theorem low_add (hf : Low w d f) (hg : Low w d g) : Low w d (f + g) := fun m hm => by
  classical
  exact (Finset.mem_union.1 (support_add hm)).elim (hf m) (hg m)

theorem low_neg (hf : Low w d f) : Low w d (-f) := by rwa [Low, support_neg]

theorem low_smul (x : K) (hf : Low w d f) : Low w d (x • f) := fun m hm => hf m (support_smul hm)

theorem low_mul (hf : Low w d f) (hg : Low w d' g) (h : d + d' ≤ c) : Low w c (f * g) := fun m hm => by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul f g hm)
  have := hf a ha; have := hg b hb
  rw [map_add]; omega

theorem low_sum {s : Finset κ} {f : κ → MvPolynomial ι K} (h : ∀ i ∈ s, Low w d (f i)) : Low w d (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => low_add) low_zero h

theorem low_prod (s : Finset κ) {d : κ → ℤ} {f : κ → MvPolynomial ι K} (h : ∀ i, Low w (d i) (f i)) :
    Low w (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact low_C 1 le_rfl
  | cons i s _ ih => rw [Finset.sum_cons, Finset.prod_cons]; exact low_mul (h i) ih le_rfl

variable [Fintype κ] [DecidableEq κ]

theorem low_det {d : κ → ℤ} {M : Matrix κ κ (MvPolynomial ι K)} (h : ∀ a b, Low w (d a) (M a b)) : Low w (∑ a, d a) M.det := by
  rw [← det_transpose, det_apply]
  refine low_sum fun σ _ => ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  exact low_smul _ (low_prod _ fun a => h a _)

theorem fund_dual {R : Type*} [CommRing R] {A Y : Matrix κ κ R⟦X⟧} (h : IsFund A Y) : IsFund (-Aᵀ) Y⁻¹ᵀ := by
  have u : IsUnit Y.det := by simp [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, h.initial]
  have e : (Y⁻¹ * Y).map PowerSeries.derivative = Y⁻¹.map PowerSeries.derivative * Y + Y⁻¹ * Y.map PowerSeries.derivative := by
    ext1 a b; simp [mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]
  have z : (1 : Matrix κ κ R⟦X⟧).map PowerSeries.derivative = 0 := by
    ext1 a b; by_cases e : a = b <;> simp [e]
  rw [nonsing_inv_mul _ u, z, h.deriv, ← mul_assoc, ← add_mul, eq_comm, ((isUnit_iff_isUnit_det _).2 u).mul_left_eq_zero] at e
  refine ⟨by simp [transpose_map, eq_neg_of_add_eq_zero_left e], ?_⟩
  have := congrArg (·.map (PowerSeries.constantCoeff (R := R))) (nonsing_inv_mul _ u)
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at this
  simpa [h.initial, transpose_map] using this

theorem low_coeff [CharZero K] {A Y : Matrix κ κ (MvPolynomial ι K)⟦X⟧} (h : IsFund A Y) (δ : κ → ℤ)
    (hA : ∀ n x y, Low w (2 + δ x - δ y) (PowerSeries.coeff n (A x y))) (n : ℕ) (x y) :
    Low w (2 * n + δ x - δ y) (PowerSeries.coeff n (Y x y)) := by
  induction n using Nat.strong_induction_on generalizing x with | _ n ih
  obtain _ | n := n
  · have := congr($h.initial x y)
    rw [map_apply, one_apply] at this
    rw [PowerSeries.coeff_zero_eq_constantCoeff, this]
    split_ifs with e
    exacts [low_C 1 (by simp [e]), low_zero]
  · have e : ((n : K) + 1) • PowerSeries.coeff (n + 1) (Y x y) = PowerSeries.coeff n ((A * Y) x y) := by
      simp [← h.deriv, PowerSeries.coeff_derivative, smul_eq_C_mul, mul_comm]
    rw [(eq_inv_smul_iff₀ (Nat.cast_add_one_ne_zero n)).2 e]
    simp only [mul_apply, map_sum, PowerSeries.coeff_mul]
    refine low_smul _ (low_sum fun z _ => low_sum fun i hi => ?_)
    have := Finset.mem_antidiagonal.1 hi
    exact low_mul (hA _ _ _) (ih _ (by omega) _) (by omega)

theorem low_companion {k : ℕ} {H : Fin k → (MvPolynomial ι K)⟦X⟧} (hH : ∀ (b : Fin k) n, Low w (2 * b.1 + 2) (PowerSeries.coeff n (H b)))
    (n) (x y : Fin k) : Low w (2 + 2 * x.1 - 2 * y.1) (PowerSeries.coeff n (companion H x y)) := by
  rw [companion, of_apply]
  split_ifs
  · exact low_le (hH _ _) (by rw [Fin.val_rev]; omega)
  · rw [PowerSeries.coeff_one]; split_ifs; exacts [low_C 1 (by omega), low_zero]
  · rw [map_zero]; exact low_zero

end PCurvatureTheory.Diag.Micro
