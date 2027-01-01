import Ising.Shared.Anisotropic.Domain.SlopeDefinitions

/-!
# The second resolvent integral

Combined manuscript, proof of Lemma `aniso:rationality`: "the second resolvent integral yields
`‖T^N (I - Π)‖ ≤ C 4^{-N}`", i.e. `T^N (1 - Π) = (2πi)⁻¹ ∮_{|ξ| = 1/4} ξ^N (ξ - T)⁻¹ dξ`.

Let `P` be an idempotent with `T P = P T = λ P`, and `Q = T - λ P`. For `ξ ≠ λ` with `|ξ| > ‖Q‖`
the resolvent splits as `(ξ - T)⁻¹ = (ξ - λ)⁻¹ P + (ξ - Q)⁻¹ (1 - P)`.

`combRZ_second_integral_of_split`: if `|λ| ≥ 1/2` and `‖Q‖ ≤ 1/8`, then on the circle
`|ξ| = 1/4` the first term times `ξ^N` is holomorphic inside the circle (integral `0`). The
proof never inverts `ξ - Q`: with `R = (ξ - T)⁻¹` and `X = R (1 - P)` one has
`ξ X = (1 - P) + T X`, `P X = 0`, hence `T^m X = Q^m X` and `‖X‖ ≤ 8 ‖1 - P‖` on the circle,
and the finite Laurent expansion
`ξ^N X = Σ_{k < m} ξ^{N-1-k} T^k (1 - P) + ξ^{N-m} T^m X` (truncated Neumann series). The
monomials integrate to `2πi T^N (1 - P)` (only `k = N` contributes), and the remainder is
`O(2^{-m})` uniformly on the circle; letting `m → ∞` gives the identity.

Helpers: `combRZ_sec_isUnit_det` (`ξ - T` is invertible on the circle),
`combRZ_sec_res_split`, `combRZ_sec_expand`, `combRZ_sec_integral_zpow_mul`,
`combRZ_sec_continuousAt_res`.

The bound `‖T^N (1 - Π)‖ ≤ 2 · 8^{-N}` itself is proved directly in `CombRZSplit`
(`combRZ_pow_mul_compl_le`) and does not depend on this file.
-/

set_option autoImplicit false

open scoped Matrix.Norms.Operator

namespace Ising3D

/-- Invertibility off the spectrum: if `P T = λ P`, `ξ ≠ λ` and `‖T - λ P‖ < |ξ|`, then `ξ - T`
is invertible (a kernel vector `v` has `P v = 0`, hence `ξ v = (T - λ P) v`, so `v = 0`). -/
theorem combRZ_sec_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι] (T P : Matrix ι ι ℂ)
    (lam ξ : ℂ) (hPT : P * T = lam • P) (hξ : ξ ≠ lam)
    (hQ : combRZ_opNorm (T - lam • P) < ‖ξ‖) :
    IsUnit (ξ • (1 : Matrix ι ι ℂ) - T).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hTv : T.mulVec v = ξ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have hPv : P.mulVec v = 0 := by
    have h1 : P.mulVec (T.mulVec v) = lam • (P.mulVec v) := by
      rw [Matrix.mulVec_mulVec, hPT, Matrix.smul_mulVec]
    rw [hTv, Matrix.mulVec_smul] at h1
    have h2 : (ξ - lam) • (P.mulVec v) = 0 := by rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hξ)
  have hQv : (T - lam • P).mulVec v = ξ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hPv, smul_zero, sub_zero, hTv]
  have hn := Matrix.linfty_opNorm_mulVec (T - lam • P) v
  rw [hQv, norm_smul] at hn
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h3 : ‖ξ‖ ≤ ‖T - lam • P‖ := le_of_mul_le_mul_right hn hvpos
  exact absurd hQ (not_lt.mpr h3)

/-- Splitting of the resolvent `R = (ξ - T)⁻¹` at a point `ξ ≠ λ` where `ξ - T` is invertible,
for an idempotent `P` with `T P = P T = λ P`: `R = (ξ - λ)⁻¹ P + R (1 - P)`,
`ξ R (1 - P) = (1 - P) + T R (1 - P)` and `P R (1 - P) = 0`. -/
theorem combRZ_sec_res_split {ι : Type*} [Fintype ι] [DecidableEq ι] (T P : Matrix ι ι ℂ)
    (lam ξ : ℂ) (hPP : P * P = P) (hTP : T * P = lam • P) (hPT : P * T = lam • P)
    (hξ : ξ ≠ lam) (hdet : IsUnit (ξ • (1 : Matrix ι ι ℂ) - T).det) :
    combRZ_res T ξ = (ξ - lam)⁻¹ • P + combRZ_res T ξ * (1 - P) ∧
      ξ • (combRZ_res T ξ * (1 - P)) = (1 - P) + T * (combRZ_res T ξ * (1 - P)) ∧
      P * (combRZ_res T ξ * (1 - P)) = 0 := by
  have hAR : (ξ • (1 : Matrix ι ι ℂ) - T) * combRZ_res T ξ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hRA : combRZ_res T ξ * (ξ • (1 : Matrix ι ι ℂ) - T) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hne : ξ - lam ≠ 0 := sub_ne_zero.mpr hξ
  have hAP : (ξ • (1 : Matrix ι ι ℂ) - T) * P = (ξ - lam) • P := by
    rw [sub_mul, Matrix.smul_mul, one_mul, hTP, sub_smul]
  have hPA : P * (ξ • (1 : Matrix ι ι ℂ) - T) = (ξ - lam) • P := by
    rw [mul_sub, Matrix.mul_smul, mul_one, hPT, sub_smul]
  have hRP : combRZ_res T ξ * P = (ξ - lam)⁻¹ • P := by
    calc combRZ_res T ξ * P = (ξ - lam)⁻¹ • ((ξ - lam) • (combRZ_res T ξ * P)) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (ξ - lam)⁻¹ • (combRZ_res T ξ * ((ξ • (1 : Matrix ι ι ℂ) - T) * P)) := by
          rw [hAP, Matrix.mul_smul]
      _ = (ξ - lam)⁻¹ • P := by rw [← mul_assoc, hRA, one_mul]
  have hPR : P * combRZ_res T ξ = (ξ - lam)⁻¹ • P := by
    calc P * combRZ_res T ξ = (ξ - lam)⁻¹ • ((ξ - lam) • (P * combRZ_res T ξ)) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (ξ - lam)⁻¹ • ((P * (ξ • (1 : Matrix ι ι ℂ) - T)) * combRZ_res T ξ) := by
          rw [hPA, Matrix.smul_mul]
      _ = (ξ - lam)⁻¹ • P := by rw [mul_assoc, hAR, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_sub, mul_one, hRP]
    abel
  · have hξR : ξ • combRZ_res T ξ = 1 + T * combRZ_res T ξ := by
      rw [sub_mul, Matrix.smul_mul, one_mul] at hAR
      rw [← hAR]
      abel
    rw [← Matrix.smul_mul, hξR, add_mul, one_mul, mul_assoc]
  · rw [← mul_assoc, hPR, Matrix.smul_mul, mul_sub, mul_one, hPP, sub_self, smul_zero]

/-- Finite Laurent expansion: if `ξ ≠ 0` and `ξ X = Y + T X`, then for every `m`,
`ξ^N X = Σ_{k < m} ξ^{N-1-k} T^k Y + ξ^{N-m} T^m X` (integer powers of `ξ`). -/
theorem combRZ_sec_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (T X Y : Matrix ι ι ℂ)
    (ξ : ℂ) (hξ : ξ ≠ 0) (h : ξ • X = Y + T * X) (N m : ℕ) :
    ξ ^ N • X = ∑ k ∈ Finset.range m, ξ ^ ((N : ℤ) - 1 - k) • (T ^ k * Y) +
      ξ ^ ((N : ℤ) - m) • (T ^ m * X) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have e1 : (N : ℤ) - m = ((N : ℤ) - ↑(m + 1)) + 1 := by push_cast; ring
    have e2 : (N : ℤ) - 1 - m = (N : ℤ) - ↑(m + 1) := by push_cast; ring
    rw [e1, e2, zpow_add_one₀ hξ, mul_smul, ← Matrix.mul_smul, h, mul_add, smul_add,
      ← mul_assoc, ← pow_succ]

/-- `∮_{|z| = 1/4} z^n a dz` is `2πi a` for `n = -1` and `0` for every other integer `n`. -/
theorem combRZ_sec_integral_zpow_mul (n : ℤ) (a : ℂ) :
    (∮ z in C((0 : ℂ), 1 / 4), z ^ n * a) =
      if n = -1 then 2 * (Real.pi : ℂ) * Complex.I * a else 0 := by
  have h : (∮ z in C((0 : ℂ), 1 / 4), z ^ n * a) = a * ∮ z in C((0 : ℂ), 1 / 4), z ^ n := by
    rw [← circleIntegral.integral_const_mul]
    simp_rw [mul_comm a]
  rw [h]
  split_ifs with hn
  · have h1 := circleIntegral.integral_sub_center_inv (0 : ℂ) (R := 1 / 4) (by norm_num)
    simp only [sub_zero] at h1
    rw [hn]
    simp_rw [zpow_neg_one]
    rw [h1]
    ring
  · have h1 := circleIntegral.integral_sub_zpow_of_ne hn (0 : ℂ) 0 (1 / 4)
    simp only [sub_zero] at h1
    rw [h1, mul_zero]

/-- The entries of the resolvent are continuous at every `ξ₀` where `ξ₀ - T` is invertible. -/
theorem combRZ_sec_continuousAt_res {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (ξ₀ : ℂ) (h : IsUnit (ξ₀ • (1 : Matrix ι ι ℂ) - T).det) (i j : ι) :
    ContinuousAt (fun ξ ↦ combRZ_res T ξ i j) ξ₀ := by
  have hinv : ContinuousAt Inv.inv (ξ₀ • (1 : Matrix ι ι ℂ) - T) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h.ne_zero
  have hA : Continuous fun ξ : ℂ ↦ ξ • (1 : Matrix ι ι ℂ) - T := by fun_prop
  exact (continuous_id.matrix_elem i j).continuousAt.comp
    (ContinuousAt.comp (f := fun ξ : ℂ ↦ ξ • (1 : Matrix ι ι ℂ) - T) (x := ξ₀) hinv
      hA.continuousAt)

/-- **The second resolvent integral.** Let `P² = P`, `T P = P T = λ P`, `|λ| ≥ 1/2` and
`‖T - λ P‖ ≤ 1/8`. Then `(2πi)⁻¹ ∮_{|ξ| = 1/4} ξ^N (ξ - T)⁻¹ dξ = T^N (1 - P)`, entry by
entry. -/
theorem combRZ_second_integral_of_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T P : Matrix ι ι ℂ) (lam : ℂ) (hlam : 1 / 2 ≤ ‖lam‖) (hPP : P * P = P)
    (hTP : T * P = lam • P) (hPT : P * T = lam • P)
    (hQ : combRZ_opNorm (T - lam • P) ≤ 1 / 8) (N : ℕ) (i j : ι) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ ξ in C((0 : ℂ), 1 / 4), ξ ^ N * combRZ_res T ξ i j =
      (T ^ N * (1 - P)) i j := by
  have : Nonempty ι := ⟨i⟩
  have hQn : ‖T - lam • P‖ ≤ 1 / 8 := hQ
  have hnorm : ∀ ξ ∈ Metric.sphere (0 : ℂ) (1 / 4), ‖ξ‖ = 1 / 4 := fun ξ hξ ↦
    mem_sphere_zero_iff_norm.mp hξ
  have hne0 : ∀ ξ ∈ Metric.sphere (0 : ℂ) (1 / 4), ξ ≠ 0 := by
    intro ξ hξ h0
    have h1 := hnorm ξ hξ
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hnel : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 / 4 → ξ ≠ lam := by
    intro ξ hξ h
    rw [h] at hξ
    linarith
  have hdet : ∀ ξ ∈ Metric.sphere (0 : ℂ) (1 / 4),
      IsUnit (ξ • (1 : Matrix ι ι ℂ) - T).det := by
    intro ξ hξ
    refine combRZ_sec_isUnit_det T P lam ξ hPT (hnel ξ (hnorm ξ hξ).le) ?_
    rw [hnorm ξ hξ]
    exact lt_of_le_of_lt hQ (by norm_num)
  set X : ℂ → Matrix ι ι ℂ := fun ξ ↦ combRZ_res T ξ * (1 - P)
  have hfac : ∀ ξ ∈ Metric.sphere (0 : ℂ) (1 / 4),
      combRZ_res T ξ = (ξ - lam)⁻¹ • P + X ξ ∧ ξ • X ξ = (1 - P) + T * X ξ ∧
        P * X ξ = 0 :=
    fun ξ hξ ↦ combRZ_sec_res_split T P lam ξ hPP hTP hPT (hnel ξ (hnorm ξ hξ).le) (hdet ξ hξ)
  -- `T^m X = (T - λ P)^m X` and the bound `‖X‖ ≤ 8 ‖1 - P‖` on the circle
  have hPQ : P * (T - lam • P) = 0 := by
    rw [mul_sub, hPT, Matrix.mul_smul, hPP, sub_self]
  have hTX : ∀ ξ ∈ Metric.sphere (0 : ℂ) (1 / 4), ∀ m : ℕ,
      T ^ m * X ξ = (T - lam • P) ^ m * X ξ ∧ P * ((T - lam • P) ^ m * X ξ) = 0 := by
    intro ξ hξ m
    induction m with
    | zero => simpa using (hfac ξ hξ).2.2
    | succ m ih =>
      constructor
      · have e : T * ((T - lam • P) ^ m * X ξ) =
            (T - lam • P) * ((T - lam • P) ^ m * X ξ) := by
          rw [sub_mul T (lam • P), Matrix.smul_mul, ih.2, smul_zero, sub_zero]
        rw [pow_succ', mul_assoc, ih.1, e, ← mul_assoc, ← pow_succ']
      · rw [pow_succ', mul_assoc, ← mul_assoc P, hPQ, zero_mul]
  have hXn : ∀ ξ ∈ Metric.sphere (0 : ℂ) (1 / 4), ‖X ξ‖ ≤ 8 * ‖(1 : Matrix ι ι ℂ) - P‖ := by
    intro ξ hξ
    obtain ⟨-, h2, h3⟩ := hfac ξ hξ
    have e : T * X ξ = (T - lam • P) * X ξ := by
      rw [sub_mul, Matrix.smul_mul, h3, smul_zero, sub_zero]
    have h4 : ‖ξ • X ξ‖ ≤ ‖(1 : Matrix ι ι ℂ) - P‖ + 1 / 8 * ‖X ξ‖ := by
      rw [h2, e]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hQn (norm_nonneg _))
    rw [norm_smul, hnorm ξ hξ] at h4
    linarith
  -- the remainder of the Laurent expansion is `O(2^{-m})` on the circle
  have hr : ∀ m : ℕ, ∀ ξ ∈ Metric.sphere (0 : ℂ) (1 / 4),
      ‖ξ ^ ((N : ℤ) - m) * (T ^ m * X ξ) i j‖ ≤
        8 * ‖(1 : Matrix ι ι ℂ) - P‖ * (1 / 2) ^ m := by
    intro m ξ hξ
    have hz : ξ ^ ((N : ℤ) - m) = ξ ^ N / ξ ^ m := by
      rw [zpow_sub₀ (hne0 ξ hξ), zpow_natCast, zpow_natCast]
    have he : ‖(T ^ m * X ξ) i j‖ ≤ (1 / 8) ^ m * (8 * ‖(1 : Matrix ι ι ℂ) - P‖) := by
      rw [(hTX ξ hξ m).1]
      refine (Matrix.norm_apply_le_linfty_opNorm _ i j).trans ?_
      refine (norm_mul_le _ _).trans ?_
      exact mul_le_mul ((norm_pow_le _ m).trans (pow_le_pow_left₀ (norm_nonneg _) hQn m))
        (hXn ξ hξ) (norm_nonneg _) (by positivity)
    rw [norm_mul, hz, norm_div, norm_pow, norm_pow, hnorm ξ hξ]
    have h8 : (1 / 8 : ℝ) ^ m = (1 / 2) ^ m * (1 / 4) ^ m := by
      rw [← mul_pow]
      norm_num
    have h4 : (1 / 4 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : 0 ≤ 8 * ‖(1 : Matrix ι ι ℂ) - P‖ * (1 / 2) ^ m := by positivity
    calc (1 / 4 : ℝ) ^ N / (1 / 4) ^ m * ‖(T ^ m * X ξ) i j‖
        ≤ (1 / 4) ^ N / (1 / 4) ^ m * ((1 / 8) ^ m * (8 * ‖(1 : Matrix ι ι ℂ) - P‖)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = (1 / 4) ^ N * (8 * ‖(1 : Matrix ι ι ℂ) - P‖ * (1 / 2) ^ m) := by
          rw [h8]
          field_simp
      _ ≤ 8 * ‖(1 : Matrix ι ι ℂ) - P‖ * (1 / 2) ^ m := by nlinarith
  -- integrability and the integrals of the explicit parts
  have hg : CircleIntegrable (fun ξ : ℂ ↦ ξ ^ N * combRZ_res T ξ i j) 0 (1 / 4) := by
    refine ContinuousOn.circleIntegrable (by norm_num) ?_
    intro ξ hξ
    exact ((continuous_pow N).continuousAt.mul
      (combRZ_sec_continuousAt_res T ξ (hdet ξ hξ) i j)).continuousWithinAt
  have hadiff : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 / 4 →
      DifferentiableAt ℂ (fun ξ : ℂ ↦ ξ ^ N * (ξ - lam)⁻¹ * P i j) ξ := by
    intro ξ hξ
    have hne : ξ - lam ≠ 0 := sub_ne_zero.mpr (hnel ξ hξ)
    fun_prop (disch := exact hne)
  have ha0 : (∮ ξ in C((0 : ℂ), 1 / 4), ξ ^ N * (ξ - lam)⁻¹ * P i j) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (by norm_num)
      Set.countable_empty ?_ ?_
    · intro ξ hξ
      exact (hadiff ξ (mem_closedBall_zero_iff.mp hξ)).continuousAt.continuousWithinAt
    · intro ξ hξ
      exact hadiff ξ (mem_ball_zero_iff.mp hξ.1).le
  have ha : CircleIntegrable (fun ξ : ℂ ↦ ξ ^ N * (ξ - lam)⁻¹ * P i j) 0 (1 / 4) := by
    refine ContinuousOn.circleIntegrable (by norm_num) ?_
    intro ξ hξ
    exact (hadiff ξ (hnorm ξ hξ).le).continuousAt.continuousWithinAt
  have hsk : ∀ k : ℕ, CircleIntegrable
      (fun ξ : ℂ ↦ ξ ^ ((N : ℤ) - 1 - k) * (T ^ k * (1 - P)) i j) 0 (1 / 4) := by
    intro k
    refine ContinuousOn.circleIntegrable (by norm_num) ?_
    intro ξ hξ
    exact ((continuousAt_zpow₀ ξ _ (Or.inl (hne0 ξ hξ))).mul
      continuousAt_const).continuousWithinAt
  have hs : ∀ m : ℕ, CircleIntegrable (fun ξ : ℂ ↦
      ∑ k ∈ Finset.range m, ξ ^ ((N : ℤ) - 1 - k) * (T ^ k * (1 - P)) i j) 0 (1 / 4) :=
    fun m ↦ CircleIntegrable.fun_sum (Finset.range m) (fun k _ ↦ hsk k)
  have hsv : ∀ M : ℕ, (∮ ξ in C((0 : ℂ), 1 / 4),
      ∑ k ∈ Finset.range (M + N + 1), ξ ^ ((N : ℤ) - 1 - k) * (T ^ k * (1 - P)) i j) =
        2 * (Real.pi : ℂ) * Complex.I * (T ^ N * (1 - P)) i j := by
    intro M
    rw [circleIntegral.integral_fun_sum (fun k _ ↦ hsk k)]
    simp_rw [combRZ_sec_integral_zpow_mul]
    rw [Finset.sum_eq_single N]
    · have hN : (N : ℤ) - 1 - N = -1 := by ring
      simp [hN]
    · intro k _ hk
      have hk' : (N : ℤ) - 1 - k ≠ -1 := by omega
      simp [hk']
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  -- the difference with `2πi (T^N (1 - P)) i j` is `O(2^{-M})` for every `M`
  have hkey : ∀ M : ℕ, ‖(∮ ξ in C((0 : ℂ), 1 / 4), ξ ^ N * combRZ_res T ξ i j) -
      2 * (Real.pi : ℂ) * Complex.I * (T ^ N * (1 - P)) i j‖ ≤
        2 * Real.pi * (1 / 4) * (8 * ‖(1 : Matrix ι ι ℂ) - P‖ * (1 / 2) ^ M) := by
    intro M
    have hsplit : Set.EqOn
        (fun ξ : ℂ ↦ ξ ^ ((N : ℤ) - ↑(M + N + 1)) * (T ^ (M + N + 1) * X ξ) i j)
        (fun ξ ↦ ξ ^ N * combRZ_res T ξ i j - (ξ ^ N * (ξ - lam)⁻¹ * P i j +
          ∑ k ∈ Finset.range (M + N + 1), ξ ^ ((N : ℤ) - 1 - k) * (T ^ k * (1 - P)) i j))
        (Metric.sphere 0 (1 / 4)) := by
      intro ξ hξ
      obtain ⟨h1, h2, -⟩ := hfac ξ hξ
      have hexp := combRZ_sec_expand T (X ξ) (1 - P) ξ (hne0 ξ hξ) h2 N (M + N + 1)
      have e1 := congrFun (congrFun h1 i) j
      have e2 := congrFun (congrFun hexp i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at e1 e2
      simp only
      rw [e1, mul_add, e2]
      ring
    have hI : (∮ ξ in C((0 : ℂ), 1 / 4),
        ξ ^ ((N : ℤ) - ↑(M + N + 1)) * (T ^ (M + N + 1) * X ξ) i j) =
          (∮ ξ in C((0 : ℂ), 1 / 4), ξ ^ N * combRZ_res T ξ i j) -
            2 * (Real.pi : ℂ) * Complex.I * (T ^ N * (1 - P)) i j := by
      have has : CircleIntegrable (fun ξ : ℂ ↦ ξ ^ N * (ξ - lam)⁻¹ * P i j +
          ∑ k ∈ Finset.range (M + N + 1), ξ ^ ((N : ℤ) - 1 - k) * (T ^ k * (1 - P)) i j)
          0 (1 / 4) := ha.add (hs (M + N + 1))
      rw [circleIntegral.integral_congr (by norm_num) hsplit,
        circleIntegral.integral_sub hg has,
        circleIntegral.integral_add ha (hs (M + N + 1)), ha0, hsv M, zero_add]
    rw [← hI]
    refine (circleIntegral.norm_integral_le_of_norm_le_const (by norm_num)
      (hr (M + N + 1))).trans ?_
    have hp : (1 / 2 : ℝ) ^ (M + N + 1) ≤ (1 / 2) ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    gcongr
  have hlim : Filter.Tendsto (fun M : ℕ ↦
      2 * Real.pi * (1 / 4) * (8 * ‖(1 : Matrix ι ι ℂ) - P‖ * (1 / 2 : ℝ) ^ M))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) ^ M) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (h0.const_mul (8 * ‖(1 : Matrix ι ι ℂ) - P‖)).const_mul (2 * Real.pi * (1 / 4))
  have hval : (∮ ξ in C((0 : ℂ), 1 / 4), ξ ^ N * combRZ_res T ξ i j) =
      2 * (Real.pi : ℂ) * Complex.I * (T ^ N * (1 - P)) i j :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' hlim hkey))
  rw [hval, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

end Ising3D
