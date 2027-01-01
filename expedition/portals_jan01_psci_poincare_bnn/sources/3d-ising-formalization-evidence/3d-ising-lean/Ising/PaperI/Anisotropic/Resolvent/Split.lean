import Ising.Shared.Anisotropic.Domain.SlopeDefinitions

/-!
# The rank-one spectral projection of a perturbed rank-one projection: estimates

Combined manuscript, proof of Lemma `aniso:rationality`: "we may shrink the polydisc so that
`|a - 1| < 1/2`, while the second resolvent integral yields `‖T^N (I - Π)‖ ≤ C 4^{-N}`".

From the eigenvectors `v`, `u` of `combRZ_exists_eigen` the spectral projection is
`P = v wᵀ` with `w = u / (uᵀ v)`. This file contains the estimates on `P` and on the
complementary part `Q = T - λ P = T (1 - P)`:

* `combRZ_split_of_eigen`: `wᵀ v = 1`, `‖P - |e⟩⟨e|‖ ≤ 1/16` and `‖T - λ P‖ ≤ 1/8`;
* `combRZ_pow_mul_proj`, `combRZ_pow_mul_compl`: `T^N P = λ^N P` and
  `T^N (1 - P) = (T - λ P)^N (1 - P)` for any `P` with `P² = P`, `T P = P T = λ P`;
* `combRZ_pow_mul_compl_le`: `‖T^N (1 - P)‖ ≤ 2 · 8^{-N}` and
  `|(T^N (1 - P)) e e| ≤ (1/16) · 8^{-N}`.

Paper computation for `combRZ_split_of_eigen` (`η = 1/32`): `s = uᵀ v` has `|s - 1| ≤ η²`;
`v uᵀ - |e⟩⟨e|` has row sums at most `η` (row `e`) and `η (1 + η)` (other rows), so
`‖P - |e⟩⟨e|‖ ≤ (η (1 + η) + η²) / (1 - η²) = 34/1023 ≤ 1/16`; and
`‖T - λ P‖ ≤ ‖T - |e⟩⟨e|‖ + |1 - λ| + |λ| ‖|e⟩⟨e| - P‖ ≤ 1/64 + 1/32 + (33/32)(34/1023) < 1/8`.
-/

set_option autoImplicit false

open scoped Matrix.Norms.Operator

namespace Ising3D

/-- **The rank-one splitting.** Let `‖T - |e⟩⟨e|‖ ≤ 1/64`, `|λ - 1| ≤ 1/32`, and let `u` be a
left eigenvector of `T` for `λ` and `v` a vector with `v e = u e = 1`, `|v i| ≤ 1/32` for `i ≠ e`
and `Σ_{j ≠ e} |u j| ≤ 1/32`. Then `w = u / (uᵀ v)` is a left eigenvector with `wᵀ v = 1`, and
`P = v wᵀ` satisfies `‖P - |e⟩⟨e|‖ ≤ 1/16` and `‖T - λ P‖ ≤ 1/8`. -/
theorem combRZ_split_of_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (T : Matrix ι ι ℂ)
    (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) (lam : ℂ) (v u : ι → ℂ)
    (hlam : ‖lam - 1‖ ≤ 1 / 32) (hu : Matrix.vecMul u T = lam • u) (hve : v e = 1)
    (hue : u e = 1) (hvb : ∀ i, i ≠ e → ‖v i‖ ≤ 1 / 32)
    (hub : ∑ j ∈ Finset.univ.erase e, ‖u j‖ ≤ 1 / 32) :
    ∃ w : ι → ℂ, Matrix.vecMul w T = lam • w ∧ w ⬝ᵥ v = 1 ∧
      combRZ_opNorm (Matrix.vecMulVec v w - Matrix.single e e 1) ≤ 1 / 16 ∧
      combRZ_opNorm (T - lam • Matrix.vecMulVec v w) ≤ 1 / 8 := by
  set E : Matrix ι ι ℂ := Matrix.single e e 1 with hE_def
  set s : ℂ := u ⬝ᵥ v with hs_def
  have hs1 : ‖s - 1‖ ≤ 1 / 1024 := by
    have h : s - 1 = ∑ j ∈ Finset.univ.erase e, u j * v j := by
      rw [hs_def, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), hue, hve]
      ring
    rw [h]
    calc ‖∑ j ∈ Finset.univ.erase e, u j * v j‖
        ≤ ∑ j ∈ Finset.univ.erase e, ‖u j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase e, ‖u j‖ * (1 / 32) := Finset.sum_le_sum fun j hj ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hvb j (Finset.ne_of_mem_erase hj)) (norm_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase e, ‖u j‖) * (1 / 32) := by rw [Finset.sum_mul]
      _ ≤ 1 / 32 * (1 / 32) := mul_le_mul_of_nonneg_right hub (by norm_num)
      _ = 1 / 1024 := by norm_num
  have hsn : 1023 / 1024 ≤ ‖s‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (1 - s)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at h
    linarith
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, norm_zero] at hsn
    norm_num at hsn
  have hsinv : ‖s⁻¹‖ ≤ 1024 / 1023 := by
    rw [norm_inv]
    calc ‖s‖⁻¹ ≤ (1023 / 1024 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsn
      _ = 1024 / 1023 := by norm_num
  have hsinv1 : ‖s⁻¹ - 1‖ ≤ 1 / 1023 := by
    have h : s⁻¹ - 1 = (1 - s) * s⁻¹ := by field_simp
    rw [h, norm_mul, norm_sub_rev]
    calc ‖s - 1‖ * ‖s⁻¹‖ ≤ 1 / 1024 * (1024 / 1023) :=
          mul_le_mul hs1 hsinv (norm_nonneg _) (by norm_num)
      _ = 1 / 1023 := by norm_num
  have hE : combRZ_opNorm E ≤ 1 := by
    rw [combRZ_opNorm_le_iff _ zero_le_one]
    intro i
    rw [Finset.sum_eq_single e]
    · rw [hE_def, Matrix.single_apply]
      split_ifs <;> simp
    · intro j _ hj
      rw [hE_def, Matrix.single_apply_of_col_ne _ _ (Ne.symm hj), norm_zero]
    · intro h
      exact absurd (Finset.mem_univ e) h
  have hvu : combRZ_opNorm (Matrix.vecMulVec v u - E) ≤ 33 / 1024 := by
    rw [combRZ_opNorm_le_iff _ (by norm_num)]
    intro i
    by_cases hi : i = e
    · subst hi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h0 : ‖(Matrix.vecMulVec v u - E) i i‖ = 0 := by
        simp [hE_def, Matrix.vecMulVec_apply, hve, hue]
      have h1 : ∀ j ∈ Finset.univ.erase i, ‖(Matrix.vecMulVec v u - E) i j‖ = ‖u j‖ := by
        intro j hj
        rw [Matrix.sub_apply, Matrix.vecMulVec_apply, hE_def,
          Matrix.single_apply_of_col_ne _ _ (Ne.symm (Finset.ne_of_mem_erase hj)), sub_zero,
          hve, one_mul]
      rw [h0, Finset.sum_congr rfl h1, zero_add]
      linarith
    · have h1 : ∀ j, ‖(Matrix.vecMulVec v u - E) i j‖ = ‖v i‖ * ‖u j‖ := by
        intro j
        rw [Matrix.sub_apply, Matrix.vecMulVec_apply, hE_def,
          Matrix.single_apply_of_row_ne (Ne.symm hi), sub_zero, norm_mul]
      rw [Finset.sum_congr rfl fun j _ ↦ h1 j, ← Finset.mul_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ e), hue, norm_one]
      calc ‖v i‖ * (1 + ∑ j ∈ Finset.univ.erase e, ‖u j‖) ≤ 1 / 32 * (1 + 1 / 32) :=
            mul_le_mul (hvb i hi) (by linarith) (by positivity) (by norm_num)
        _ = 33 / 1024 := by norm_num
  have hP : Matrix.vecMulVec v (s⁻¹ • u) - E =
      s⁻¹ • (Matrix.vecMulVec v u - E) + (s⁻¹ - 1) • E := by
    rw [Matrix.vecMulVec_smul, smul_sub, sub_smul, one_smul]
    abel
  have hPE : combRZ_opNorm (Matrix.vecMulVec v (s⁻¹ • u) - E) ≤ 1 / 16 := by
    rw [combRZ_opNorm_eq_norm, hP]
    calc ‖s⁻¹ • (Matrix.vecMulVec v u - E) + (s⁻¹ - 1) • E‖
        ≤ ‖s⁻¹ • (Matrix.vecMulVec v u - E)‖ + ‖(s⁻¹ - 1) • E‖ := norm_add_le _ _
      _ ≤ ‖s⁻¹‖ * ‖Matrix.vecMulVec v u - E‖ + ‖s⁻¹ - 1‖ * ‖E‖ :=
          add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
      _ ≤ 1024 / 1023 * (33 / 1024) + 1 / 1023 * 1 :=
          add_le_add (mul_le_mul hsinv hvu (norm_nonneg _) (by norm_num))
            (mul_le_mul hsinv1 hE (norm_nonneg _) (by norm_num))
      _ ≤ 1 / 16 := by norm_num
  have hlamn : ‖lam‖ ≤ 33 / 32 := by
    have h := norm_add_le (lam - 1) 1
    rw [sub_add_cancel, norm_one] at h
    linarith
  refine ⟨s⁻¹ • u, ?_, ?_, hPE, ?_⟩
  · rw [Matrix.smul_vecMul, hu, smul_comm]
  · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hs0]
  · have h : T - lam • Matrix.vecMulVec v (s⁻¹ • u) =
        (T - E) + (1 - lam) • E - lam • (Matrix.vecMulVec v (s⁻¹ • u) - E) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [combRZ_opNorm_eq_norm, h]
    calc ‖(T - E) + (1 - lam) • E - lam • (Matrix.vecMulVec v (s⁻¹ • u) - E)‖
        ≤ ‖T - E‖ + ‖(1 - lam) • E‖ + ‖lam • (Matrix.vecMulVec v (s⁻¹ • u) - E)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖T - E‖ + ‖1 - lam‖ * ‖E‖ + ‖lam‖ * ‖Matrix.vecMulVec v (s⁻¹ • u) - E‖ :=
          add_le_add (add_le_add le_rfl (norm_smul_le _ _)) (norm_smul_le _ _)
      _ ≤ 1 / 64 + 1 / 32 * 1 + 33 / 32 * (1 / 16) := by
          refine add_le_add (add_le_add hT ?_) ?_
          · rw [norm_sub_rev]
            exact mul_le_mul hlam hE (norm_nonneg _) (by norm_num)
          · exact mul_le_mul hlamn hPE (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 8 := by norm_num

/-- If `T P = λ P` then `T^N P = λ^N P`. -/
theorem combRZ_pow_mul_proj {ι : Type*} [Fintype ι] [DecidableEq ι] (T P : Matrix ι ι ℂ)
    (lam : ℂ) (hTP : T * P = lam • P) (N : ℕ) : T ^ N * P = lam ^ N • P := by
  induction N with
  | zero => rw [pow_zero, pow_zero, one_mul, one_smul]
  | succ N ih =>
    rw [pow_succ, mul_assoc, hTP, Matrix.mul_smul, ih, smul_smul, pow_succ, mul_comm]

/-- If `P² = P` and `T P = P T = λ P`, then `T^N (1 - P) = (T - λ P)^N (1 - P)`. -/
theorem combRZ_pow_mul_compl {ι : Type*} [Fintype ι] [DecidableEq ι] (T P : Matrix ι ι ℂ)
    (lam : ℂ) (hPP : P * P = P) (hTP : T * P = lam • P) (hPT : P * T = lam • P) (N : ℕ) :
    T ^ N * (1 - P) = (T - lam • P) ^ N * (1 - P) := by
  have hQ : (T - lam • P) * (1 - P) = T - lam • P := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, Matrix.smul_mul, hPP, hTP]
    abel
  have hc : (1 - P) * T = T - lam • P := by
    rw [sub_mul, one_mul, hPT]
  induction N with
  | zero => rw [pow_zero, pow_zero]
  | succ N ih =>
    have h1 : T ^ (N + 1) * (1 - P) = T ^ N * (1 - P) * T := by
      rw [pow_succ, mul_assoc, mul_assoc, hc, mul_sub, mul_one, hTP]
    rw [h1, ih, mul_assoc, hc, pow_succ, mul_assoc, hQ]

/-- The complementary projection `1 - |e⟩⟨e|` has `ℓ∞` operator norm at most `1`. -/
theorem combRZ_opNorm_one_sub_single_le {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) :
    combRZ_opNorm ((1 : Matrix ι ι ℂ) - Matrix.single e e 1) ≤ 1 := by
  rw [combRZ_opNorm_le_iff _ zero_le_one]
  intro i
  rw [Finset.sum_eq_single i]
  · rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.single_apply]
    split_ifs <;> simp
  · intro j _ hji
    have hne : ¬(e = i ∧ e = j) := fun h ↦ hji (h.2.symm.trans h.1)
    rw [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hji), Matrix.single_apply]
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **Decay of the complementary part.** If `P² = P`, `T P = P T = λ P`,
`‖P - |e⟩⟨e|‖ ≤ 1/16` and `‖T - λ P‖ ≤ 1/8`, then `‖T^N (1 - P)‖ ≤ 2 · 8^{-N}` and
`|(T^N (1 - P)) e e| ≤ (1/16) · 8^{-N}` for every `N`. -/
theorem combRZ_pow_mul_compl_le {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (T P : Matrix ι ι ℂ) (lam : ℂ) (hPP : P * P = P) (hTP : T * P = lam • P)
    (hPT : P * T = lam • P) (hP : combRZ_opNorm (P - Matrix.single e e 1) ≤ 1 / 16)
    (hQ : combRZ_opNorm (T - lam • P) ≤ 1 / 8) (N : ℕ) :
    combRZ_opNorm (T ^ N * (1 - P)) ≤ 2 * (1 / 8) ^ N ∧
      ‖(T ^ N * (1 - P)) e e‖ ≤ 1 / 16 * (1 / 8) ^ N := by
  have hne : Nonempty ι := ⟨e⟩
  rw [combRZ_pow_mul_compl T P lam hPP hTP hPT N]
  have hQN : combRZ_opNorm ((T - lam • P) ^ N) ≤ (1 / 8) ^ N :=
    (norm_pow_le _ N).trans (pow_le_pow_left₀ (norm_nonneg _) hQ N)
  have h1P : combRZ_opNorm (1 - P) ≤ 2 := by
    have e1 : 1 - P = (1 - Matrix.single e e 1) - (P - Matrix.single e e 1) := by abel
    rw [e1]
    calc combRZ_opNorm ((1 - Matrix.single e e 1) - (P - Matrix.single e e 1))
        ≤ combRZ_opNorm ((1 : Matrix ι ι ℂ) - Matrix.single e e 1) +
          combRZ_opNorm (P - Matrix.single e e 1) := norm_sub_le _ _
      _ ≤ 1 + 1 / 16 := add_le_add (combRZ_opNorm_one_sub_single_le e) hP
      _ ≤ 2 := by norm_num
  constructor
  · calc combRZ_opNorm ((T - lam • P) ^ N * (1 - P))
        ≤ combRZ_opNorm ((T - lam • P) ^ N) * combRZ_opNorm (1 - P) := norm_mul_le _ _
      _ ≤ (1 / 8) ^ N * 2 := mul_le_mul hQN h1P (combRZ_opNorm_nonneg _) (by positivity)
      _ = 2 * (1 / 8) ^ N := mul_comm _ _
  · have hcol : ∀ k, ‖(1 - P) k e‖ ≤ 1 / 16 := by
      intro k
      have h := combRZ_norm_apply_le_opNorm (P - Matrix.single e e 1) k e
      have e1 : (1 - P) k e = -((P - Matrix.single e e 1 : Matrix ι ι ℂ) k e) := by
        rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.single_apply]
        by_cases hk : k = e
        · subst hk
          simp
        · simp [Matrix.one_apply_ne hk, Ne.symm hk]
      rw [e1, norm_neg]
      exact h.trans hP
    have hrow := (combRZ_opNorm_le_iff ((T - lam • P) ^ N) (combRZ_opNorm_nonneg _)).mp le_rfl e
    rw [Matrix.mul_apply]
    calc ‖∑ k, ((T - lam • P) ^ N) e k * (1 - P) k e‖
        ≤ ∑ k, ‖((T - lam • P) ^ N) e k * (1 - P) k e‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖((T - lam • P) ^ N) e k‖ * (1 / 16) := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hcol k) (norm_nonneg _)
      _ = (∑ k, ‖((T - lam • P) ^ N) e k‖) * (1 / 16) := by rw [Finset.sum_mul]
      _ ≤ (1 / 8) ^ N * (1 / 16) :=
          mul_le_mul_of_nonneg_right (hrow.trans hQN) (by norm_num)
      _ = 1 / 16 * (1 / 8) ^ N := mul_comm _ _

end Ising3D
