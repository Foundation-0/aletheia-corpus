import PCurvature.Basic.Denominators.DividedDerivatives
import PCurvature.Basic.Denominators.IntegralityByValuations
import Mathlib.NumberTheory.Chebyshev

noncomputable section
namespace PCurvatureTheory.Den
open PowerSeries Finset
variable {K : Type*} [Field K]

def Slow (D : ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ n, 0 < D n ∧ D n ≤ C ^ n

theorem slow_pow {M : ℕ} (h : 0 < M) : Slow (M ^ ·) := ⟨M, fun n => ⟨pow_pos h n, le_rfl⟩⟩

theorem Slow.mul {D E : ℕ → ℕ} : Slow D → Slow E → Slow fun n => D n * E n
  | ⟨B, h⟩, ⟨C, k⟩ => ⟨B * C, fun n => ⟨mul_pos (h n).1 (k n).1, mul_pow B C n ▸ Nat.mul_le_mul (h n).2 (k n).2⟩⟩

theorem Slow.comp {D : ℕ → ℕ} (h : Slow D) (a : ℕ) : Slow fun n => D (a * n) :=
  let ⟨C, h⟩ := h; ⟨C ^ a, fun n => pow_mul C a n ▸ h (a * n)⟩

theorem slow_prod {μ : Type*} [Fintype μ] {D : μ → ℕ → ℕ} (h : ∀ i, Slow (D i)) : Slow fun n => ∏ i, D i n := by
  choose C h using h
  exact ⟨∏ i, C i, fun n => ⟨prod_pos fun i _ => (h i n).1, by rw [← Finset.prod_pow]; exact prod_le_prod fun i _ => (h i n).2⟩⟩

theorem slow_lcm : Slow Nat.lcmUpto := by
  obtain ⟨C, hC⟩ := exists_nat_ge (Real.exp (Real.log 4 + 4))
  refine ⟨C, fun n => ⟨n.lcmUpto_pos, ?_⟩⟩
  have := Chebyshev.psi_le_const_mul_self n.cast_nonneg
  rw [Chebyshev.psi_eq_log_lcmUpto, Real.log_le_iff_le_exp (Nat.cast_pos.2 n.lcmUpto_pos), mul_comm, Real.exp_nat_mul] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_nonneg _) hC n)

theorem exists_slow {P : ℕ → ℕ → Prop} : (∃ C : ℕ, ∀ n, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ n ∧ P n D) ↔ ∃ D, Slow D ∧ ∀ n, P n (D n) := by
  refine ⟨fun ⟨C, h⟩ => ?_, fun ⟨D, ⟨C, h⟩, k⟩ => ⟨C, fun n => ⟨D n, (h n).1, (h n).2, k n⟩⟩⟩
  choose D h0 h1 h using h
  exact ⟨D, ⟨C, fun n => ⟨h0 n, h1 n⟩⟩, h⟩

theorem small_iff {y : K⟦X⟧} : SmallDenominators y ↔ ∃ D, Slow D ∧ ∀ n, ∀ k < n, IsIntegral ℤ (D n * coeff k y) := exists_slow

variable (K) in
def fam : Subring (ℕ → K⟦X⟧) where
  carrier := {y | ∃ D, Slow D ∧ ∀ n, ∀ m < n, ∀ k < n, IsIntegral ℤ (D n * coeff k (y m))}
  zero_mem' := ⟨_, slow_pow one_pos, by simp [isIntegral_zero]⟩
  one_mem' := ⟨_, slow_pow one_pos, fun n m _ k _ => by by_cases h : k = 0 <;> simp [h, isIntegral_zero, isIntegral_one]⟩
  add_mem' := fun ⟨D, hD, h⟩ ⟨E, hE, g⟩ => ⟨_, hD.mul hE, fun n m hm k hk => by
    rw [Pi.add_apply, map_add, mul_add]
    exact (int_dvd (h n m hm k hk) (dvd_mul_right _ _)).add (int_dvd (g n m hm k hk) (dvd_mul_left _ _))⟩
  neg_mem' := fun ⟨D, hD, h⟩ => ⟨D, hD, fun n m hm k hk => by simpa using (h n m hm k hk).neg⟩
  mul_mem' := fun ⟨D, hD, h⟩ ⟨E, hE, g⟩ => ⟨_, hD.mul hE, fun n m hm k hk => by
    rw [Pi.mul_apply, coeff_mul]
    refine int_sum fun a ha => ?_
    rw [mem_antidiagonal] at ha
    exact int_mul (h n m hm _ (by omega)) (g n m hm _ (by omega)) dvd_rfl⟩

theorem const_mem {y : K⟦X⟧} : (fun _ => y) ∈ fam K ↔ SmallDenominators y := by
  rw [small_iff]
  exact ⟨fun ⟨D, hD, h⟩ => ⟨D, hD, fun n k hk => h n k hk k hk⟩, fun ⟨D, hD, h⟩ => ⟨D, hD, fun n _ _ => h n⟩⟩

theorem hasse_mem {y : K⟦X⟧} (h : SmallDenominators y) : (hasse · y) ∈ fam K := by
  obtain ⟨D, hD, h⟩ := small_iff.1 h
  refine ⟨_, hD.comp 2, fun n m hm k hk => ?_⟩
  simpa [hasse, mul_left_comm] using (int_nat ((k + m).choose m)).mul (h (2 * n) (k + m) (by omega))

def Eisenstein (y : K⟦X⟧) : Prop := ∃ M : ℕ, 0 < M ∧ ∀ n, IsIntegral ℤ (((M ^ (n + 1) : ℕ) : K) * coeff n y)

theorem eisenstein {f : Polynomial K} (h : f ∈ alg K) : Eisenstein (f : K⟦X⟧) := by
  obtain ⟨M, hM, h⟩ := exists_int_poly h
  exact ⟨M, hM, fun n => by rw [Polynomial.coeff_coe]; exact int_dvd (h n) ⟨M ^ n, by ring⟩⟩

theorem Eisenstein.inv [CharZero K] {y : K⟦X⟧} (h : Eisenstein y) : Eisenstein y⁻¹ := by
  have := int_inv (t := fun _ => 1) (y := y) one_ne_zero (by simp)
  simp only [mul_one] at this
  exact this h

theorem Eisenstein.small {y : K⟦X⟧} : Eisenstein y → SmallDenominators y
  | ⟨_, hM, h⟩ => small_iff.2 ⟨_, slow_pow hM, fun _ k hk => int_dvd (h k) (pow_dvd_pow _ hk)⟩

theorem Eisenstein.pow_mem {y : K⟦X⟧} (h : Eisenstein y) : (y ^ ·) ∈ fam K := by
  obtain ⟨M, hM, h⟩ := h
  have (m k : ℕ) : IsIntegral ℤ (((M ^ (k + m) : ℕ) : K) * coeff k (y ^ m)) := by
    induction m generalizing k with
    | zero => by_cases h : k = 0 <;> simp [h, isIntegral_zero, isIntegral_one]
    | succ m ih =>
      rw [pow_succ y, coeff_mul]
      exact int_sum fun a ha => int_mul (ih _) (h _) (by rw [← mem_antidiagonal.1 ha]; exact dvd_of_eq (by ring))
  exact ⟨_, (slow_pow hM).comp 2, fun n m hm k hk => int_dvd (this m k) (pow_dvd_pow _ (by omega))⟩

theorem dominant {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {P w : K⟦X⟧} {N : ℕ} (hN : N ≠ 0) {ρ : Γ}
    (h0 : 0 < ρ) (h1 : ρ ≤ 1) (hP : ∀ k, N < k → coeff k P = 0) (w0 : constantCoeff w = 1)
    (hw : ∀ k ≤ 2 * N, ρ * v (coeff k w) ≤ 1) (h : ∀ k ≤ 2 * N, v (coeff k (P * w)) ≤ 1) (k : ℕ) : ρ * v (coeff k P) ≤ 1 := by
  have first (f : ℕ → Γ) (n : ℕ) : ∃ i ≤ n, (∀ k ≤ n, f k ≤ f i) ∧ ∀ k < i, f k < f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨i, hi, a, b⟩ := ih
      rcases le_or_gt (f (n + 1)) (f i) with h | h
      · exact ⟨i, by omega, fun k hk => (Nat.of_le_succ hk).elim (a k) (· ▸ h), b⟩
      · exact ⟨n + 1, le_rfl, fun k hk => (Nat.of_le_succ hk).elim (fun hk => (a k hk).trans h.le) (· ▸ le_rfl),
          fun k hk => (a k (by omega)).trans_lt h⟩
  let f (y : K⟦X⟧) (k : ℕ) := v (coeff k y) ^ N * ρ ^ k
  have e (a b : ℕ) : f P a * f w b = v (coeff a P * coeff b w) ^ N * ρ ^ (a + b) := by
    rw [map_mul, mul_pow, pow_add, mul_mul_mul_comm (_ ^ N) (_ ^ N)]
  obtain ⟨i, hi, iP, iP'⟩ := first (f P) N
  obtain ⟨j, hj, jw, jw'⟩ := first (f w) N
  by_cases! hk : N < k
  · simp [hP k hk]
  suffices f P i ≤ 1 by
    rw [← pow_le_one_iff_of_nonneg zero_le hN, mul_pow, mul_comm]
    exact (mul_le_mul' le_rfl (pow_le_pow_of_le_one h0.le h1 hk)).trans ((iP k hk).trans this)
  by_contra! big
  have one : 1 ≤ f w j := by simpa [f, w0] using jw 0 N.zero_le
  have iP (a : ℕ) : f P a ≤ f P i := (le_or_gt a N).elim (iP a) fun h => by simp [f, hP a h, hN]
  have jw (b : ℕ) (hb : b ≤ 2 * N) : f w b ≤ f w j := (le_or_gt b N).elim (jw b) fun h => by
    refine (mul_le_mul' le_rfl (pow_le_pow_of_le_one h0.le h1 h.le)).trans (le_trans ?_ one)
    rw [← mul_pow, mul_comm]
    exact pow_le_one₀ zero_le (hw b hb)
  have := h (i + j) (by omega)
  rw [coeff_mul, v.map_sum_eq_of_lt (j := (i, j)) (by simp)] at this
  · refine big.not_ge ((le_mul_of_one_le_right' one).trans ?_)
    rw [e]
    exact mul_le_one' (pow_le_one₀ zero_le this) (pow_le_one₀ h0.le h1)
  rintro ⟨a, b⟩ hab
  simp only [mem_sdiff, mem_antidiagonal, mem_singleton, Prod.mk.injEq] at hab
  have : f P a * f w b < f P i * f w j := by
    by_cases ha : a < i
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (iP' a ha) (jw b (by omega)) zero_le (zero_lt_one.trans_le one)
    · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (iP a) (jw' b (by omega)) zero_le (zero_lt_one.trans big)
  rw [e, e, hab.1] at this
  exact lt_of_pow_lt_pow_left₀ N zero_le (lt_of_mul_lt_mul_right' this)

theorem of_mul_mem [CharZero K] {P : ℕ → K⟦X⟧} {w : K⟦X⟧} {d : ℕ} (hP : ∀ m k, m * d < k → coeff k (P m) = 0)
    (w0 : constantCoeff w = 1) (hw : SmallDenominators w) (h : (P · * w) ∈ fam K) :
    ∃ D, Slow D ∧ ∀ n, ∀ m < n, ∀ k, IsIntegral ℤ (D n * coeff k (P m)) := by
  obtain ⟨D, hD, hw⟩ := small_iff.1 hw
  obtain ⟨E, hE, h⟩ := h
  refine ⟨_, (hD.mul hE).comp (2 * d + 3), fun n m hm k => int_iff.2 fun V => ?_⟩
  have le {x : K} (h : IsIntegral ℤ x) : V.valuation x ≤ 1 := (V.valuation_le_one_iff x).2 (int_iff.1 h V)
  have lt (k : ℕ) (hk : k ≤ 2 * (m * d + 1)) : k < (2 * d + 3) * n := by nlinarith
  rw [← V.valuation_le_one_iff]
  simpa [mul_assoc] using dominant V.valuation (P := (E ((2 * d + 3) * n) : K) • P m) (m * d).succ_ne_zero
    (ρ := V.valuation (D ((2 * d + 3) * n))) (by simp [zero_lt_iff, (hD.choose_spec _).1.ne']) (le (int_nat _))
    (fun k hk => by simp [hP m k (by omega)]) w0 (fun k hk => by simpa using le (hw _ k (lt k hk)))
    (fun k hk => by simpa using le (h _ m (by nlinarith) k (lt k hk))) k

theorem taylor_back (y : K⟦X⟧) (n : ℕ) : X ^ n ∣ ∑ m ∈ range n, (-X) ^ m * hasse m y - C (constantCoeff y) := by
  refine X_pow_dvd_iff.2 fun k hk => ?_
  have (m : ℕ) : coeff k ((-X) ^ m * hasse m y) = (-1) ^ m * k.choose m * coeff k y := by
    rw [← neg_one_smul K X, smul_pow, smul_mul_assoc, coeff_smul, coeff_X_pow_mul']
    split_ifs with h
    · simp [hasse, Nat.sub_add_cancel h, mul_assoc]
    · simp [Nat.choose_eq_zero_of_lt (not_le.1 h)]
  have e : ∑ m ∈ range n, (-1 : K) ^ m * k.choose m = 0 ^ k := by
    rw [← sum_subset (range_subset_range.2 hk) fun m _ h => by simp [Nat.choose_eq_zero_of_lt (show k < m by simpa using h)]]
    simpa using (add_pow (-1 : K) 1 k).symm
  simp only [map_sub, map_sum, this, ← sum_mul, e]
  cases k <;> simp

end PCurvatureTheory.Den
