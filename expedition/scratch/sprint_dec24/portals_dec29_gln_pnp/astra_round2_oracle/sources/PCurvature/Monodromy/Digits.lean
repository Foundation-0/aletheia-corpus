import PCurvature.Monodromy.HullContainsProducts
import PCurvature.Basic.BaseChange
import PCurvature.Basic.GalochkinCondition

namespace PCurvatureTheory.Monodromy
open Hull Filter Real NumberField PowerSeries Finset
variable {F r : Type} [Field F] [NumberField F] [Fintype r] [DecidableEq r]

def Fits (M : ℕ) (C : ℝ) (W : ℕ) (A : ℝ) (y : F⟦X⟧) : Prop :=
  ∀ n < W, IsIntegral ℤ (M ^ n * coeff n y) ∧ house (M ^ n * coeff n y) ≤ A * C ^ n

theorem house_mul {x y : F} {a b : ℝ} (hx : house x ≤ a) (hy : house y ≤ b) : house (x * y) ≤ a * b :=
  (house_mul_le ..).trans (mul_le_mul hx hy (house_nonneg _) ((house_nonneg _).trans hx))

theorem house_nat (n : ℕ) : house (n : F) = n := by simpa using house_intCast (K := F) n

theorem exists_divide (S : Sys F r) : ∃ (M : ℕ) (C : ℝ), 0 < M ∧ M ≤ C ∧ ∀ W A y, 0 ≤ A → Fits M C W A (S.q * y : F⟦X⟧) → Fits M C W (C * A) ((M : F) • y) := by
  obtain ⟨M, pos, ht, hq⟩ : ∃ M : ℕ, 0 < M ∧ IsIntegral ℤ (M * (S.q.coeff 0)⁻¹) ∧ ∀ i, IsIntegral ℤ (M * (S.q.coeff 0)⁻¹ * S.q.coeff i) := by
    obtain ⟨M, pos, a, b⟩ := S.arithmetic.exists_denominator
    exact ⟨M * M, by positivity, by simpa [mul_assoc] using a.nsmul M, fun i => by convert a.mul (b i).1 using 1; push_cast; ring⟩
  set t := M * (S.q.coeff 0)⁻¹
  let p i := M ^ i * (t * S.q.coeff (i + 1))
  obtain ⟨h, hM, h₁, h₂⟩ := ((eventually_ge_atTop (M : ℝ)).and ((eventually_ge_atTop (house t)).and (eventually_ge_atTop (∑' i, house (p i))))).exists
  replace h₂ n : ∑ i ∈ range n, house (p i) ≤ h := le_trans (Summable.sum_le_tsum _ (fun _ _ => house_nonneg _)
    (summable_of_ne_finset_zero (s := range S.q.natDegree) fun i hi => by
      simp [p, house, Polynomial.coeff_eq_zero_of_natDegree_lt (show S.q.natDegree < i + 1 by simpa using hi)])) h₂
  have one : 1 ≤ 2 * h := by linarith [(Nat.one_le_cast (α := ℝ)).2 pos]
  refine ⟨M, 2 * h, pos, by linarith, fun W A y hA fit n => ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro hn
  replace ih i (hi : i ∈ range n) := ih (n - (i + 1)) (by simp at hi; omega) (by omega)
  have : M ^ n * coeff n ((M : F) • y) =
      t * (M ^ n * coeff n (S.q * y : F⟦X⟧)) - ∑ i ∈ range n, p i * (M ^ (n - (i + 1)) * coeff (n - (i + 1)) ((M : F) • y)) := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', eq_sub_iff_add_eq', mul_add, mul_add, mul_sum, mul_sum]
    refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (by have := S.unit.ne_zero; simp [t]; field_simp)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mem_range.1 hi)
    simp [p]; ring
  rw [this]
  refine ⟨(ht.mul (fit n hn).1).sub (.sum _ fun i hi => (((isIntegral_natCast M).pow i).mul (hq _)).mul (ih i hi).1), ?_⟩
  rw [house, map_sub]
  refine (norm_sub_le_of_le (r₂ := h * (A * (2 * h) ^ n)) (house_mul h₁ (fit n hn).2) ((house_sum_le_sum_house ..).trans ?_)).trans_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h₂ n) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i hi => house_mul le_rfl ((ih i hi).2.trans ?_)
  rw [mul_comm _ A, mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by simp at hi; omega)) hA

theorem exists_short {S : Sys F r} (hS : S.IsG) (ν : ℕ) : ∃ b ≥ (0 : ℝ), ∀ w N : ℕ, 1 ≤ w → ∀ y j a c,
    (S.q : F⟦X⟧) ^ (ν * N) * y = X ^ j * S.fund a c → Short (exp (b * w * N)) (cut (w * N) y) := by
  obtain ⟨M, C, pos, hM, divide⟩ := exists_divide S
  obtain ⟨C₁, den⟩ := SmallDenominators.exists_common fun a : r × r => hS.2 a.1 a.2
  choose C₂ one size using fun φ : F →+* ℂ => (S.map φ).exists_norm_fund_le
  obtain ⟨Z, h₀, h₁, h₂⟩ := ((eventually_ge_atTop C).and ((eventually_ge_atTop (C₁ : ℝ)).and (eventually_all.2 fun φ => eventually_ge_atTop (C₂ φ)))).exists
  have hC : 1 ≤ C := (Nat.one_le_cast.2 pos).trans hM
  have hZ := hC.trans h₀
  replace hM := hM.trans h₀
  refine ⟨(5 + ν) * Real.log Z, mul_nonneg (by positivity) (log_nonneg hZ), fun w N hw y j a c hy => ?_⟩
  have final : Z ^ (5 * (w * N) + ν * N) ≤ Real.exp ((5 + ν) * Real.log Z * w * N) := by
    refine (pow_le_pow_right₀ hZ (show _ ≤ (5 + ν) * w * N by nlinarith [Nat.zero_le (ν * N)])).trans_eq ?_
    rw [← rpow_natCast, rpow_def_of_pos (by positivity)]; push_cast; ring_nf
  generalize w * N = W, ν * N = k at *
  have power {x : ℝ} {n} (h : 0 ≤ x) (hx : x ≤ Z) (hn : n ≤ W) : x ^ n ≤ Z ^ W := (pow_le_pow_left₀ h hx n).trans (pow_le_pow_right₀ hZ hn)
  obtain ⟨D, hD, le, den⟩ := den W
  replace le : D ≤ Z ^ W := le_trans (mod_cast le) (pow_le_pow_left₀ (by positivity) h₁ W)
  have fit : Fits M C W (Z ^ W * (Z ^ W * Z ^ W)) ((S.q : F⟦X⟧) ^ k * (D : F) • y) := fun n hn => by
    rw [mul_smul_comm, hy, map_smul, coeff_X_pow_mul']; split; swap
    · simp [house, isIntegral_zero]; positivity
    refine ⟨((isIntegral_natCast M).pow n).mul (den (a, c) _ (by omega)), le_trans (house_mul ?_ (house_mul ((house_nat D).trans_le le) ?_))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hC))⟩
    · rw [← Nat.cast_pow, house_nat]; push_cast; exact power M.cast_nonneg hM hn.le
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => le_trans (by simpa [Sys.fund_map] using size φ (n - j) a c) ?_
    exact (pow_le_pow_right₀ (one φ) (by omega)).trans (pow_le_pow_left₀ (zero_le_one.trans (one φ)) (h₂ φ) W)
  have iterate (k) : ∀ A y, 0 ≤ A → Fits M C W A ((S.q : F⟦X⟧) ^ k * y) → Fits M C W (C ^ k * A) ((M : F) ^ k • y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro A y hA h
      rw [pow_succ, mul_assoc] at h
      rw [pow_succ', pow_succ', mul_assoc, mul_smul]
      exact divide _ _ _ (by positivity) (by rw [mul_smul_comm]; exact ih A _ hA h)
  replace fit := iterate k _ _ (by positivity) fit
  refine ⟨M ^ W * M ^ k * D, by positivity, le_trans ?_ final, fun n => ?_⟩
  · calc _ ≤ Z ^ W * Z ^ k * Z ^ W := by push_cast; gcongr
      _ ≤ _ := by rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hZ (by omega)
  rw [show (((M ^ W * M ^ k * D : ℕ) : F) • cut W y) n = (M ^ (W - n) : ℕ) * (M ^ n.1 * coeff n ((M : F) ^ k • (D : F) • y)) by
    simp [cut, ← mul_assoc, ← pow_add, ← add_assoc]]
  refine ⟨(isIntegral_natCast _).mul (fit n n.2).1, (house_mul (house_nat _).le (fit n n.2).2).trans (le_trans ?_ final)⟩
  have := power (by positivity) h₀ n.2.le; have := power M.cast_nonneg hM (Nat.sub_le W n)
  calc _ ≤ Z ^ W * (Z ^ k * (Z ^ W * (Z ^ W * Z ^ W)) * Z ^ W) := by push_cast; gcongr
    _ = _ := by ring

end PCurvatureTheory.Monodromy
