import Ising.Shared.Pressure.LeeYang.LeeYangCoeff

/-!
# The partition function in a field as a lattice-gas polynomial, and its logarithm as a series
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- `Z_Λ(K, h) = e^{K |bonds| + h |Λ|} Ξ_Λ(e^{-2h})`. -/
theorem partitionFn_eq_latticeGasPoly (Λ : Finset Site) (K h : ℝ) :
    partitionFn Λ (fun _ ↦ K) h =
      Real.exp (K * (bonds Λ).card + h * Λ.card) *
        (latticeGasPoly Λ K).eval (Real.exp (-2 * h)) := by
  rw [partitionFn, latticeGasPoly, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  have h1 : ∀ b ∈ bonds Λ, K * spin S b.1 * spin S (b.1 + unitVec b.2) =
      K - 2 * K * (if ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S) then 1 else 0) := by
    intro b _
    simp only [spin]
    split_ifs <;> simp_all <;> ring
  have h2 : ∀ x ∈ Λ, spin S x = 1 - 2 * (if x ∈ S then 1 else 0) := by
    intro x _
    simp only [spin]
    split_ifs <;> norm_num
  rw [Polynomial.eval_monomial, boltzmann, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
    ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  ring

/-- A real power series with coefficients `O(nᵏ)` converges absolutely on `|x| < 1`. -/
theorem summable_norm_mul_pow_of_abs_le (a : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (ha : ∀ n, |a n| ≤ C * (n : ℝ) ^ k) (x : ℝ) (hx : |x| < 1) :
    Summable fun n ↦ ‖a n * x ^ n‖ := by
  have hq : ‖|x|‖ < 1 := by rwa [Real.norm_eq_abs, abs_abs]
  refine Summable.of_norm_bounded
    ((summable_pow_mul_geometric_of_norm_lt_one k hq).mul_left C) fun n ↦ ?_
  rw [norm_norm, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (abs_nonneg x) n)

/-- Termwise differentiation of a real power series with bounded coefficients on `|x| < 1`. -/
theorem hasDerivAt_tsum_mul_pow_of_abs_le (a : ℕ → ℝ) (C : ℝ) (ha : ∀ n, |a n| ≤ C) (x : ℝ)
    (hx : |x| < 1) :
    HasDerivAt (fun y ↦ ∑' n, a n * y ^ n) (∑' n, a n * (n * x ^ (n - 1))) x := by
  set r : ℝ := (|x| + 1) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hxr : |x| < r := by linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans (ha 0)
  have hq : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr0]
    linarith
  have hsum : Summable fun n ↦ a n * x ^ n :=
    (summable_norm_mul_pow_of_abs_le a C 0 (fun n ↦ by simpa using ha n) x hx).of_norm
  clear_value r
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r) (y₀ := x)
    (g := fun n y ↦ a n * y ^ n) (g' := fun n y ↦ a n * (n * y ^ (n - 1)))
    (u := fun n : ℕ ↦ C / r * ((n : ℝ) ^ 1 * r ^ n))
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left _) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (a n)) (fun n y hy ↦ ?_)
    (abs_lt.mp hxr) hsum (abs_lt.mp hxr)
  rcases n with _ | m
  · simp
  · have hy' : |y| ≤ r := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.add_sub_cancel, Nat.abs_cast]
    calc |a (m + 1)| * (((m + 1 : ℕ) : ℝ) * |y| ^ m)
        ≤ C * (((m + 1 : ℕ) : ℝ) * r ^ m) := by
          refine mul_le_mul (ha _) ?_ (by positivity) hC
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy' m)
            (by positivity)
      _ = C / r * ((((m + 1 : ℕ) : ℝ)) ^ 1 * r ^ (m + 1)) := by
          rw [div_mul_eq_mul_div, eq_div_iff hr0.ne']
          ring

/-- Logarithmic derivative of the formal logarithm over `ℝ`: `(log f)' · f = f'`. -/
theorem derivative_logOf_mul_self_real (f : ℝ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) :
    d⁄dX (PowerSeries.logOf f) * f = d⁄dX f := by
  have hs : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  have h1 := congrArg (PowerSeries.subst (f - 1))
    (PowerSeries.derivative_log_mul_one_add_X (A := ℝ))
  rw [← PowerSeries.coe_substAlgHom hs, map_mul, map_add, map_one,
    PowerSeries.coe_substAlgHom hs, PowerSeries.subst_X hs, add_sub_cancel] at h1
  rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hs, mul_assoc, mul_comm (d⁄dX _),
    ← mul_assoc, h1]
  simp

/-- Coefficientwise form of `X Ξ' = Ξ · X (log Ξ)'`. -/
theorem natCast_mul_coeff_latticeGasPoly_eq (Λ : Finset Site) (K : ℝ) (n : ℕ) :
    (n : ℝ) * (latticeGasPoly Λ K).coeff n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (latticeGasPoly Λ K).coeff ij.1 * (ij.2 * gasLogCoeff Λ K ij.2) := by
  have hP0 : PowerSeries.constantCoeff ((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) = 1 := by
    rw [Polynomial.constantCoeff_coe, latticeGasPoly_coeff_zero]
  have key := derivative_logOf_mul_self_real _ hP0
  rcases n with _ | m
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ']
    have h := congrArg (PowerSeries.coeff m) key
    rw [PowerSeries.coeff_derivative, mul_comm, PowerSeries.coeff_mul] at h
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_derivative] at h
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    rw [mul_comm, Nat.cast_succ, ← h]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [gasLogCoeff, ← PowerSeries.logOf_eq]
    push_cast
    ring

/-- The lattice-gas polynomial is positive at nonnegative arguments. -/
theorem eval_latticeGasPoly_pos (Λ : Finset Site) (K y : ℝ) (hy : 0 ≤ y) :
    0 < (latticeGasPoly Λ K).eval y := by
  rw [latticeGasPoly, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun S _ ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg hy _)) (Finset.empty_mem_powerset Λ))
  simp only [Finset.card_empty, pow_zero, mul_one]
  exact Real.exp_pos _

/-- For `K ≥ 0` and `0 ≤ x < 1`, `log Ξ_Λ(x)` is the sum of its formal power series. -/
theorem hasSum_gasLogCoeff (Λ : Finset Site) (K : ℝ) (hK : 0 ≤ K) (x : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ gasLogCoeff Λ K n * x ^ n)
      (Real.log ((latticeGasPoly Λ K).eval x)) := by
  have hC := natCast_mul_coeff_latticeGasPoly_eq Λ K
  set c : ℕ → ℝ := gasLogCoeff Λ K with hc_def
  have hc : ∀ n, |c n| ≤ Λ.card := fun n ↦ by
    rcases n with _ | m
    · simp [hc_def, gasLogCoeff_zero]
    · refine (abs_gasLogCoeff_le Λ K hK (m + 1) (by omega)).trans
        (div_le_self (Nat.cast_nonneg _) ?_)
      exact_mod_cast Nat.succ_pos m
  set N := (latticeGasPoly Λ K).natDegree with hN
  set p : ℕ → ℝ := fun n ↦ (latticeGasPoly Λ K).coeff n with hp_def
  set P : ℝ → ℝ := fun y ↦ (latticeGasPoly Λ K).eval y with hP_def
  set f : ℝ → ℝ := fun y ↦ ∑' n, c n * y ^ n with hf_def
  set D : ℝ → ℝ := fun y ↦ ∑' n, c n * (n * y ^ (n - 1)) with hD_def
  set P' : ℝ → ℝ := fun y ↦ ∑ n ∈ Finset.range (N + 1), p n * (n * y ^ (n - 1)) with hP'_def
  have hc0' : c 0 = 0 := gasLogCoeff_zero Λ K
  have hPsum : ∀ y : ℝ, P y = ∑ n ∈ Finset.range (N + 1), p n * y ^ n := fun y ↦
    Polynomial.eval_eq_sum_range y
  have hp : ∀ n ∉ Finset.range (N + 1), p n = 0 := fun n hn ↦ by
    have hn' : N < n := by simpa using hn
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn'
  have hderivP : ∀ x : ℝ, HasDerivAt P (P' x) x := by
    intro x
    have hfun : P = fun y ↦ ∑ n ∈ Finset.range (N + 1), p n * y ^ n := funext hPsum
    rw [hfun]
    exact HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_pow n x).const_mul (p n)
  have hderivf : ∀ x : ℝ, |x| < 1 → HasDerivAt f (D x) x :=
    fun x hx ↦ hasDerivAt_tsum_mul_pow_of_abs_le c _ hc x hx
  -- the identity `P · D = P'` on `(0, 1)`
  have hid : ∀ s : ℝ, 0 < s → s < 1 → P s * D s = P' s := by
    intro s hs hs1
    have hsa : |s| < 1 := by rwa [abs_of_pos hs]
    have hE : s * D s = ∑' n, (n * c n) * s ^ n := by
      rw [hD_def, ← tsum_mul_left]
      congr 1
      funext n
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have hP's : s * P' s = ∑ n ∈ Finset.range (N + 1), (n * p n) * s ^ n := by
      rw [hP'_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have h1 : Summable fun n ↦ ‖p n * s ^ n‖ :=
      summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ by simp [hp n hn]
    have h2 : Summable fun n ↦ ‖(n * c n) * s ^ n‖ := by
      refine summable_norm_mul_pow_of_abs_le (fun n ↦ n * c n) (Λ.card : ℝ) 1 (fun n ↦ ?_) s hsa
      rw [abs_mul, Nat.abs_cast, pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hc n) (Nat.cast_nonneg n)
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2
    have hPs : ∑' n, p n * s ^ n = P s := by
      rw [hPsum, tsum_eq_sum fun n hn ↦ by simp [hp n hn]]
    have hterm : ∀ n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        p kl.1 * s ^ kl.1 * ((kl.2 * c kl.2) * s ^ kl.2) = (n * p n) * s ^ n := by
      intro n
      rw [hC n, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      rw [← hkl, pow_add]
      ring
    simp only [hterm] at hcauchy
    rw [hPs, tsum_eq_sum (f := fun n : ℕ ↦ (n : ℝ) * p n * s ^ n)
      fun n hn ↦ by simp [hp n hn], ← hP's, ← hE] at hcauchy
    apply mul_left_cancel₀ hs.ne'
    rw [← hcauchy]
    ring
  -- integrate `(log P - f)' = 0` on `[0, x]`
  have hsumx : Summable fun n ↦ c n * x ^ n :=
    (summable_norm_mul_pow_of_abs_le c _ 0 (fun n ↦ by simpa using hc n) x
      (by rwa [abs_of_nonneg hx0])).of_norm
  have hf0 : f 0 = 0 := by
    change ∑' n, c n * (0 : ℝ) ^ n = 0
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp [hc0']
  have hP0 : P 0 = 1 := by
    simp only [hP_def, ← Polynomial.coeff_zero_eq_eval_zero, latticeGasPoly_coeff_zero]
  suffices h : Real.log (P x) = f x by
    change HasSum (fun n ↦ c n * x ^ n) (Real.log (P x))
    rw [h]
    exact hsumx.hasSum
  rcases hx0.eq_or_lt with rfl | hxpos
  · rw [hP0, hf0, Real.log_one]
  set g : ℝ → ℝ := fun y ↦ Real.log (P y) - f y with hg_def
  have hg : ∀ y ∈ Set.Icc 0 x, HasDerivAt g (P' y / P y - D y) y := by
    intro y hy
    have hPy : P y ≠ 0 := (eval_latticeGasPoly_pos Λ K y hy.1).ne'
    exact ((hderivP y).log hPy).sub (hderivf y (by rw [abs_of_nonneg hy.1]; linarith [hy.2]))
  obtain ⟨ξ, -, hξeq⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hxpos
    (fun y hy ↦ (hg y hy).continuousAt.continuousWithinAt) fun y hy ↦ by
      have h := hg y ⟨hy.1.le, hy.2.le⟩
      have hPy : P y ≠ 0 := (eval_latticeGasPoly_pos Λ K y hy.1.le).ne'
      rwa [← hid y hy.1 (hy.2.trans hx1), mul_div_cancel_left₀ _ hPy, sub_self] at h
  have hg0 : g 0 = 0 := by
    simp only [hg_def, hP0, hf0, Real.log_one, sub_zero]
  rw [hg0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hξeq
  rcases hξeq with h | h
  · simpa [hg_def, sub_eq_zero] using h
  · exact absurd h hxpos.ne'

end Ising3D
