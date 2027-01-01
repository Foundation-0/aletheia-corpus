import Ising.Shared.Anisotropic.Poles.PoleCapPolar

/-!
# The leading coefficient at a pole of bounded order

For `f ∈ polarAt z r n` ("pole of order at most `n` at the zeros of `1 - q^r`") the leading
coefficient is `polarLead z r n f = ((1 - q^r)^n f)(z)`. It is additive on `polarAt z r n`,
multiplicative with respect to the filtration, and vanishes on `polarAt z r k` for `k < n` when
`z` is a primitive `r`-th root of unity. Consequently two functions that differ by an element
of lower order have the same leading coefficient (`polarLead_eq_of_sub_mem`).

For series: division by a series with constant coefficient `1` changes a coefficient by terms
whose orders are controlled (`coeff_sub_coeff_mem_polarAt_of_mul_eq`), and for bounds
`n ↦ n - t`, `t > 0`, the formal logarithm agrees with the series up to terms of order one less
(`coeff_log_sub_coeff_mem_polarAt`).
-/

namespace Ising3D

/-- The leading coefficient `((1 - q^r)^n f)(z)` of a function with a pole of order at most `n`
at `z` (a junk value if `f ∉ polarAt z r n`). -/
noncomputable def polarLead (z : ℂ) (r n : ℕ) (f : RatFunc ℚ) : ℂ :=
  ratEval z ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ n * f)

section Lead

variable {z : ℂ} {r n : ℕ} {f g : RatFunc ℚ}

/-- The leading coefficient of `0`. -/
theorem polarLead_zero (z : ℂ) (r n : ℕ) : polarLead z r n 0 = 0 := by
  rw [polarLead, mul_zero, ratEval_zero]

/-- The leading coefficient is additive on `polarAt z r n`. -/
theorem polarLead_add (hf : f ∈ polarAt z r n) (hg : g ∈ polarAt z r n) :
    polarLead z r n (f + g) = polarLead z r n f + polarLead z r n g := by
  rw [polarLead, mul_add, ratEval_add (mem_polarAt_iff.mp hf) (mem_polarAt_iff.mp hg)]
  rfl

/-- The leading coefficient of a finite sum of elements of `polarAt z r n`. -/
theorem polarLead_sum {ι : Type*} (s : Finset ι) (F : ι → RatFunc ℚ)
    (hF : ∀ i ∈ s, F i ∈ polarAt z r n) :
    polarLead z r n (∑ i ∈ s, F i) = ∑ i ∈ s, polarLead z r n (F i) := by
  rw [polarLead, Finset.mul_sum, ratEval_sum _ _ fun i hi ↦ mem_polarAt_iff.mp (hF i hi)]
  rfl

/-- At a primitive `r`-th root of unity the leading coefficient of order `n` vanishes on the
functions with a pole of order `k < n`. -/
theorem polarLead_eq_zero_of_mem_of_lt (hz : IsPrimitiveRoot z r) {k : ℕ}
    (hf : f ∈ polarAt z r k) (hkn : k < n) : polarLead z r n f = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkn
  have he : (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (k + m + 1) * f =
      (1 - (RatFunc.X : RatFunc ℚ) ^ r) *
        ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ m * ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * f)) := by
    ring
  have hX := one_sub_X_pow_mem_regAt z r
  rw [polarLead, he, ratEval_mul hX (Subring.mul_mem _ (Subring.pow_mem _ hX m)
    (mem_polarAt_iff.mp hf)), ratEval_one_sub_X_pow_self hz, zero_mul]

/-- Functions that differ by a function with a pole of lower order have the same leading
coefficient. -/
theorem polarLead_eq_of_sub_mem (hz : IsPrimitiveRoot z r) {k : ℕ} (h : f - g ∈ polarAt z r k)
    (hkn : k < n) (hg : g ∈ polarAt z r n) : polarLead z r n f = polarLead z r n g := by
  have he : f = (f - g) + g := by ring
  rw [he, polarLead_add (polarAt_mono hkn.le h) hg, polarLead_eq_zero_of_mem_of_lt hz h hkn,
    zero_add]

/-- Subtracting a function with a pole of lower order does not change the leading
coefficient. -/
theorem polarLead_sub_eq (hz : IsPrimitiveRoot z r) {k : ℕ} (hg : g ∈ polarAt z r k)
    (hkn : k < n) (hf : f ∈ polarAt z r n) : polarLead z r n (f - g) = polarLead z r n f :=
  polarLead_eq_of_sub_mem hz (by rw [sub_sub_cancel_left]; exact neg_mem hg) hkn hf

/-- Leading coefficients multiply. -/
theorem polarLead_mul {m : ℕ} (hf : f ∈ polarAt z r m) (hg : g ∈ polarAt z r n) :
    polarLead z r (m + n) (f * g) = polarLead z r m f * polarLead z r n g := by
  rw [polarLead, pow_add, mul_mul_mul_comm,
    ratEval_mul (mem_polarAt_iff.mp hf) (mem_polarAt_iff.mp hg)]
  rfl

/-- Multiplying by a regular function multiplies the leading coefficient by its value. -/
theorem polarLead_regAt_mul {c : RatFunc ℚ} (hc : c ∈ regAt z) (hf : f ∈ polarAt z r n) :
    polarLead z r n (c * f) = ratEval z c * polarLead z r n f := by
  rw [polarLead, mul_left_comm, ratEval_mul hc (mem_polarAt_iff.mp hf)]
  rfl

/-- The leading coefficient of order `n + 1` of `f` is the one of order `n` of
`(1 - q^r) f`. -/
theorem polarLead_succ (z : ℂ) (r n : ℕ) (f : RatFunc ℚ) :
    polarLead z r (n + 1) f = polarLead z r n ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * f) := by
  rw [polarLead, polarLead, pow_succ, mul_assoc]

end Lead

section Series

variable {σ : Type*} {z : ℂ} {r : ℕ}

/-- Dividing by a series with constant coefficient `1`, difference form: if `g * f = h` and
`f(0) = 1`, then `[w^μ] g - [w^μ] h` is a combination of the products `[w^α] g [w^β] f` with
`α + β = μ`, `β ≠ 0`; its pole order is at most `k` as soon as `φ x + ψ y ≤ k` for
`x + y = |μ|`, `x < |μ|`, where `φ`, `ψ` bound the pole orders of the coefficients of `g`,
`f`. -/
theorem coeff_sub_coeff_mem_polarAt_of_mul_eq {g f h : MvPowerSeries σ (RatFunc ℚ)}
    (hgf : g * f = h) (hf0 : MvPowerSeries.constantCoeff f = 1) (μ : σ →₀ ℕ) {k : ℕ}
    {φ ψ : ℕ → ℕ} (hg : poleCapBd z r φ g) (hf : poleCapBd z r ψ f)
    (hk : ∀ x y, x + y = μ.degree → x < μ.degree → φ x + ψ y ≤ k) :
    MvPowerSeries.coeff μ g - MvPowerSeries.coeff μ h ∈ polarAt z r k := by
  classical
  have hmem : (μ, 0) ∈ Finset.HasAntidiagonal.antidiagonal μ := by simp
  have hc := congrArg (MvPowerSeries.coeff μ) hgf
  rw [MvPowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem] at hc
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, mul_one] at hc
  rw [← hc, sub_add_cancel_left]
  refine neg_mem (sum_mem fun p hp ↦ ?_)
  obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hp, map_add]
  have h2 : p.2.degree ≠ 0 := fun h0 ↦ by
    have h2 : p.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp h0
    exact hne (Prod.ext (by rw [← hp, h2, add_zero]) h2)
  exact mul_mem_polarAt_of_le (hg p.1) (hf p.2) (hk _ _ hdeg (by omega))

/-- A product of two series without constant term, with pole orders bounded by `n ↦ n - t`,
`t > 0`: the coefficients of degree `n` of the product have pole order at most
`n - (t + 1)`. -/
theorem coeff_mul_mem_polarAt_of_constantCoeff_eq_zero {t : ℕ} (ht : 0 < t)
    {f g : MvPowerSeries σ (RatFunc ℚ)} (hf0 : MvPowerSeries.constantCoeff f = 0)
    (hg0 : MvPowerSeries.constantCoeff g = 0) (hf : poleCapBd z r (fun n ↦ n - t) f)
    (hg : poleCapBd z r (fun n ↦ n - t) g) (μ : σ →₀ ℕ) :
    MvPowerSeries.coeff μ (f * g) ∈ polarAt z r (μ.degree - (t + 1)) := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine sum_mem fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hp, map_add]
  by_cases h1 : p.1.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp h1, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hf0, zero_mul]
    exact zero_mem _
  by_cases h2 : p.2.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp h2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hg0, mul_zero]
    exact zero_mem _
  have hf1 : MvPowerSeries.coeff p.1 f ∈ polarAt z r (p.1.degree - t) := hf p.1
  have hg1 : MvPowerSeries.coeff p.2 g ∈ polarAt z r (p.2.degree - t) := hg p.2
  exact mul_mem_polarAt_of_le hf1 hg1 (by omega)

/-- The formal logarithm agrees with the series up to terms of lower order: if `f = 1 + O(w)`
and the coefficients of `f` of degree `n` have pole order at most `n - t`, `t > 0`, then
`[w^μ] log f - [w^μ] f` has pole order at most `|μ| - (t + 1)`. -/
theorem coeff_log_sub_coeff_mem_polarAt {t : ℕ} (ht : 0 < t)
    {f : MvPowerSeries σ (RatFunc ℚ)} (hf0 : MvPowerSeries.constantCoeff f = 1)
    (hf : poleCapBd z r (fun n ↦ n - t) f) (μ : σ →₀ ℕ) :
    MvPowerSeries.coeff μ ((PowerSeries.log ℚ).subst (f - 1)) - MvPowerSeries.coeff μ f ∈
      polarAt z r (μ.degree - (t + 1)) := by
  have hY0 : MvPowerSeries.constantCoeff (f - 1) = 0 := by rw [map_sub, hf0, map_one, sub_self]
  have hY : poleCapBd z r (fun n ↦ n - t) (f - 1) := poleCapBd_sub hf (poleCapBd_one _)
  have key : ∀ n, MvPowerSeries.coeff μ ((f - 1) ^ (n + 2)) ∈
      polarAt z r (μ.degree - (t + 1)) := by
    intro n
    rw [pow_succ']
    exact coeff_mul_mem_polarAt_of_constantCoeff_eq_zero ht hY0
      (by rw [map_pow, hY0, zero_pow (Nat.succ_ne_zero n)]) hY (poleCapBd_pow hY (n + 1)) μ
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hY0),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (μ.degree + 2)) ?_,
    Finset.sum_range_succ', Finset.sum_range_succ']
  · have h1 : PowerSeries.coeff (0 + 1) (PowerSeries.log ℚ) = 1 := by
      simp [PowerSeries.coeff_log]
    have h0 : PowerSeries.coeff 0 (PowerSeries.log ℚ) = 0 := by simp [PowerSeries.coeff_log]
    rw [h1, h0, one_smul, zero_smul, add_zero, zero_add, pow_one, map_sub,
      show ∀ a b c : RatFunc ℚ, a + (b - c) - b = a - c from fun a b c ↦ by ring]
    simp only [Algebra.smul_def]
    exact sub_mem (sum_mem fun n _ ↦
      regAt_mul_mem_polarAt (algebraMap_rat_mem_regAt z _) (key n))
      (mem_polarAt_of_mem_regAt (seriesRegBelow_one z (μ.degree + 1) μ (by omega)) _)
  · intro d hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hd'
    apply hd
    dsimp only
    rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : μ.degree < d))
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d hY0)

end Series

end Ising3D
