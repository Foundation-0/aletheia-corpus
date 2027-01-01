import Ising.Shared.Foundations.Prelude

/-!
# Convergent complex power series: products, substitution, Taylor series

A bridge between formal power series `p : ℂ⟦X⟧` and the functions `z ↦ Σ_n p_n zⁿ` they define
where they converge absolutely.  Everything is stated with the majorant
`Σ_n ‖p_n‖ ‖z‖ⁿ` at a single point `z`:

* `blockEq_series_mul`: Cauchy products (formal product ↔ product of the sums), with the
  submultiplicativity of the majorant;
* `blockEq_series_pow`: powers;
* `blockEq_series_subst`: substitution `f.subst g` (formal composition ↔ composition of the
  sums) for `g` without constant term, under the natural majorant condition
  `Σ_k ‖f_k‖ (Σ_n ‖g_n‖ ‖z‖ⁿ)^k < ∞` (Fubini for the double series);
* `blockEq_series_maj_small`: the majorant of a series without constant term is small near `0`;
* `blockEq_series_taylor`: the Taylor series at `0` of a function holomorphic on a disc, with
  `blockEq_series_taylor_hasSum` and `blockEq_series_taylor_summable`;
* `blockEq_series_eq_of_eventually`: two power series with the same sum near `0` are equal;
* `BlockEqSeriesEval p z v` ("`p` converges absolutely at `z` with sum `v`") and its closure
  under ring operations, for transporting polynomial identities between functions and series.

Used by the block-equation module to pass between the formal block-tree identity and the
analytic inverse of the density.
-/

open Filter Topology
open scoped PowerSeries
open PowerSeries

namespace Ising3D

noncomputable section

/-- **Cauchy product.** If `p` and `q` converge absolutely at `z`, so does `p * q`; its majorant
is at most the product of the majorants, and its sum is the product of the sums. -/
theorem blockEq_series_mul {p q : ℂ⟦X⟧} {z : ℂ}
    (hp : Summable fun n ↦ ‖coeff n p‖ * ‖z‖ ^ n)
    (hq : Summable fun n ↦ ‖coeff n q‖ * ‖z‖ ^ n) :
    Summable (fun n ↦ ‖coeff n (p * q)‖ * ‖z‖ ^ n) ∧
      (∑' n, ‖coeff n (p * q)‖ * ‖z‖ ^ n ≤
        (∑' n, ‖coeff n p‖ * ‖z‖ ^ n) * ∑' n, ‖coeff n q‖ * ‖z‖ ^ n) ∧
      ∑' n, coeff n (p * q) * z ^ n = (∑' n, coeff n p * z ^ n) * ∑' n, coeff n q * z ^ n := by
  set F : ℕ → ℝ := fun n ↦ ‖coeff n p‖ * ‖z‖ ^ n with hF
  set G : ℕ → ℝ := fun n ↦ ‖coeff n q‖ * ‖z‖ ^ n with hG
  have hF0 : ∀ n, 0 ≤ F n := fun n ↦ by positivity
  have hG0 : ∀ n, 0 ≤ G n := fun n ↦ by positivity
  have hFn : Summable fun n ↦ ‖F n‖ := by
    simpa only [Real.norm_of_nonneg (hF0 _)] using hp
  have hGn : Summable fun n ↦ ‖G n‖ := by
    simpa only [Real.norm_of_nonneg (hG0 _)] using hq
  have hf : Summable fun n ↦ ‖coeff n p * z ^ n‖ := by
    simpa only [norm_mul, norm_pow] using hp
  have hg : Summable fun n ↦ ‖coeff n q * z ^ n‖ := by
    simpa only [norm_mul, norm_pow] using hq
  have hterm : ∀ n : ℕ, coeff n (p * q) * z ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff kl.1 p * z ^ kl.1 * (coeff kl.2 q * z ^ kl.2) := by
    intro n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]
    ring
  have hle : ∀ n : ℕ, ‖coeff n (p * q)‖ * ‖z‖ ^ n ≤
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, F kl.1 * G kl.2 := by
    intro n
    rw [← norm_pow, ← norm_mul, hterm n]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl _ ↦ ?_)
    simp only [hF, hG, norm_mul, norm_pow]
    exact le_rfl
  have hH : Summable fun n ↦ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, F kl.1 * G kl.2 := by
    have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hFn hGn
    refine h.congr fun n ↦ ?_
    exact Real.norm_of_nonneg (Finset.sum_nonneg fun kl _ ↦ mul_nonneg (hF0 _) (hG0 _))
  have hsum : Summable fun n ↦ ‖coeff n (p * q)‖ * ‖z‖ ^ n :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hle hH
  refine ⟨hsum, ?_, ?_⟩
  · rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hFn hGn]
    exact hsum.tsum_le_tsum hle hH
  · rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
    exact tsum_congr hterm

/-- **Powers.** If `g` converges absolutely at `z`, so does `g ^ k`; its majorant is at most
the `k`-th power of the majorant of `g`, and its sum is the `k`-th power of the sum. -/
theorem blockEq_series_pow {g : ℂ⟦X⟧} {z : ℂ} (hg : Summable fun n ↦ ‖coeff n g‖ * ‖z‖ ^ n)
    (k : ℕ) :
    Summable (fun n ↦ ‖coeff n (g ^ k)‖ * ‖z‖ ^ n) ∧
      (∑' n, ‖coeff n (g ^ k)‖ * ‖z‖ ^ n ≤ (∑' n, ‖coeff n g‖ * ‖z‖ ^ n) ^ k) ∧
      ∑' n, coeff n (g ^ k) * z ^ n = (∑' n, coeff n g * z ^ n) ^ k := by
  induction k with
  | zero =>
    have h1 : HasSum (fun n : ℕ ↦ ‖coeff n (1 : ℂ⟦X⟧)‖ * ‖z‖ ^ n) 1 := by
      have h := hasSum_single (f := fun n : ℕ ↦ ‖coeff n (1 : ℂ⟦X⟧)‖ * ‖z‖ ^ n) 0
        (fun n hn ↦ by simp [coeff_one, hn])
      simpa using h
    have h2 : HasSum (fun n : ℕ ↦ coeff n (1 : ℂ⟦X⟧) * z ^ n) 1 := by
      have h := hasSum_single (f := fun n : ℕ ↦ coeff n (1 : ℂ⟦X⟧) * z ^ n) 0
        (fun n hn ↦ by simp [coeff_one, hn])
      simpa using h
    simp only [pow_zero]
    exact ⟨h1.summable, h1.tsum_eq.le, h2.tsum_eq⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := blockEq_series_mul ih.1 hg
    rw [pow_succ, pow_succ, pow_succ]
    refine ⟨h1, h2.trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right ih.2.1 (tsum_nonneg fun n ↦ by positivity)
    · rw [h3, ih.2.2]

/-- The coefficients of `g ^ k` below degree `k` vanish when `g` has no constant term. -/
theorem blockEq_series_coeff_pow_eq_zero {g : ℂ⟦X⟧} (hg0 : constantCoeff g = 0) {n k : ℕ}
    (h : n < k) : coeff n (g ^ k) = 0 := by
  obtain ⟨g', rfl⟩ := X_dvd_iff.2 hg0
  rw [mul_pow, coeff_X_pow_mul']
  simp [not_le.2 h]

/-- The double family `f_k [Xⁿ](g^k) zⁿ` of a substitution is absolutely summable under the
majorant condition. -/
theorem blockEq_series_subst_summable {f g : ℂ⟦X⟧} {z : ℂ}
    (hg : Summable fun n ↦ ‖coeff n g‖ * ‖z‖ ^ n)
    (hf : Summable fun k ↦ ‖coeff k f‖ * (∑' n, ‖coeff n g‖ * ‖z‖ ^ n) ^ k) :
    Summable fun p : ℕ × ℕ ↦ ‖coeff p.1 f * (coeff p.2 (g ^ p.1) * z ^ p.2)‖ := by
  have hpow := fun k ↦ blockEq_series_pow hg k
  have hF0 : (0 : ℕ × ℕ → ℝ) ≤
      fun p : ℕ × ℕ ↦ ‖coeff p.1 f * (coeff p.2 (g ^ p.1) * z ^ p.2)‖ :=
    fun p ↦ norm_nonneg _
  refine (summable_prod_of_nonneg hF0).2 ⟨fun k ↦ ?_, ?_⟩
  · simp only [norm_mul, norm_pow]
    exact (hpow k).1.mul_left _
  · refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun n ↦ norm_nonneg _) (fun k ↦ ?_) hf
    simp only [norm_mul, norm_pow]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hpow k).2.1 (norm_nonneg _)

/-- **Substitution.** Let `g` have no constant term and converge absolutely at `z` with
majorant `G = Σ_n ‖g_n‖ ‖z‖ⁿ`, and let `Σ_k ‖f_k‖ G^k < ∞`.  Then the formal composition
`f.subst g` converges absolutely at `z` and its sum is `Σ_k f_k w^k`, `w = Σ_n g_n zⁿ`. -/
theorem blockEq_series_subst {f g : ℂ⟦X⟧} (hg0 : constantCoeff g = 0) {z : ℂ}
    (hg : Summable fun n ↦ ‖coeff n g‖ * ‖z‖ ^ n)
    (hf : Summable fun k ↦ ‖coeff k f‖ * (∑' n, ‖coeff n g‖ * ‖z‖ ^ n) ^ k) :
    Summable (fun n ↦ ‖coeff n (f.subst g)‖ * ‖z‖ ^ n) ∧
      HasSum (fun n ↦ coeff n (f.subst g) * z ^ n)
        (∑' k, coeff k f * (∑' n, coeff n g * z ^ n) ^ k) := by
  have hpow := fun k ↦ blockEq_series_pow hg k
  have hsum_norm := blockEq_series_subst_summable hg hf
  have hsum : Summable fun p : ℕ × ℕ ↦ coeff p.1 f * (coeff p.2 (g ^ p.1) * z ^ p.2) :=
    hsum_norm.of_norm
  have hrow : ∀ k, HasSum (fun n ↦ coeff k f * (coeff n (g ^ k) * z ^ n))
      (coeff k f * (∑' n, coeff n g * z ^ n) ^ k) := fun k ↦ by
    have h1 : Summable fun n ↦ coeff n (g ^ k) * z ^ n :=
      Summable.of_norm (by simpa only [norm_mul, norm_pow] using (hpow k).1)
    have h2 := h1.hasSum
    rw [(hpow k).2.2] at h2
    exact h2.mul_left _
  have hcol : ∀ n, HasSum (fun k ↦ coeff k f * (coeff n (g ^ k) * z ^ n))
      (coeff n (f.subst g) * z ^ n) := fun n ↦ by
    have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
    have hsupp : (Function.support fun d ↦ coeff d f • coeff n (g ^ d)) ⊆
        (Finset.range (n + 1) : Set ℕ) := by
      intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hlt
      exact hd (by rw [blockEq_series_coeff_pow_eq_zero hg0 (by omega), smul_zero])
    rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_mul]
    have h : HasSum (fun k ↦ coeff k f * (coeff n (g ^ k) * z ^ n))
        (∑ k ∈ Finset.range (n + 1), coeff k f * (coeff n (g ^ k) * z ^ n)) :=
      hasSum_sum_of_ne_finset_zero fun d hd ↦ by
        have : n < d := by
          rw [Finset.mem_range] at hd
          omega
        simp [blockEq_series_coeff_pow_eq_zero hg0 this]
    convert h using 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_eq_mul]
    ring
  have hS := hsum.hasSum
  have h1 := hS.prod_fiberwise hrow
  have hS' : HasSum (fun p : ℕ × ℕ ↦ coeff p.2 f * (coeff p.1 (g ^ p.2) * z ^ p.1))
      (∑' p : ℕ × ℕ, coeff p.1 f * (coeff p.2 (g ^ p.1) * z ^ p.2)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hS
  have h2 := hS'.prod_fiberwise hcol
  refine ⟨?_, by rw [h1.tsum_eq]; exact h2⟩
  have hsum_norm' : Summable fun p : ℕ × ℕ ↦
      ‖coeff p.2 f * (coeff p.1 (g ^ p.2) * z ^ p.1)‖ :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 hsum_norm
  have h3 := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦
    ‖coeff p.2 f * (coeff p.1 (g ^ p.2) * z ^ p.1)‖) (fun p ↦ norm_nonneg _)).1 hsum_norm'
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) h3.2
  rw [← norm_pow, ← norm_mul, ← (hcol n).tsum_eq]
  exact norm_tsum_le_tsum_norm (h3.1 n)

/-- The majorant of a power series without constant term is small near `0`. -/
theorem blockEq_series_maj_small {p : ℂ⟦X⟧} (hp0 : constantCoeff p = 0) {r : ℝ} (hr : 0 < r)
    (hp : Summable fun n ↦ ‖coeff n p‖ * r ^ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (0 : ℂ), Summable (fun n ↦ ‖coeff n p‖ * ‖z‖ ^ n) ∧
      ∑' n, ‖coeff n p‖ * ‖z‖ ^ n < ε := by
  set M : ℝ := ∑' n, ‖coeff n p‖ * r ^ n with hM
  have hM0 : 0 ≤ M := tsum_nonneg fun n ↦ by positivity
  have hδ : 0 < min r (ε * r / (M + 1)) := lt_min hr (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
  rw [mem_ball_zero_iff, lt_min_iff] at hz
  have hle : ∀ n, ‖coeff n p‖ * ‖z‖ ^ n ≤ ‖z‖ / r * (‖coeff n p‖ * r ^ n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : coeff 0 p = 0 := by rw [coeff_zero_eq_constantCoeff_apply, hp0]
      simp [this]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have h1 : ‖z‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg z) hz.1.le m
      have h2 : ‖z‖ / r * (‖coeff (m + 1) p‖ * r ^ (m + 1)) =
          ‖coeff (m + 1) p‖ * (‖z‖ * r ^ m) := by
        field_simp
        ring
      rw [h2, pow_succ, mul_comm (‖z‖ ^ m) ‖z‖]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg z)) (norm_nonneg _)
  have hs : Summable fun n ↦ ‖coeff n p‖ * ‖z‖ ^ n :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hle (hp.mul_left _)
  refine ⟨hs, ?_⟩
  calc ∑' n, ‖coeff n p‖ * ‖z‖ ^ n ≤ ∑' n, ‖z‖ / r * (‖coeff n p‖ * r ^ n) :=
        hs.tsum_le_tsum hle (hp.mul_left _)
    _ = ‖z‖ / r * M := tsum_mul_left
    _ ≤ ‖z‖ / r * (M + 1) := by
        have : 0 ≤ ‖z‖ / r := by positivity
        nlinarith
    _ < ε := by
        have h3 := hz.2
        rw [lt_div_iff₀ (by positivity)] at h3
        rw [div_mul_eq_mul_div, div_lt_iff₀ hr]
        exact h3

/-- **Abel's lemma.** A power series that converges at `z₀` converges absolutely at every `z`
with `‖z‖ < ‖z₀‖`. -/
theorem blockEq_series_summable_norm_of_summable {p : ℂ⟦X⟧} {z₀ : ℂ}
    (h : Summable fun n ↦ coeff n p * z₀ ^ n) {z : ℂ} (hz : ‖z‖ < ‖z₀‖) :
    Summable fun n ↦ ‖coeff n p‖ * ‖z‖ ^ n := by
  have hz₀ : 0 < ‖z₀‖ := (norm_nonneg z).trans_lt hz
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ h.tendsto_atTop_zero).exists_norm_le
  have hC' : ∀ n, ‖coeff n p‖ * ‖z₀‖ ^ n ≤ C := fun n ↦ by
    have := hC _ (Set.mem_range_self n)
    rwa [norm_mul, norm_pow] at this
  have hq0 : 0 ≤ ‖z‖ / ‖z₀‖ := by positivity
  have hq1 : ‖z‖ / ‖z₀‖ < 1 := (div_lt_one hz₀).2 hz
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left C)
  have e : ‖coeff n p‖ * ‖z‖ ^ n = ‖coeff n p‖ * ‖z₀‖ ^ n * (‖z‖ / ‖z₀‖) ^ n := by
    rw [div_pow]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (hC' n) (by positivity)

/-- The Taylor series at `0` of a complex function, as a formal power series. -/
def blockEq_series_taylor (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

/-- The constant coefficient of the Taylor series is the value at `0`. -/
theorem blockEq_series_taylor_constantCoeff (f : ℂ → ℂ) :
    constantCoeff (blockEq_series_taylor f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [blockEq_series_taylor]

/-- A function holomorphic on the disc `|z| < R` is the sum of its Taylor series there. -/
theorem blockEq_series_taylor_hasSum {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun n ↦ coeff n (blockEq_series_taylor f) * z ^ n) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf (mem_ball_zero_iff.2 hz)
  refine h.congr_fun fun n ↦ ?_
  simp only [blockEq_series_taylor, coeff_mk, sub_zero, smul_eq_mul]
  ring

/-- The Taylor series of a function holomorphic on the disc `|z| < R` converges absolutely
there. -/
theorem blockEq_series_taylor_summable {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {z : ℂ} (hz : ‖z‖ < R) :
    Summable fun n ↦ ‖coeff n (blockEq_series_taylor f)‖ * ‖z‖ ^ n := by
  obtain ⟨t, hzt, htR⟩ := exists_between hz
  have ht0 : 0 ≤ t := (norm_nonneg z).trans hzt.le
  have ht : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
  exact blockEq_series_summable_norm_of_summable
    (blockEq_series_taylor_hasSum hf (z := (t : ℂ)) (by rw [ht]; exact htR)).summable
    (by rw [ht]; exact hzt)

/-- The Taylor series of a function holomorphic on the disc `|z| < R` converges absolutely at
every real radius `0 ≤ r < R`. -/
theorem blockEq_series_taylor_summable_real {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) :
    Summable fun n ↦ ‖coeff n (blockEq_series_taylor f)‖ * r ^ n := by
  have h : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]
  have h1 := blockEq_series_taylor_summable hf (z := (r : ℂ)) (by rw [h]; exact hr)
  rwa [h] at h1

/-- An absolutely convergent power series converges. -/
theorem blockEq_series_summable_of_norm {p : ℂ⟦X⟧} {z : ℂ}
    (h : Summable fun n ↦ ‖coeff n p‖ * ‖z‖ ^ n) : Summable fun n ↦ coeff n p * z ^ n :=
  Summable.of_norm (by simpa only [norm_mul, norm_pow] using h)

/-- The series `X` sums to `z`. -/
theorem blockEq_series_hasSum_X (z : ℂ) : HasSum (fun n ↦ coeff n (X : ℂ⟦X⟧) * z ^ n) z := by
  have h := hasSum_single (f := fun n : ℕ ↦ coeff n (X : ℂ⟦X⟧) * z ^ n) 1
    (fun n hn ↦ by simp [coeff_X, hn])
  simpa using h

/-- The series `1` sums to `1`. -/
theorem blockEq_series_hasSum_one (z : ℂ) : HasSum (fun n ↦ coeff n (1 : ℂ⟦X⟧) * z ^ n) 1 := by
  have h := hasSum_single (f := fun n : ℕ ↦ coeff n (1 : ℂ⟦X⟧) * z ^ n) 0
    (fun n hn ↦ by simp [coeff_one, hn])
  simpa using h

/-- A power series whose sum vanishes near `0` is zero. -/
theorem blockEq_series_eq_zero_of_eventually {p : ℂ⟦X⟧}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ coeff n p * z ^ n) 0) : p = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  set P : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n p with hP
  set r : NNReal := ⟨ε / 2, by positivity⟩ with hr
  have hrv : (r : ℝ) = ε / 2 := rfl
  have hrε : dist ((r : ℝ) : ℂ) 0 < ε := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg, hrv]
    linarith
  have hrad : (r : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_tendsto (l := 0) ?_
    have hs := (hball hrε).summable.norm.tendsto_atTop_zero
    refine hs.congr fun n ↦ ?_
    rw [hP, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg]
  have hrpos : (0 : ENNReal) < r := by
    rw [ENNReal.coe_pos]
    exact half_pos hε
  have hfps : HasFPowerSeriesOnBall (0 : ℂ → ℂ) P 0 r :=
    { r_le := hrad
      r_pos := hrpos
      hasSum := fun {y} hy ↦ by
        have hy' : dist y 0 < ε := by
          rw [Metric.eball_coe, mem_ball_zero_iff] at hy
          rw [dist_zero_right]
          linarith
        have h1 := hball hy'
        simp only [hP, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply]
        exact h1 }
  have h0 : P = 0 := hfps.hasFPowerSeriesAt.eq_zero
  ext n
  have h1 := congrArg (fun Q : FormalMultilinearSeries ℂ ℂ ℂ ↦ Q.coeff n) h0
  simp only [hP, FormalMultilinearSeries.coeff_ofScalars] at h1
  rw [h1]
  simp [FormalMultilinearSeries.coeff]

/-- Two power series with the same sum near `0` are equal. -/
theorem blockEq_series_eq_of_eventually {p q : ℂ⟦X⟧} {F : ℂ → ℂ}
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ coeff n p * z ^ n) (F z))
    (hq : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ coeff n q * z ^ n) (F z)) : p = q := by
  rw [← sub_eq_zero]
  refine blockEq_series_eq_zero_of_eventually ?_
  filter_upwards [hp, hq] with z h1 h2
  have h := h1.sub h2
  rw [sub_self] at h
  refine h.congr_fun fun n ↦ ?_
  rw [map_sub, sub_mul]

/-! ### Evaluation of absolutely convergent series -/

/-- The power series `p` converges absolutely at `z`, with sum `v`. -/
def BlockEqSeriesEval (p : ℂ⟦X⟧) (z v : ℂ) : Prop :=
  Summable (fun n ↦ ‖coeff n p‖ * ‖z‖ ^ n) ∧ HasSum (fun n ↦ coeff n p * z ^ n) v

/-- Evaluation is multiplicative. -/
theorem blockEq_series_eval_mul {p q : ℂ⟦X⟧} {z a b : ℂ} (hp : BlockEqSeriesEval p z a)
    (hq : BlockEqSeriesEval q z b) : BlockEqSeriesEval (p * q) z (a * b) := by
  obtain ⟨h1, -, h3⟩ := blockEq_series_mul hp.1 hq.1
  refine ⟨h1, ?_⟩
  have h := (blockEq_series_summable_of_norm h1).hasSum
  rwa [h3, hp.2.tsum_eq, hq.2.tsum_eq] at h

/-- Evaluation is additive. -/
theorem blockEq_series_eval_add {p q : ℂ⟦X⟧} {z a b : ℂ} (hp : BlockEqSeriesEval p z a)
    (hq : BlockEqSeriesEval q z b) : BlockEqSeriesEval (p + q) z (a + b) := by
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hp.1.add hq.1)
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  · refine (hp.2.add hq.2).congr_fun fun n ↦ ?_
    rw [map_add, add_mul]

/-- Evaluation commutes with negation. -/
theorem blockEq_series_eval_neg {p : ℂ⟦X⟧} {z a : ℂ} (hp : BlockEqSeriesEval p z a) :
    BlockEqSeriesEval (-p) z (-a) := by
  refine ⟨?_, ?_⟩
  · refine hp.1.congr fun n ↦ ?_
    rw [map_neg, norm_neg]
  · refine hp.2.neg.congr_fun fun n ↦ ?_
    rw [map_neg, neg_mul]

/-- Evaluation commutes with subtraction. -/
theorem blockEq_series_eval_sub {p q : ℂ⟦X⟧} {z a b : ℂ} (hp : BlockEqSeriesEval p z a)
    (hq : BlockEqSeriesEval q z b) : BlockEqSeriesEval (p - q) z (a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact blockEq_series_eval_add hp (blockEq_series_eval_neg hq)

/-- The constant series `C c` evaluates to `c`. -/
theorem blockEq_series_eval_C (c z : ℂ) : BlockEqSeriesEval (C c) z c := by
  have h0 : ∀ n : ℕ, n ≠ 0 → coeff n (C c : ℂ⟦X⟧) = 0 := fun n hn ↦ by
    simp only [coeff_C, hn, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · exact (hasSum_single (f := fun n : ℕ ↦ ‖coeff n (C c : ℂ⟦X⟧)‖ * ‖z‖ ^ n) 0
      (fun n hn ↦ by simp [h0 n hn])).summable
  · have h := hasSum_single (f := fun n : ℕ ↦ coeff n (C c : ℂ⟦X⟧) * z ^ n) 0
      (fun n hn ↦ by simp [h0 n hn])
    simpa using h

/-- The series `1` evaluates to `1`. -/
theorem blockEq_series_eval_one (z : ℂ) : BlockEqSeriesEval 1 z 1 := by
  have h := blockEq_series_eval_C 1 z
  rwa [map_one] at h

/-- The series `X` evaluates to `z`. -/
theorem blockEq_series_eval_X (z : ℂ) : BlockEqSeriesEval X z z := by
  refine ⟨?_, blockEq_series_hasSum_X z⟩
  exact (hasSum_single (f := fun n : ℕ ↦ ‖coeff n (X : ℂ⟦X⟧)‖ * ‖z‖ ^ n) 1
    (fun n hn ↦ by simp [coeff_X, hn])).summable

/-- Evaluation commutes with powers. -/
theorem blockEq_series_eval_pow {p : ℂ⟦X⟧} {z a : ℂ} (hp : BlockEqSeriesEval p z a) (k : ℕ) :
    BlockEqSeriesEval (p ^ k) z (a ^ k) := by
  induction k with
  | zero => simpa using blockEq_series_eval_one z
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact blockEq_series_eval_mul ih hp

/-- The Taylor series of a function holomorphic on the disc `|z| < R` evaluates to the function
there. -/
theorem blockEq_series_eval_taylor {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {z : ℂ} (hz : ‖z‖ < R) :
    BlockEqSeriesEval (blockEq_series_taylor f) z (f z) :=
  ⟨blockEq_series_taylor_summable hf hz, blockEq_series_taylor_hasSum hf hz⟩

/-- Two power series with the same evaluations near `0` are equal. -/
theorem blockEq_series_eval_unique {p q : ℂ⟦X⟧} {F : ℂ → ℂ}
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), BlockEqSeriesEval p z (F z))
    (hq : ∀ᶠ z in 𝓝 (0 : ℂ), BlockEqSeriesEval q z (F z)) : p = q :=
  blockEq_series_eq_of_eventually (hp.mono fun _ h ↦ h.2) (hq.mono fun _ h ↦ h.2)

/-- The value of an evaluation is bounded by the majorant. -/
theorem blockEq_series_eval_norm_le {p : ℂ⟦X⟧} {z a : ℂ} (hp : BlockEqSeriesEval p z a) :
    ‖a‖ ≤ ∑' n, ‖coeff n p‖ * ‖z‖ ^ n := by
  rw [← hp.2.tsum_eq]
  have h : Summable fun n ↦ ‖coeff n p * z ^ n‖ := by
    simpa only [norm_mul, norm_pow] using hp.1
  refine (norm_tsum_le_tsum_norm h).trans_eq ?_
  simp only [norm_mul, norm_pow]

end

end Ising3D
