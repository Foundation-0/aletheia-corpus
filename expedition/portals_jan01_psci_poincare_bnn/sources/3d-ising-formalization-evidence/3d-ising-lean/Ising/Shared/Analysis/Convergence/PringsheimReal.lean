import Ising.Shared.Foundations.Prelude

/-!
# A real Pringsheim lemma

Let `Σ bₙ tⁿ` be a real power series whose coefficients are eventually nonnegative and which
converges absolutely on `[0, R)`, `R > 0`. If some function analytic at `R` agrees with the sum
of the series on a left neighbourhood of `R`, then the series converges absolutely at some
`r' > R` (`real_pringsheim`). Equivalently: if the radius of convergence is exactly `R`, the sum
has no analytic continuation through `R` (`real_pringsheim_radius`).

The proof re-expands the series at a point `r` just below `R`
(`FormalMultilinearSeries.changeOrigin`): the `k`-th Taylor coefficient at `r` is
`c_k = Σ_l C(k + l, k) b_{k+l} r^l` (`ofScalars_changeOrigin_hasSum`). The analytic continuation
makes `Σ_k c_k s^k` converge for some `s` with `r + s > R`, and for nonnegative coefficients the
double series can be regrouped into `Σₙ bₙ (r + s)ⁿ`.
-/

open Filter Topology

open scoped NNReal ENNReal

namespace Ising3D

/-- The scalar power series with coefficients `b`, evaluated on an arbitrary vector of
arguments: `b n` times the product of the arguments. -/
theorem ofScalars_real_apply (b : ℕ → ℝ) (n : ℕ) (v : Fin n → ℝ) :
    FormalMultilinearSeries.ofScalars ℝ b n v = b n * ∏ i, v i := by
  simp [FormalMultilinearSeries.ofScalars, List.prod_ofFn]

/-- The terms of the series defining the `k`-th coefficient of the re-expansion of a scalar
power series, on constant arguments. -/
theorem ofScalars_changeOriginSeries_apply_const (b : ℕ → ℝ) (k l : ℕ) (x y : ℝ) :
    (FormalMultilinearSeries.ofScalars ℝ b).changeOriginSeries k l (fun _ ↦ x) (fun _ ↦ y) =
      ((k + l).choose k : ℝ) * b (k + l) * x ^ l * y ^ k := by
  have hterm : ∀ s : {s : Finset (Fin (k + l)) // s.card = l},
      (FormalMultilinearSeries.ofScalars ℝ b).changeOriginSeriesTerm k l s s.2
        (fun _ ↦ x) (fun _ ↦ y) = b (k + l) * x ^ l * y ^ k := by
    rintro ⟨s, hs⟩
    rw [FormalMultilinearSeries.changeOriginSeriesTerm_apply, ofScalars_real_apply,
      Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, Finset.prod_const, hs,
      Finset.card_univ_sdiff, Fintype.card_fin, hs, Nat.add_sub_cancel, mul_assoc]
  simp only [FormalMultilinearSeries.changeOriginSeries, sum_apply, hterm, Finset.sum_const,
    Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.choose_symm_add]
  ring

/-- The Taylor coefficients of a real scalar power series re-expanded at a point `x` inside its
disc of convergence: the `k`-th coefficient is `Σ_l C(k + l, k) b_{k+l} x^l`. -/
theorem ofScalars_changeOrigin_hasSum (b : ℕ → ℝ) {x : ℝ}
    (hx : ENNReal.ofReal |x| < (FormalMultilinearSeries.ofScalars ℝ b).radius) (k : ℕ) :
    HasSum (fun l : ℕ ↦ ((k + l).choose k : ℝ) * b (k + l) * x ^ l)
      ((FormalMultilinearSeries.ofScalars ℝ b).changeOrigin x k fun _ ↦ 1) := by
  set p := FormalMultilinearSeries.ofScalars ℝ b
  have hr : 0 < p.radius := pos_of_gt hx
  have hmem : x ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact hx
  have h := (p.hasFPowerSeriesOnBall_changeOrigin k hr).hasSum hmem
  rw [zero_add] at h
  have h' := h.mapL (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ fun _ ↦ 1)
  simpa only [ContinuousMultilinearMap.apply_apply, p, ofScalars_changeOriginSeries_apply_const,
    one_pow, mul_one] using h'

/-- Absolute summability at `r ≥ 0` bounds the radius of convergence of a scalar power series
from below. -/
theorem ofReal_le_radius_of_summable_abs (b : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : Summable fun n : ℕ ↦ |b n| * r ^ n) :
    ENNReal.ofReal r ≤ (FormalMultilinearSeries.ofScalars ℝ b).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal hr]
  refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
  simpa only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, NNReal.coe_mk] using h

/-- Inside the disc of convergence a scalar power series is absolutely summable. -/
theorem summable_abs_of_lt_radius (b : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ENNReal.ofReal r < (FormalMultilinearSeries.ofScalars ℝ b).radius) :
    Summable fun n : ℕ ↦ |b n| * r ^ n := by
  rw [ENNReal.ofReal_eq_coe_nnreal hr] at h
  simpa only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, NNReal.coe_mk] using
    (FormalMultilinearSeries.ofScalars ℝ b).summable_norm_mul_pow h

/-- If a scalar power series is absolutely summable at every `r ∈ [0, R)`, its radius of
convergence is at least `R`. -/
theorem ofReal_le_radius_of_forall_summable_abs (b : ℕ → ℝ) {R : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ |b n| * r ^ n) :
    ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℝ b).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hrR : (r : ℝ) < R := by
    by_contra hle
    rw [not_lt] at hle
    exact absurd hr (not_lt.2 (by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hle))
  have := ofReal_le_radius_of_summable_abs b r.coe_nonneg (h r r.coe_nonneg hrR)
  rwa [ENNReal.ofReal_coe_nnreal] at this

/-- The sum of a scalar power series is analytic at every point of the open disc of
convergence. -/
theorem analyticAt_tsum_of_lt_radius (b : ℕ → ℝ) {t : ℝ}
    (ht : ENNReal.ofReal |t| < (FormalMultilinearSeries.ofScalars ℝ b).radius) :
    AnalyticAt ℝ (fun t : ℝ ↦ ∑' n : ℕ, b n * t ^ n) t := by
  set p := FormalMultilinearSeries.ofScalars ℝ b
  have hr : 0 < p.radius := pos_of_gt ht
  have hsum : p.sum = fun t : ℝ ↦ ∑' n : ℕ, b n * t ^ n := by
    funext t
    exact FormalMultilinearSeries.ofScalars_sum_eq _ t
  have h := p.hasFPowerSeriesOnBall hr
  rw [hsum] at h
  apply h.analyticAt_of_mem
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
  exact ht

/-- **Real Pringsheim lemma, nonnegative coefficients.** If `bₙ ≥ 0`, the series `Σ bₙ rⁿ`
converges for every `0 ≤ r < R` and some function analytic at `R` agrees with its sum on a left
neighbourhood of `R`, then the series converges at some `r' > R`. -/
theorem real_pringsheim_of_nonneg {b : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (hb : ∀ n, 0 ≤ b n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ b n * r ^ n)
    {g : ℝ → ℝ} (hg : AnalyticAt ℝ g R)
    (heq : ∀ᶠ t in 𝓝[<] R, g t = ∑' n : ℕ, b n * t ^ n) :
    ∃ r' : ℝ, R < r' ∧ Summable fun n : ℕ ↦ b n * r' ^ n := by
  set p := FormalMultilinearSeries.ofScalars ℝ b with hp
  set S : ℝ → ℝ := fun t ↦ ∑' n : ℕ, b n * t ^ n with hS
  have hrad : ENNReal.ofReal R ≤ p.radius :=
    ofReal_le_radius_of_forall_summable_abs b fun r hr0 hr ↦ by
      simpa only [abs_of_nonneg (hb _)] using hsum r hr0 hr
  have hRpos : 0 < p.radius := (ENNReal.ofReal_pos.2 hR).trans_le hrad
  have hsumS : p.sum = S := by
    funext t
    exact FormalMultilinearSeries.ofScalars_sum_eq _ t
  have hSp : HasFPowerSeriesOnBall S p 0 p.radius := by
    have h := p.hasFPowerSeriesOnBall hRpos
    rwa [hsumS] at h
  -- the power series of `g` at `R`, on a ball of finite radius `ε`
  obtain ⟨q, ρ, hq⟩ := hg
  obtain ⟨ε, hε0, hερ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq.r_pos
  have hε : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hq' : HasFPowerSeriesOnBall g q R ε := hq.mono hε0 hερ.le
  -- the left neighbourhood on which `g = S`
  obtain ⟨l, hl, hlR⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 heq
  rw [Set.mem_Iio] at hl
  -- the new centre `r`, just below `R`
  set m : ℝ := max (max l 0) (R - ε / 4) with hm
  have hmR : m < R := max_lt (max_lt hl hR) (by linarith)
  set r : ℝ := (m + R) / 2 with hr
  have hmr : m < r := by rw [hr]; linarith
  have hrR : r < R := by rw [hr]; linarith
  have hlr : l < r := ((le_max_left l 0).trans (le_max_left _ _)).trans_lt hmr
  have hr0 : 0 < r := ((le_max_right l 0).trans (le_max_left _ _)).trans_lt hmr
  have hεr : R - ε / 4 < r := (le_max_right _ _).trans_lt hmr
  have hrrad : ENNReal.ofReal |r| < p.radius := by
    rw [abs_of_pos hr0]
    exact ((ENNReal.ofReal_lt_ofReal_iff hR).2 hrR).trans_le hrad
  -- the two expansions at `r` coincide
  have hgS : g =ᶠ[𝓝 r] S := by
    filter_upwards [Ioo_mem_nhds hlr hrR] with t ht using hlR ht
  have hy : (‖r - R‖₊ : ℝ≥0∞) < ε := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    linarith
  have hq2 := hq'.changeOrigin hy
  rw [add_sub_cancel] at hq2
  have hrn : (‖r‖₊ : ℝ≥0∞) < p.radius := by
    rwa [← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs]
  have hS2 := hSp.changeOrigin hrn
  rw [zero_add] at hS2
  have hcoe : p.changeOrigin r = q.changeOrigin (r - R) :=
    hS2.hasFPowerSeriesAt.eq_formalMultilinearSeries (hq2.hasFPowerSeriesAt.congr hgS)
  -- hence the expansion at `r` converges at `s = ε / 2`
  set s : ℝ≥0 := ε / 2 with hs
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  have hsval : (s : ℝ) = ε / 2 := by rw [hs]; push_cast; ring
  have hslt : (s : ℝ≥0∞) < (p.changeOrigin r).radius := by
    rw [hcoe]
    refine lt_of_lt_of_le ?_ hq2.r_le
    rw [lt_tsub_iff_right, ← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs, abs_of_neg (by linarith), hsval]
    linarith
  have hnorm := (p.changeOrigin r).summable_norm_mul_pow hslt
  -- the Taylor coefficients at `r`
  set c : ℕ → ℝ := fun k ↦ (p.changeOrigin r k) fun _ ↦ 1 with hc
  have hcsum : ∀ k, HasSum (fun l : ℕ ↦ ((k + l).choose k : ℝ) * b (k + l) * r ^ l) (c k) :=
    fun k ↦ ofScalars_changeOrigin_hasSum b hrrad k
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦ (hcsum k).nonneg fun l ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb _)) (pow_nonneg hr0.le _)
  have hcle : ∀ k, c k ≤ ‖p.changeOrigin r k‖ := fun k ↦ by
    have h := (p.changeOrigin r k).le_opNorm fun _ ↦ (1 : ℝ)
    simp only [norm_one, Finset.prod_const_one, mul_one] at h
    exact (le_abs_self _).trans h
  have hcs : Summable fun k ↦ c k * (s : ℝ) ^ k :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hc0 k) (pow_nonneg hs0 _))
      (fun k ↦ mul_le_mul_of_nonneg_right (hcle k) (pow_nonneg hs0 _)) hnorm
  -- the nonnegative double series
  set F : ℕ × ℕ → ℝ := fun kl ↦
    ((kl.1 + kl.2).choose kl.1 : ℝ) * b (kl.1 + kl.2) * r ^ kl.2 * (s : ℝ) ^ kl.1 with hF
  have hF0 : 0 ≤ F := fun kl ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb _)) (pow_nonneg hr0.le _))
      (pow_nonneg hs0 _)
  have hFs : Summable F := by
    have hk : ∀ k, HasSum (fun l ↦ F (k, l)) (c k * (s : ℝ) ^ k) := fun k ↦ by
      simpa only [hF] using (hcsum k).mul_right ((s : ℝ) ^ k)
    rw [summable_prod_of_nonneg hF0]
    refine ⟨fun k ↦ (hk k).summable, ?_⟩
    have h : (fun k ↦ ∑' l, F (k, l)) = fun k ↦ c k * (s : ℝ) ^ k :=
      funext fun k ↦ (hk k).tsum_eq
    rw [h]
    exact hcs
  have hanti : Summable fun n : ℕ ↦ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, F kl := by
    have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff (f := F)).2 hFs
    refine h.sigma.congr fun n ↦ ?_
    rw [← Finset.tsum_subtype]
    rfl
  refine ⟨s + r, by rw [hsval]; linarith, hanti.congr fun n ↦ ?_⟩
  rw [(Commute.all (s : ℝ) r).add_pow' n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  simp only [hF, hkl, nsmul_eq_mul]
  ring

/-- **Real Pringsheim lemma.** Let `Σ bₙ tⁿ` be a real power series with `bₙ ≥ 0` for all large
`n`, absolutely summable for every `0 ≤ r < R`, where `R > 0`. If some function `g` analytic at
`R` agrees with the sum of the series on a left neighbourhood of `R`, then the series is
absolutely summable at some `r' > R`. -/
theorem real_pringsheim {b : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ |b n| * r ^ n)
    {g : ℝ → ℝ} (hg : AnalyticAt ℝ g R)
    (heq : ∀ᶠ t in 𝓝[<] R, g t = ∑' n : ℕ, b n * t ^ n) :
    ∃ r' : ℝ, R < r' ∧ Summable fun n : ℕ ↦ |b n| * r' ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  -- the tail coefficients and the polynomial head
  set b' : ℕ → ℝ := fun n ↦ if N ≤ n then b n else 0 with hb'
  have hb'0 : ∀ n, 0 ≤ b' n := fun n ↦ by
    by_cases h : N ≤ n
    · simp only [hb', h, ↓reduceIte]
      exact hN n h
    · simp only [hb', h, ↓reduceIte, le_refl]
  have hb'le : ∀ n, b' n ≤ |b n| := fun n ↦ by
    by_cases h : N ≤ n
    · simp only [hb', h, ↓reduceIte]
      exact le_abs_self _
    · simp only [hb', h, ↓reduceIte]
      exact abs_nonneg _
  have hb'tail : ∀ n, b' (n + N) = b (n + N) := fun n ↦ by
    simp only [hb', Nat.le_add_left, ↓reduceIte]
  have hb'head : ∀ n ∈ Finset.range N, b' n = 0 := fun n hn ↦ by
    have : ¬ N ≤ n := not_le.2 (Finset.mem_range.1 hn)
    simp only [hb', this, ↓reduceIte]
  set P : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.range N, b n * t ^ n with hP
  have hsum' : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ b' n * r ^ n :=
    fun r hr0 hr ↦ Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hb'0 n) (pow_nonneg hr0 _))
      (fun n ↦ mul_le_mul_of_nonneg_right (hb'le n) (pow_nonneg hr0 _)) (hsum r hr0 hr)
  have hgP : AnalyticAt ℝ (fun t ↦ g t - P t) R := by
    refine hg.sub (Finset.analyticAt_fun_sum _ fun n _ ↦ ?_)
    exact analyticAt_const.mul (analyticAt_id.pow n)
  have heq' : ∀ᶠ t in 𝓝[<] R, g t - P t = ∑' n : ℕ, b' n * t ^ n := by
    filter_upwards [heq, Ioo_mem_nhdsLT hR] with t ht ht0
    have h1 : Summable fun n : ℕ ↦ b n * t ^ n :=
      (hsum t ht0.1.le ht0.2).of_norm_bounded fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht0.1]
    have h2 := h1.sum_add_tsum_nat_add N
    have h3 := (hsum' t ht0.1.le ht0.2).sum_add_tsum_nat_add N
    rw [Finset.sum_eq_zero fun n hn ↦ by rw [hb'head n hn, zero_mul], zero_add] at h3
    simp only [hb'tail] at h3
    rw [ht, ← h3, ← h2]
    simp only [hP]
    ring
  obtain ⟨r', hr', hs⟩ := real_pringsheim_of_nonneg hR hb'0 hsum' hgP heq'
  refine ⟨r', hr', (summable_nat_add_iff N).1 (((summable_nat_add_iff N).2 hs).congr fun n ↦ ?_)⟩
  rw [hb'tail, abs_of_nonneg (hN _ (Nat.le_add_left _ _))]

/-- **Real Pringsheim lemma, radius form.** If the coefficients of a real power series are
eventually nonnegative and its radius of convergence is a positive real number `R`, then no
function analytic at `R` agrees with the sum of the series on a left neighbourhood of `R`: the
point `R` is a singular point of the sum. -/
theorem real_pringsheim_radius {b : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    (hrad : (FormalMultilinearSeries.ofScalars ℝ b).radius = ENNReal.ofReal R)
    {g : ℝ → ℝ} (hg : AnalyticAt ℝ g R) :
    ¬ ∀ᶠ t in 𝓝[<] R, g t = ∑' n : ℕ, b n * t ^ n := by
  intro heq
  have hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ |b n| * r ^ n :=
    fun r hr0 hr ↦ summable_abs_of_lt_radius b hr0 (by
      rw [hrad]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).2 hr)
  obtain ⟨r', hr', hs⟩ := real_pringsheim hR hb hsum hg heq
  have h := ofReal_le_radius_of_summable_abs b (hR.le.trans hr'.le) hs
  rw [hrad] at h
  exact absurd ((ENNReal.ofReal_le_ofReal_iff hR.le).1 h) (not_le.2 hr')

end Ising3D
