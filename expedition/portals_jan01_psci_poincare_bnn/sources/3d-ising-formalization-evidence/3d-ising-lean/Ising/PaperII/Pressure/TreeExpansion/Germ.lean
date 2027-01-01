import Ising.PaperII.Pressure.TreeExpansion.Height

/-!
# Paper II, stage P2K: convergence near the origin (Corollary `cor:germs`)

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.3
(`appendices/B-integer-reconstruction.tex`, l.299-316): Corollary `cor:germs` (audit B.33) and its
proof (audit B.34).

The analysis is done for a general sequence of polynomials `b_n` with `deg b_n ≤ d n` and
`|[y^k] b_n| ≤ A^n s^{-k}` (`p2K_Tame d A s b`) and the series
`Σ_{n ≥ 1} c_n b_n(y) ξ^n` with `|c_n| ≤ 1` (`p2K_ser c b`; in Lean the sum is over `n ≥ 0` with
`b_{n+1}`, `ξ^{n+1}`). It is used for `B_n` (`d = 2`, `A = 227`, `s = 3/2`, `c_n = 1` or `1/n`), and
for the finite-volume polynomials `B_{V,n}` in `P2KFinite.lean`.

* `p2K_double_analyticOnNhd`: an absolutely convergent double power series is an analytic function
  of two complex variables;
* `p2K_ser_normal`, `p2K_ser_tendstoUniformlyOn`, `p2K_ser_tendstoLocallyUniformlyOn`,
  `p2K_ser_analyticOnNhd`: normal convergence, uniform and locally uniform convergence of the
  partial sums, analyticity on the open bidisc;
* `p2K_ser_tendsto_family`: if tame sequences `b^{(j)}` are eventually equal to `b` at every order,
  the sums converge uniformly on `|ξ| ≤ r < 1/A`, `|y| ≤ s`;
* `p2K_calB`, `p2K_calF`, `p2K_germs`: the generating functions of (eq:Bndef) at complex points and
  Corollary `cor:germs`.
-/

open Filter Topology
open Polynomial (C X)

set_option autoImplicit false

namespace Ising3D

/-! ### Double power series -/

/-- The formal power series on `ℂ × ℂ` of the double power series `Σ_{i,j} a_{ij} ξ^i y^j`: its
term of degree `m` is `Σ_{i+j=m} a_{ij} ξ^i y^j`. -/
noncomputable def p2K_doubleSeries (a : ℕ → ℕ → ℂ) : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ :=
  fun m ↦ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
    a ij.1 ij.2 • (ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).compContinuousLinearMap
      fun i ↦ if i.val < ij.1 then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

/-- The homogeneous part of degree `m` of the double power series. -/
theorem p2K_doubleSeries_apply (a : ℕ → ℕ → ℂ) (m : ℕ) (p : ℂ × ℂ) :
    (p2K_doubleSeries a m fun _ ↦ p) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, a ij.1 ij.2 * (p.1 ^ ij.1 * p.2 ^ ij.2) := by
  rw [p2K_doubleSeries, _root_.sum_apply]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [_root_.smul_apply, smul_eq_mul]
  congr 1
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have h : ∀ i : Fin m, (if i.val < ij.1 then ContinuousLinearMap.fst ℂ ℂ ℂ else
      ContinuousLinearMap.snd ℂ ℂ ℂ) p = if i.val < ij.1 then p.1 else p.2 := by
    intro i
    split_ifs <;> rfl
  simp only [h]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ if i < ij.1 then p.1 else p.2) m, ← hij,
    Finset.prod_range_add]
  congr 1
  · rw [Finset.prod_congr rfl fun i hi ↦ by
      rw [show (if i < ij.1 then p.1 else p.2) = p.1 by simp [Finset.mem_range.mp hi]]]
    simp
  · simp

/-- The norm of the homogeneous part of degree `m` is at most `Σ_{i+j=m} |a_{ij}|`. -/
theorem p2K_doubleSeries_norm_le (a : ℕ → ℕ → ℂ) (m : ℕ) :
    ‖p2K_doubleSeries a m‖ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, ‖a ij.1 ij.2‖ := by
  refine norm_sum_le_of_le _ fun ij _ ↦ ?_
  rw [norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul]
  refine Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  split_ifs
  · exact ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ
  · exact ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ

/-- A double power series with `Σ |a_{ij}| < ∞` is the Taylor series of its sum on the open unit
bidisc. -/
theorem p2K_double_hasFPowerSeries (a : ℕ → ℕ → ℂ)
    (ha : Summable fun q : ℕ × ℕ ↦ ‖a q.1 q.2‖) :
    HasFPowerSeriesOnBall (fun p : ℂ × ℂ ↦ ∑' q : ℕ × ℕ, a q.1 q.2 * (p.1 ^ q.1 * p.2 ^ q.2))
      (p2K_doubleSeries a) 0 1 := by
  refine ⟨?_, zero_lt_one, fun {p} hp ↦ ?_⟩
  · refine (p2K_doubleSeries a).le_radius_of_bound (r := 1) (∑' q : ℕ × ℕ, ‖a q.1 q.2‖)
      fun m ↦ ?_
    rw [NNReal.coe_one, one_pow, mul_one]
    refine (p2K_doubleSeries_norm_le a m).trans ?_
    exact ha.sum_le_tsum _ fun q _ ↦ norm_nonneg _
  · have hp1 : ‖p‖ < 1 := by
      have h := Metric.mem_eball.mp hp
      rw [edist_zero_right] at h
      have h2 : ENNReal.ofReal ‖p‖ < ENNReal.ofReal 1 := by simpa using h
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mp h2
    have h1 : ‖p.1‖ ≤ 1 := (norm_fst_le p).trans hp1.le
    have h2 : ‖p.2‖ ≤ 1 := (norm_snd_le p).trans hp1.le
    have hs : Summable fun q : ℕ × ℕ ↦ a q.1 q.2 * (p.1 ^ q.1 * p.2 ^ q.2) := by
      refine Summable.of_norm_bounded ha fun q ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) h1)).trans
          (pow_le_one₀ (norm_nonneg _) h2))
    have h3 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff
      (f := fun q : ℕ × ℕ ↦ a q.1 q.2 * (p.1 ^ q.1 * p.2 ^ q.2))).mpr hs.hasSum
    have h4 := h3.sigma fun m ↦ hasSum_fintype _
    rw [zero_add]
    convert h4 using 2 with m
    rw [p2K_doubleSeries_apply]
    exact (Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal m)
      fun ij ↦ a ij.1 ij.2 * (p.1 ^ ij.1 * p.2 ^ ij.2)).symm
/-- **An absolutely convergent double power series is analytic in two variables**: if
`Σ |a_{ij}| r^i s^j < ∞`, then `(ξ, y) ↦ Σ a_{ij} ξ^i y^j` is analytic on the open bidisc
`|ξ| < r`, `|y| < s`. -/
theorem p2K_double_analyticOnNhd (a : ℕ → ℕ → ℂ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (ha : Summable fun q : ℕ × ℕ ↦ ‖a q.1 q.2‖ * (r ^ q.1 * s ^ q.2)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ ∑' q : ℕ × ℕ, a q.1 q.2 * (p.1 ^ q.1 * p.2 ^ q.2))
      {p | ‖p.1‖ < r ∧ ‖p.2‖ < s} := by
  set a' : ℕ → ℕ → ℂ := fun i j ↦ a i j * ((r : ℂ) ^ i * (s : ℂ) ^ j) with ha'
  have h1 : Summable fun q : ℕ × ℕ ↦ ‖a' q.1 q.2‖ := by
    refine ha.congr fun q ↦ ?_
    rw [ha', norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le]
  have h2 := (p2K_double_hasFPowerSeries a' h1).analyticOnNhd
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  intro p hp
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (p.1 * (r : ℂ)⁻¹, p.2 * (s : ℂ)⁻¹)) p :=
    (analyticAt_fst.mul analyticAt_const).prod (analyticAt_snd.mul analyticAt_const)
  have hmem : (p.1 * (r : ℂ)⁻¹, p.2 * (s : ℂ)⁻¹) ∈ Metric.eball (0 : ℂ × ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff, Prod.norm_mk, max_lt_iff,
      norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_lt_one hr, div_lt_one hs]
    exact hp
  refine ((h2 _ hmem).comp_of_eq h3 rfl).congr (Eventually.of_forall fun q ↦ ?_)
  refine tsum_congr fun ij ↦ ?_
  simp only [ha', mul_pow, inv_pow]
  field_simp

/-! ### Tame sequences of polynomials -/

/-- A sequence of polynomials `b_n` with `deg b_n ≤ d n` and `|[y^k] b_n| ≤ A^n s^{-k}`. -/
def p2K_Tame (d : ℕ) (A s : ℝ) (b : ℕ → Polynomial ℂ) : Prop :=
  ∀ n, (b n).natDegree ≤ d * n ∧ ∀ k, ‖(b n).coeff k‖ ≤ A ^ n * (s⁻¹) ^ k

/-- The term of order `n + 1` of the series `Σ_{n ≥ 1} c_n b_n(y) ξ^n`, at `p = (ξ, y)`. -/
noncomputable def p2K_term (c : ℕ → ℂ) (b : ℕ → Polynomial ℂ) (n : ℕ) (p : ℂ × ℂ) : ℂ :=
  c n * (b (n + 1)).eval p.2 * p.1 ^ (n + 1)

/-- The sum `Σ_{n ≥ 1} c_n b_n(y) ξ^n` at `p = (ξ, y)`; the coefficient `c_n` is indexed by
`n - 1`. -/
noncomputable def p2K_ser (c : ℕ → ℂ) (b : ℕ → Polynomial ℂ) (p : ℂ × ℂ) : ℂ :=
  ∑' n : ℕ, p2K_term c b n p

/-- The majorant `(d n + 1) (A r)^n` of the term of order `n ≥ 1` (written with `n + 1`). -/
noncomputable def p2K_maj (d : ℕ) (A r : ℝ) (n : ℕ) : ℝ :=
  ((d * (n + 1) : ℕ) + 1) * (A * r) ^ (n + 1)

/-- The majorant is summable for `0 ≤ A r < 1`. -/
theorem p2K_maj_summable (d : ℕ) (A r : ℝ) (h0 : 0 ≤ A * r) (h1 : A * r < 1) :
    Summable (p2K_maj d A r) := by
  have hn : ‖A * r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left (d : ℝ)
  have h3 := h2.add (summable_geometric_of_norm_lt_one hn)
  refine ((summable_nat_add_iff 1).2 h3).congr fun n ↦ ?_
  rw [p2K_maj]
  push_cast
  ring

/-- The majorant is nonnegative. -/
theorem p2K_maj_nonneg (d : ℕ) (A r : ℝ) (h0 : 0 ≤ A * r) (n : ℕ) : 0 ≤ p2K_maj d A r n := by
  unfold p2K_maj
  positivity

/-- **The monomials of one term** (App. B l.312-315, audit B.34): for `|ξ| ≤ r`, `|y| ≤ s` the sum
of the absolute values of the monomials of `b_n(y) ξ^n`, and hence `|c_n b_n(y) ξ^n|`, is at most
`(d n + 1) (A r)^n`, if `|c_n| ≤ 1`. -/
theorem p2K_term_bound (d : ℕ) (A s r : ℝ) (hs : 0 < s) (hA : 0 ≤ A)
    (b : ℕ → Polynomial ℂ) (hb : p2K_Tame d A s b) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (n : ℕ)
    (p : ℂ × ℂ) (hp1 : ‖p.1‖ ≤ r) (hp2 : ‖p.2‖ ≤ s) :
    ∑ k ∈ Finset.range (d * (n + 1) + 1), ‖(b (n + 1)).coeff k * p.2 ^ k * p.1 ^ (n + 1)‖ ≤
        p2K_maj d A r n ∧
      ‖p2K_term c b n p‖ ≤ p2K_maj d A r n := by
  have h1 := p2K_monomials_le (b (n + 1)) (d * (n + 1)) (A ^ (n + 1)) s hs (hb (n + 1)).2 p.2
  rw [max_eq_left ((div_le_one hs).mpr hp2), one_pow, mul_one] at h1
  have h2 : ∑ k ∈ Finset.range (d * (n + 1) + 1),
      ‖(b (n + 1)).coeff k * p.2 ^ k * p.1 ^ (n + 1)‖ ≤ p2K_maj d A r n := by
    simp only [norm_mul _ (p.1 ^ (n + 1))]
    rw [← Finset.sum_mul, norm_pow, p2K_maj, mul_pow, ← mul_assoc]
    gcongr
  refine ⟨h2, le_trans ?_ h2⟩
  rw [p2K_term, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hb (n + 1)).1), mul_assoc,
    norm_mul, Finset.sum_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc n)).trans (norm_sum_le _ _)

/-- **Normal convergence**: for `|ξ| ≤ r`, `|y| ≤ s`, `A r < 1`, the terms are bounded by a
summable sequence independent of the point. -/
theorem p2K_ser_normal (d : ℕ) (A s r : ℝ) (hs : 0 < s) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hAr : A * r < 1) (b : ℕ → Polynomial ℂ) (hb : p2K_Tame d A s b) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (n : ℕ) (p : ℂ × ℂ), ‖p.1‖ ≤ r → ‖p.2‖ ≤ s →
      ‖p2K_term c b n p‖ ≤ u n ∧
        ∑ k ∈ Finset.range (d * (n + 1) + 1), ‖(b (n + 1)).coeff k * p.2 ^ k * p.1 ^ (n + 1)‖ ≤
          u n :=
  ⟨p2K_maj d A r, p2K_maj_summable d A r (mul_nonneg hA hr) hAr, fun n p hp1 hp2 ↦
    (p2K_term_bound d A s r hs hA b hb c hc n p hp1 hp2).symm⟩

/-- The partial sums converge uniformly on `|ξ| ≤ r`, `|y| ≤ s`, if `A r < 1`. -/
theorem p2K_ser_tendstoUniformlyOn (d : ℕ) (A s r : ℝ) (hs : 0 < s) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hAr : A * r < 1) (b : ℕ → Polynomial ℂ) (hb : p2K_Tame d A s b) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) :
    TendstoUniformlyOn (fun N p ↦ ∑ n ∈ Finset.range N, p2K_term c b n p) (p2K_ser c b) atTop
      {p | ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ s} :=
  tendstoUniformlyOn_tsum_nat (p2K_maj_summable d A r (mul_nonneg hA hr) hAr) fun n p hp ↦
    (p2K_term_bound d A s r hs hA b hb c hc n p hp.1 hp.2).2

/-- Uniform convergence on all the sets `|ξ| ≤ r`, `|y| ≤ s` with `A r < 1` is locally uniform
convergence on `|ξ| < 1/A`, `|y| ≤ s`. -/
theorem p2K_locally_of_uniform (A s : ℝ) (hA : 0 < A) (F : ℕ → ℂ × ℂ → ℂ) (f : ℂ × ℂ → ℂ)
    (h : ∀ r : ℝ, 0 ≤ r → A * r < 1 →
      TendstoUniformlyOn F f atTop {p | ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ s}) :
    TendstoLocallyUniformlyOn F f atTop {p | ‖p.1‖ < 1 / A ∧ ‖p.2‖ ≤ s} := by
  intro u hu p hp
  obtain ⟨r, hr1, hr2⟩ := exists_between hp.1
  have hAr : A * r < 1 := by rwa [lt_div_iff₀ hA, mul_comm] at hr2
  refine ⟨{p | ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ s}, ?_, h r ((norm_nonneg _).trans hr1.le) hAr u hu⟩
  have h1 : {q : ℂ × ℂ | ‖q.1‖ < r} ∈ 𝓝 p :=
    (isOpen_lt continuous_fst.norm continuous_const).mem_nhds hr1
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q hq1 hq2
  exact ⟨le_of_lt hq1, hq2.2⟩

/-- **Locally uniform convergence** of the partial sums on `|ξ| < 1/A`, `|y| ≤ s`. -/
theorem p2K_ser_tendstoLocallyUniformlyOn (d : ℕ) (A s : ℝ) (hs : 0 < s) (hA : 0 < A)
    (b : ℕ → Polynomial ℂ) (hb : p2K_Tame d A s b) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    TendstoLocallyUniformlyOn (fun N p ↦ ∑ n ∈ Finset.range N, p2K_term c b n p) (p2K_ser c b)
      atTop {p | ‖p.1‖ < 1 / A ∧ ‖p.2‖ ≤ s} :=
  p2K_locally_of_uniform A s hA _ _ fun r hr hAr ↦
    p2K_ser_tendstoUniformlyOn d A s r hs hA.le hr hAr b hb c hc

/-- **Analyticity** of the sum in the two variables on the open bidisc `|ξ| < 1/A`, `|y| < s`: the
double series of its monomials converges absolutely there. -/
theorem p2K_ser_analyticOnNhd (d : ℕ) (A s : ℝ) (hs : 0 < s) (hA : 0 < A)
    (b : ℕ → Polynomial ℂ) (hb : p2K_Tame d A s b) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    AnalyticOnNhd ℂ (p2K_ser c b) {p | ‖p.1‖ < 1 / A ∧ ‖p.2‖ < s} := by
  set a : ℕ → ℕ → ℂ := fun n k ↦ c n * (b (n + 1)).coeff k with ha
  have hzero : ∀ n k, k ∉ Finset.range (d * (n + 1) + 1) → a n k = 0 := by
    intro n k hk
    rw [ha]
    simp only
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    have := (hb (n + 1)).1
    rw [Finset.mem_range] at hk
    omega
  have hsum : ∀ r : ℝ, 0 < r → A * r < 1 →
      Summable fun q : ℕ × ℕ ↦ ‖a q.1 q.2‖ * (r ^ q.1 * s ^ q.2) := by
    intro r hr hAr
    have hfin : ∀ n, ∀ k ∉ Finset.range (d * (n + 1) + 1), ‖a n k‖ * (r ^ n * s ^ k) = 0 := by
      intro n k hk
      rw [hzero n k hk, norm_zero, zero_mul]
    rw [summable_prod_of_nonneg fun q ↦ by positivity]
    refine ⟨fun n ↦ summable_of_ne_finset_zero (hfin n), ?_⟩
    refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun k ↦ by positivity) (fun n ↦ ?_)
      ((p2K_maj_summable d A r (by positivity) hAr).mul_left r⁻¹)
    simp only
    rw [tsum_eq_sum (hfin n)]
    have h1 := (p2K_term_bound d A s r hs hA.le b hb c hc n ((r : ℂ), (s : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le])
      (by rw [Complex.norm_real, Real.norm_of_nonneg hs.le])).1
    rw [← div_eq_inv_mul, le_div_iff₀ hr, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) h1
    rw [ha, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le]
    calc ‖c n‖ * ‖(b (n + 1)).coeff k‖ * (r ^ n * s ^ k) * r
        = ‖c n‖ * (‖(b (n + 1)).coeff k‖ * s ^ k * r ^ (n + 1)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (hc n)
  intro p hp
  obtain ⟨r, hr1, hr2⟩ := exists_between hp.1
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr1
  have hAr : A * r < 1 := by rwa [lt_div_iff₀ hA, mul_comm] at hr2
  have h1 := p2K_double_analyticOnNhd a r s hr0 hs (hsum r hr0 hAr) p ⟨hr1, hp.2⟩
  refine (analyticAt_fst.mul h1).congr ?_
  have hopen : IsOpen {q : ℂ × ℂ | ‖q.1‖ < r ∧ ‖q.2‖ < s} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  filter_upwards [hopen.mem_nhds ⟨hr1, hp.2⟩] with q hq
  have hqs : Summable fun ij : ℕ × ℕ ↦ a ij.1 ij.2 * (q.1 ^ ij.1 * q.2 ^ ij.2) := by
    refine Summable.of_norm_bounded (hsum r hr0 hAr) fun ij ↦ ?_
    rw [norm_mul, norm_mul (q.1 ^ ij.1), norm_pow, norm_pow]
    have h3 := hq.1.le
    have h4 := hq.2.le
    gcongr
  simp only [Pi.mul_apply]
  rw [hqs.tsum_prod' fun n ↦ summable_of_ne_finset_zero
    (s := Finset.range (d * (n + 1) + 1)) fun k hk ↦ by simp only [hzero n k hk, zero_mul],
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (d * (n + 1) + 1)) fun k hk ↦ by
    simp only [hzero n k hk, zero_mul], p2K_term,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hb (n + 1)).1), Finset.mul_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [ha]
  ring

/-- **Stabilisation at every order implies uniform convergence** on `|ξ| ≤ r`, `|y| ≤ s`,
`A r < 1`: if the sequences `b^{(j)}` are eventually tame with the same constants, and for every
`n` the polynomial `b^{(j)}_n` equals `b_n` for all large `j`, then the sums converge uniformly. -/
theorem p2K_ser_tendsto_family (d : ℕ) (A s r : ℝ) (hs : 0 < s) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hAr : A * r < 1) (bj : ℕ → ℕ → Polynomial ℂ) (b : ℕ → Polynomial ℂ)
    (hbj : ∀ᶠ j in atTop, p2K_Tame d A s (bj j)) (hb : p2K_Tame d A s b)
    (hst : ∀ n, 1 ≤ n → ∀ᶠ j in atTop, bj j n = b n) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    TendstoUniformlyOn (fun j ↦ p2K_ser c (bj j)) (p2K_ser c b) atTop
      {p | ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ s} := by
  classical
  have hmaj := p2K_maj_summable d A r (mul_nonneg hA hr) hAr
  have hmaj0 := p2K_maj_nonneg d A r (mul_nonneg hA hr)
  set g : ℕ → ℕ → ℝ := fun j n ↦ if bj j (n + 1) = b (n + 1) then 0 else 2 * p2K_maj d A r n
    with hg
  have hg0 : ∀ j n, 0 ≤ g j n := by
    intro j n
    simp only [hg]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg zero_le_two (hmaj0 n)
  have hgle : ∀ j n, g j n ≤ 2 * p2K_maj d A r n := by
    intro j n
    simp only [hg]
    split_ifs
    · exact mul_nonneg zero_le_two (hmaj0 n)
    · exact le_rfl
  have hlim : Tendsto (fun j ↦ ∑' n, g j n) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := g) (g := fun _ ↦ (0 : ℝ))
      (bound := fun n ↦ 2 * p2K_maj d A r n) (𝓕 := atTop) (hmaj.mul_left 2) (fun n ↦ ?_)
      (Eventually.of_forall fun j n ↦ by
        rw [Real.norm_of_nonneg (hg0 j n)]
        exact hgle j n)
    · simpa using h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hst (n + 1) (by omega)] with j hj
      simp only [hg, hj, ↓reduceIte]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hbj, hlim.eventually (gt_mem_nhds hε)] with j hj hjε p hp
  refine lt_of_le_of_lt ?_ hjε
  have hb1 := fun n ↦ (p2K_term_bound d A s r hs hA b hb c hc n p hp.1 hp.2).2
  have hb2 := fun n ↦ (p2K_term_bound d A s r hs hA (bj j) hj c hc n p hp.1 hp.2).2
  have hs1 : Summable fun n ↦ p2K_term c b n p := Summable.of_norm_bounded hmaj hb1
  have hs2 : Summable fun n ↦ p2K_term c (bj j) n p := Summable.of_norm_bounded hmaj hb2
  have hgs : Summable (g j) :=
    Summable.of_nonneg_of_le (hg0 j) (hgle j) (hmaj.mul_left 2)
  rw [dist_eq_norm, p2K_ser, p2K_ser, ← hs1.tsum_sub hs2]
  refine tsum_of_norm_bounded hgs.hasSum fun n ↦ ?_
  by_cases h : bj j (n + 1) = b (n + 1)
  · simp only [hg, h, p2K_term, sub_self, norm_zero, ↓reduceIte, le_refl]
  · simp only [hg, h, ↓reduceIte]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hb1 n
    have h2 := hb2 n
    linarith

/-! ### The generating functions `𝓑` and `𝓕` -/

/-- The sequence of the polynomials `B_n` over `ℂ`. -/
noncomputable def p2K_Bpoly (n : ℕ) : Polynomial ℂ := (exAE_B n).map (Int.castRingHom ℂ)

/-- `B_n` is tame with `d = 2`, `A = 227`, `s = 3/2` (Theorem `thm:height`). -/
theorem p2K_Bpoly_tame : p2K_Tame 2 227 (3 / 2) p2K_Bpoly := fun n ↦
  ⟨Polynomial.natDegree_map_le.trans (p2K_B_natDegree n), p2K_B_coeff_complex n⟩

/-- `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n` of (eq:Bndef) at complex points (the value of the `tsum`). -/
noncomputable def p2K_calB (ξ y : ℂ) : ℂ :=
  ∑' n : ℕ, Polynomial.aeval y (exAE_B (n + 1)) * ξ ^ (n + 1)

/-- `𝓕(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n/n` of (eq:Bndef) at complex points (the value of the
`tsum`). -/
noncomputable def p2K_calF (ξ y : ℂ) : ℂ :=
  ∑' n : ℕ, Polynomial.aeval y (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℂ) * ξ ^ (n + 1)

/-- The term of `𝓑`. -/
theorem p2K_term_one (n : ℕ) (p : ℂ × ℂ) : p2K_term (fun _ ↦ 1) p2K_Bpoly n p =
    Polynomial.aeval p.2 (exAE_B (n + 1)) * p.1 ^ (n + 1) := by
  rw [p2K_term, p2K_Bpoly, p2K_B_map_eval, one_mul]

/-- The term of `𝓕`. -/
theorem p2K_term_inv (n : ℕ) (p : ℂ × ℂ) :
    p2K_term (fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹) p2K_Bpoly n p =
      Polynomial.aeval p.2 (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℂ) * p.1 ^ (n + 1) := by
  rw [p2K_term, p2K_Bpoly, p2K_B_map_eval, div_eq_inv_mul]

/-- `𝓑` as a series of a tame sequence. -/
theorem p2K_calB_eq (p : ℂ × ℂ) : p2K_calB p.1 p.2 = p2K_ser (fun _ ↦ 1) p2K_Bpoly p :=
  tsum_congr fun n ↦ (p2K_term_one n p).symm

/-- `𝓕` as a series of a tame sequence. -/
theorem p2K_calF_eq (p : ℂ × ℂ) :
    p2K_calF p.1 p.2 = p2K_ser (fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹) p2K_Bpoly p :=
  tsum_congr fun n ↦ (p2K_term_inv n p).symm

/-- `|1/n| ≤ 1` for `n ≥ 1`. -/
theorem p2K_inv_le_one (n : ℕ) : ‖((n + 1 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_natCast]
  exact Nat.cast_inv_le_one _

/-- **Corollary `cor:germs`, normal convergence** (App. B l.305-315, audit B.33, B.34). For every
`r < 1/227` there is one summable sequence `u` which bounds, for all `|ξ| ≤ r` and `|y| ≤ 3/2`, the
terms of order `n` of both generating functions and the sum of the absolute values of all the
monomials `a_{n,k} y^k ξ^n` of that order. In particular both series converge normally in a
neighbourhood of `(ξ, y) = (0, 0)`. -/
theorem p2K_germs_normal (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1 / 227) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (n : ℕ) (ξ y : ℂ), ‖ξ‖ ≤ r → ‖y‖ ≤ 3 / 2 →
      ‖Polynomial.aeval y (exAE_B (n + 1)) * ξ ^ (n + 1)‖ ≤ u n ∧
      ‖Polynomial.aeval y (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℂ) * ξ ^ (n + 1)‖ ≤ u n ∧
      ∑ k ∈ Finset.range (2 * (n + 1) + 1),
        ‖((exAE_B (n + 1)).coeff k : ℂ) * y ^ k * ξ ^ (n + 1)‖ ≤ u n := by
  have hAr : 227 * r < 1 := by linarith
  refine ⟨p2K_maj 2 227 r, p2K_maj_summable 2 227 r (by positivity) hAr, fun n ξ y hξ hy ↦ ?_⟩
  have h1 := p2K_term_bound 2 227 (3 / 2) r (by norm_num) (by norm_num) _ p2K_Bpoly_tame
    (fun _ ↦ 1) (fun _ ↦ by rw [norm_one]) n (ξ, y) hξ hy
  have h2 := p2K_term_bound 2 227 (3 / 2) r (by norm_num) (by norm_num) _ p2K_Bpoly_tame
    _ p2K_inv_le_one n (ξ, y) hξ hy
  refine ⟨?_, ?_, ?_⟩
  · have h := h1.2
    rwa [p2K_term_one] at h
  · have h := h2.2
    rwa [p2K_term_inv] at h
  · simpa [p2K_Bpoly, Polynomial.coeff_map] using h1.1

/-- **Corollary `cor:germs`, locally uniform convergence** (App. B l.305-315, audit B.33). The
partial sums of `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n` and of `𝓕(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n/n`
converge locally uniformly on `|ξ| < 1/227`, `|y| ≤ 3/2` to their sums, and the sums are analytic
functions of the two complex variables on the open bidisc `|ξ| < 1/227`, `|y| < 3/2`. -/
theorem p2K_germs :
    (TendstoLocallyUniformlyOn
        (fun (N : ℕ) (p : ℂ × ℂ) ↦ ∑ n ∈ Finset.range N,
          Polynomial.aeval p.2 (exAE_B (n + 1)) * p.1 ^ (n + 1))
        (fun p ↦ p2K_calB p.1 p.2) atTop {p | ‖p.1‖ < 1 / 227 ∧ ‖p.2‖ ≤ 3 / 2} ∧
      TendstoLocallyUniformlyOn
        (fun (N : ℕ) (p : ℂ × ℂ) ↦ ∑ n ∈ Finset.range N,
          Polynomial.aeval p.2 (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℂ) * p.1 ^ (n + 1))
        (fun p ↦ p2K_calF p.1 p.2) atTop {p | ‖p.1‖ < 1 / 227 ∧ ‖p.2‖ ≤ 3 / 2}) ∧
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ p2K_calB p.1 p.2) {p | ‖p.1‖ < 1 / 227 ∧ ‖p.2‖ < 3 / 2} ∧
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ p2K_calF p.1 p.2) {p | ‖p.1‖ < 1 / 227 ∧ ‖p.2‖ < 3 / 2} := by
  have hB : (fun p : ℂ × ℂ ↦ p2K_calB p.1 p.2) = p2K_ser (fun _ ↦ 1) p2K_Bpoly :=
    funext p2K_calB_eq
  have hF : (fun p : ℂ × ℂ ↦ p2K_calF p.1 p.2) =
      p2K_ser (fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹) p2K_Bpoly := funext p2K_calF_eq
  rw [hB, hF]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have h := p2K_ser_tendstoLocallyUniformlyOn 2 227 (3 / 2) (by norm_num) (by norm_num) _
      p2K_Bpoly_tame (fun _ ↦ 1) fun _ ↦ by rw [norm_one]
    simpa only [p2K_term_one] using h
  · have h := p2K_ser_tendstoLocallyUniformlyOn 2 227 (3 / 2) (by norm_num) (by norm_num) _
      p2K_Bpoly_tame _ p2K_inv_le_one
    simpa only [p2K_term_inv] using h
  · exact p2K_ser_analyticOnNhd 2 227 (3 / 2) (by norm_num) (by norm_num) _ p2K_Bpoly_tame _
      fun _ ↦ by rw [norm_one]
  · exact p2K_ser_analyticOnNhd 2 227 (3 / 2) (by norm_num) (by norm_num) _ p2K_Bpoly_tame _
      p2K_inv_le_one

/-- **Corollary `cor:germs` as a whole** (App. B l.305-309, audit B.33): the two generating
functions `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n` and `𝓕(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n/n` converge normally
in a neighbourhood of `(ξ, y) = (0, 0)` (the terms are bounded there by the terms of one convergent
series of numbers), and locally uniformly for `|ξ| < 1/227`, `|y| ≤ 3/2`. -/
theorem p2K_cor_germs :
    (∃ U ∈ 𝓝 ((0 : ℂ), (0 : ℂ)), ∃ u : ℕ → ℝ, Summable u ∧ ∀ (n : ℕ), ∀ p ∈ U,
      ‖Polynomial.aeval p.2 (exAE_B (n + 1)) * p.1 ^ (n + 1)‖ ≤ u n ∧
      ‖Polynomial.aeval p.2 (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℂ) * p.1 ^ (n + 1)‖ ≤ u n) ∧
    TendstoLocallyUniformlyOn
      (fun (N : ℕ) (p : ℂ × ℂ) ↦ ∑ n ∈ Finset.range N,
        Polynomial.aeval p.2 (exAE_B (n + 1)) * p.1 ^ (n + 1))
      (fun p ↦ p2K_calB p.1 p.2) atTop {p | ‖p.1‖ < 1 / 227 ∧ ‖p.2‖ ≤ 3 / 2} ∧
    TendstoLocallyUniformlyOn
      (fun (N : ℕ) (p : ℂ × ℂ) ↦ ∑ n ∈ Finset.range N,
        Polynomial.aeval p.2 (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℂ) * p.1 ^ (n + 1))
      (fun p ↦ p2K_calF p.1 p.2) atTop {p | ‖p.1‖ < 1 / 227 ∧ ‖p.2‖ ≤ 3 / 2} := by
  refine ⟨?_, p2K_germs.1⟩
  obtain ⟨u, hu, h⟩ := p2K_germs_normal (1 / 228) (by norm_num) (by norm_num)
  refine ⟨{p | ‖p.1‖ < 1 / 228 ∧ ‖p.2‖ < 3 / 2}, ?_, u, hu, fun n p hp ↦
    ⟨(h n p.1 p.2 hp.1.le hp.2.le).1, (h n p.1 p.2 hp.1.le hp.2.le).2.1⟩⟩
  have hopen : IsOpen {p : ℂ × ℂ | ‖p.1‖ < 1 / 228 ∧ ‖p.2‖ < 3 / 2} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  exact hopen.mem_nhds ⟨by norm_num, by norm_num⟩

end Ising3D
