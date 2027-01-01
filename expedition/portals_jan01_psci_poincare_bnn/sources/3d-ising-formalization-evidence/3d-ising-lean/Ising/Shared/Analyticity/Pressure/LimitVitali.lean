import Ising.Shared.Foundations.Prelude

/-!
# Stage H, analytic core: a Vitali-type limit theorem on a disc

Mathlib has neither Montel's nor Vitali's theorem. This file proves the special case needed
for the thermodynamic limit of the pressure, by hand:

* `ottLimit_exists_subseq_tendsto` (Montel on a disc, pointwise form): a sequence of functions
  holomorphic on the disc `|z| < ε` and bounded there by one constant `M` has a subsequence
  converging pointwise on the disc to the sum of a power series `Σ a_k z^k` with
  `|a_k| ε^k ≤ M`. Proof: Cauchy's estimates put the Taylor coefficient sequences into the
  compact product `Π_k closedBall 0 (M ε^{-k})` (Tychonoff), a subsequence converges
  coefficientwise, and Tannery's theorem passes to the limit under the sum.
* `ottLimit_exists_real_coeff`: if moreover the REAL PARTS of the values on the real diameter
  converge to `φ h`, then `φ h = Σ (Re a_k) h^k` on `(-ε, ε)`.
* `ottLimit_analyticAt_of_tendsto_re`: hence a real function `F` with
  `Re g_n(h) → F (x₀ + h)` for real `|h| < ε` is real-analytic at `x₀`.

No physics here; the file only depends on Mathlib.
-/

open Filter Topology

namespace Ising3D

/-- The `k`-th Taylor coefficient at `0` of a function `f : ℂ → ℂ`, that is `f^{(k)}(0) / k!`. -/
noncomputable def ottLimitTaylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0

/-- A function holomorphic on the open disc `|z| < ε` is the sum of its Taylor series there. -/
theorem ottLimit_hasSum_taylorCoeff {f : ℂ → ℂ} {ε : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ε)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) ε) :
    HasSum (fun k ↦ ottLimitTaylorCoeff f k * z ^ k) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  convert h using 2 with k
  simp only [ottLimitTaylorCoeff, sub_zero, smul_eq_mul]
  ring

/-- Cauchy's estimate, in the sharp form on the open disc: if `f` is holomorphic on `|z| < ε` and
bounded there by `M`, then `|f^{(k)}(0) / k!| · ε^k ≤ M`. -/
theorem ottLimit_norm_taylorCoeff_mul_pow_le {f : ℂ → ℂ} {ε M : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ε))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖f z‖ ≤ M) (k : ℕ) :
    ‖ottLimitTaylorCoeff f k‖ * ε ^ k ≤ M := by
  have hr : ∀ r ∈ Set.Ioo 0 ε, ‖ottLimitTaylorCoeff f k‖ * r ^ k ≤ M := by
    intro r hr
    have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 ε :=
      Metric.closedBall_subset_ball hr.2
    have hd : DiffContOnCl ℂ f (Metric.ball 0 r) := hf.diffContOnCl_ball hsub
    have hC : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ M := fun z hz ↦
      hM z (hsub (Metric.sphere_subset_closedBall hz))
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr.1 hd hC
    have hk : (0 : ℝ) < k.factorial := by positivity
    have hrk : (0 : ℝ) < r ^ k := pow_pos hr.1 k
    rw [le_div_iff₀ hrk] at hc
    rw [ottLimitTaylorCoeff, norm_mul, norm_inv, Complex.norm_natCast]
    calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖ * r ^ k
        = (k.factorial : ℝ)⁻¹ * (‖iteratedDeriv k f 0‖ * r ^ k) := by ring
      _ ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * M) :=
        mul_le_mul_of_nonneg_left hc (inv_nonneg.2 hk.le)
      _ = M := by field_simp
  have hcont : Tendsto (fun r : ℝ ↦ ‖ottLimitTaylorCoeff f k‖ * r ^ k) (𝓝[<] ε)
      (𝓝 (‖ottLimitTaylorCoeff f k‖ * ε ^ k)) :=
    ((continuous_const.mul (continuous_pow k)).tendsto ε).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT hε] with r hr' using hr r hr'

/-- **Montel on a disc, pointwise form.** A sequence of functions holomorphic on the open disc
`|z| < ε` and bounded there by one constant `M` has a subsequence which converges at every point
of the disc; the limit is the sum of a power series `Σ a_k z^k` with `|a_k| · ε^k ≤ M`. -/
theorem ottLimit_exists_subseq_tendsto {ε M : ℝ} (hε : 0 < ε) (g : ℕ → ℂ → ℂ)
    (hdiff : ∀ n, DifferentiableOn ℂ (g n) (Metric.ball 0 ε))
    (hbound : ∀ n, ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖g n z‖ ≤ M) :
    ∃ (a : ℕ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ k, ‖a k‖ * ε ^ k ≤ M) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε, Summable (fun k ↦ a k * z ^ k) ∧
        Tendsto (fun n ↦ g (φ n) z) atTop (𝓝 (∑' k, a k * z ^ k)) := by
  set c : ℕ → ℕ → ℂ := fun n k ↦ ottLimitTaylorCoeff (g n) k with hcdef
  have hc : ∀ n k, ‖c n k‖ * ε ^ k ≤ M := fun n k ↦
    ottLimit_norm_taylorCoeff_mul_pow_le hε (hdiff n) (hbound n) k
  -- Tychonoff: the coefficient sequences live in a compact product of discs
  set S : Set (ℕ → ℂ) := Set.pi Set.univ fun k ↦ Metric.closedBall (0 : ℂ) (M / ε ^ k) with hS
  have hScomp : IsCompact S := isCompact_univ_pi fun k ↦ isCompact_closedBall 0 _
  have hmemS : ∀ b : ℕ → ℂ, b ∈ S ↔ ∀ k, ‖b k‖ * ε ^ k ≤ M := by
    intro b
    simp only [hS, Set.mem_univ_pi, mem_closedBall_zero_iff]
    exact forall_congr' fun k ↦ (le_div_iff₀ (pow_pos hε k))
  obtain ⟨a, haS, φ, hφ, hlim⟩ := hScomp.tendsto_subseq fun n ↦ (hmemS (c n)).2 (hc n)
  have ha : ∀ k, ‖a k‖ * ε ^ k ≤ M := (hmemS a).1 haS
  have hlimk : ∀ k, Tendsto (fun n ↦ c (φ n) k) atTop (𝓝 (a k)) := fun k ↦
    tendsto_pi_nhds.1 hlim k
  refine ⟨a, φ, hφ, ha, fun z hz ↦ ?_⟩
  have hz' : ‖z‖ < ε := by simpa using hz
  set θ : ℝ := ‖z‖ / ε with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (norm_nonneg z) hε.le
  have hθ1 : θ < 1 := (div_lt_one hε).2 hz'
  have hsumb : Summable fun k : ℕ ↦ M * θ ^ k :=
    (summable_geometric_of_lt_one hθ0 hθ1).mul_left M
  -- the domination shared by all coefficient sequences in `S`
  have key : ∀ b : ℕ → ℂ, (∀ k, ‖b k‖ * ε ^ k ≤ M) → ∀ k, ‖b k * z ^ k‖ ≤ M * θ ^ k := by
    intro b hb k
    have hεk : (0 : ℝ) < ε ^ k := pow_pos hε k
    rw [norm_mul, norm_pow, hθ, div_pow]
    calc ‖b k‖ * ‖z‖ ^ k = ‖b k‖ * ε ^ k * (‖z‖ ^ k / ε ^ k) := by field_simp
      _ ≤ M * (‖z‖ ^ k / ε ^ k) :=
        mul_le_mul_of_nonneg_right (hb k) (div_nonneg (pow_nonneg (norm_nonneg z) k) hεk.le)
  refine ⟨Summable.of_norm_bounded hsumb (key a ha), ?_⟩
  -- Tannery
  have hT := tendsto_tsum_of_dominated_convergence (f := fun n k ↦ c (φ n) k * z ^ k)
    (g := fun k ↦ a k * z ^ k) hsumb (fun k ↦ (hlimk k).mul_const (z ^ k))
    (Eventually.of_forall fun n ↦ key (c (φ n)) (hc (φ n)))
  refine hT.congr fun n ↦ ?_
  exact (ottLimit_hasSum_taylorCoeff (hdiff (φ n)) hz).tsum_eq

/-- **Vitali on a disc, real form.** Let `g n` be holomorphic on `|z| < ε` and bounded there by
`M` for all large `n`, and suppose that for every real `|h| < ε` the real parts `Re (g n h)`
converge to `φ h`. Then `φ h = Σ a_k h^k` on `(-ε, ε)` for real coefficients with
`|a_k| · ε^k ≤ M`. -/
theorem ottLimit_exists_real_coeff {φ : ℝ → ℝ} {ε M : ℝ} (hε : 0 < ε) (g : ℕ → ℂ → ℂ)
    (hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) (Metric.ball 0 ε))
    (hbound : ∀ᶠ n in atTop, ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖g n z‖ ≤ M)
    (hlim : ∀ h : ℝ, |h| < ε → Tendsto (fun n ↦ (g n (h : ℂ)).re) atTop (𝓝 (φ h))) :
    ∃ a : ℕ → ℝ, (∀ k, |a k| * ε ^ k ≤ M) ∧
      ∀ h : ℝ, |h| < ε → HasSum (fun k ↦ a k * h ^ k) (φ h) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hdiff.and hbound)
  obtain ⟨b, ψ, hψ, hb, hconv⟩ := ottLimit_exists_subseq_tendsto hε (fun n ↦ g (n + N₀))
    (fun n ↦ (hN₀ (n + N₀) (Nat.le_add_left _ _)).1)
    (fun n ↦ (hN₀ (n + N₀) (Nat.le_add_left _ _)).2)
  refine ⟨fun k ↦ (b k).re, fun k ↦ ?_, fun h hh ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm (b k))
      (pow_nonneg hε.le k)).trans (hb k)
  · have hz : (h : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact hh
    obtain ⟨hsum, hT⟩ := hconv (h : ℂ) hz
    have h1 : Tendsto (fun n ↦ (g (ψ n + N₀) (h : ℂ)).re) atTop
        (𝓝 (∑' k, b k * (h : ℂ) ^ k).re) :=
      (Complex.continuous_re.tendsto _).comp hT
    have hsub : Tendsto (fun n ↦ ψ n + N₀) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_add_right _ _) hψ.tendsto_atTop
    have h2 : Tendsto (fun n ↦ (g (ψ n + N₀) (h : ℂ)).re) atTop (𝓝 (φ h)) :=
      (hlim h hh).comp hsub
    have heq : φ h = (∑' k, b k * (h : ℂ) ^ k).re := tendsto_nhds_unique h2 h1
    have h3 := ((Complex.hasSum_iff _ _).1 hsum.hasSum).1
    rw [heq]
    convert h3 using 2 with k
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-- **Stage H, abstract form.** Let `g n : ℂ → ℂ` be holomorphic on the disc `|z| < ε` and
bounded there by `M`, for all large `n`. If for every real `|h| < ε` the real parts `Re (g n h)`
converge to `F (x₀ + h)`, then `F` is the sum of a convergent power series on
`(x₀ - ε, x₀ + ε)`. -/
theorem ottLimit_hasFPowerSeriesOnBall_of_tendsto_re {F : ℝ → ℝ} {x₀ ε M : ℝ} (hε : 0 < ε)
    (g : ℕ → ℂ → ℂ)
    (hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) (Metric.ball 0 ε))
    (hbound : ∀ᶠ n in atTop, ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖g n z‖ ≤ M)
    (hlim : ∀ h : ℝ, |h| < ε → Tendsto (fun n ↦ (g n (h : ℂ)).re) atTop (𝓝 (F (x₀ + h)))) :
    ∃ a : ℕ → ℝ, (∀ k, |a k| * ε ^ k ≤ M) ∧
      HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℝ a) x₀ (ENNReal.ofReal ε) := by
  obtain ⟨a, ha, hsum⟩ := ottLimit_exists_real_coeff (φ := fun h ↦ F (x₀ + h)) hε g hdiff hbound
    hlim
  refine ⟨a, ha, ?_, ENNReal.ofReal_pos.2 hε, fun {y} hy ↦ ?_⟩
  · refine (FormalMultilinearSeries.ofScalars ℝ a).le_radius_of_bound M (r := ε.toNNReal)
      fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hε.le, Real.norm_eq_abs]
    exact ha k
  · rw [Metric.eball_ofReal, mem_ball_zero_iff, Real.norm_eq_abs] at hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hsum y hy

/-- **Stage H, abstract form (analyticity).** Under the hypotheses of
`ottLimit_hasFPowerSeriesOnBall_of_tendsto_re`, the function `F` is real-analytic at `x₀`. -/
theorem ottLimit_analyticAt_of_tendsto_re {F : ℝ → ℝ} {x₀ ε M : ℝ} (hε : 0 < ε)
    (g : ℕ → ℂ → ℂ)
    (hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) (Metric.ball 0 ε))
    (hbound : ∀ᶠ n in atTop, ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖g n z‖ ≤ M)
    (hlim : ∀ h : ℝ, |h| < ε → Tendsto (fun n ↦ (g n (h : ℂ)).re) atTop (𝓝 (F (x₀ + h)))) :
    AnalyticAt ℝ F x₀ := by
  obtain ⟨a, -, ha⟩ := ottLimit_hasFPowerSeriesOnBall_of_tendsto_re hε g hdiff hbound hlim
  exact ha.analyticAt

end Ising3D
