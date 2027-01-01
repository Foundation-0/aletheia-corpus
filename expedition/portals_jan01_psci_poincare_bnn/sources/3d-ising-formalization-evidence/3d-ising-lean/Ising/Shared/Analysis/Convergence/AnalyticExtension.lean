import Ising.Shared.Foundations.Prelude

/-!
# Analytic continuation across a point from uniform Taylor bounds
-/

namespace Ising3D

/-- If `g` is analytic on `(s - η, s)` and its Taylor coefficients at every point of that
interval are bounded by `C · B^n` with one and the same `B`, then `g` extends analytically to a
neighbourhood of `s`. -/
theorem exists_analyticAt_extension (g : ℝ → ℝ) (s η B : ℝ) (hη : 0 < η) (hB : 0 < B)
    (hg : AnalyticOnNhd ℝ g (Set.Ioo (s - η) s))
    (hbound : ∀ t₁ ∈ Set.Ioo (s - η) s, ∃ C : ℝ, ∀ n : ℕ,
      |iteratedDeriv n g t₁| / (n.factorial : ℝ) ≤ C * B ^ n) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G s ∧ ∃ ε > 0, Set.EqOn G g (Set.Ioo (s - ε) s) := by
  have hBinv : 0 < B⁻¹ := inv_pos.mpr hB
  set δ : ℝ := min η B⁻¹
  have hδpos : 0 < δ := lt_min hη hBinv
  have hδη : δ ≤ η := min_le_left _ _
  have hδB : δ ≤ B⁻¹ := min_le_right _ _
  set t₁ : ℝ := s - δ / 2 with ht₁
  have ht₁mem : t₁ ∈ Set.Ioo (s - η) s := ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := hbound t₁ ht₁mem
  set p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun n ↦ iteratedDeriv n g t₁ / n.factorial) with hp
  have hgp : HasFPowerSeriesAt g p t₁ := (hg t₁ ht₁mem).hasFPowerSeriesAt
  set r : NNReal := B⁻¹.toNNReal with hr
  have hrB : (r : ℝ) = B⁻¹ := Real.coe_toNNReal _ hBinv.le
  -- the Taylor series at `t₁` has radius of convergence at least `1 / B`
  have hrad : (r : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound C fun n ↦ ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, hrB, Real.norm_eq_abs, abs_div,
      Nat.abs_cast]
    calc |iteratedDeriv n g t₁| / n.factorial * B⁻¹ ^ n ≤ C * B ^ n * B⁻¹ ^ n := by
          gcongr; exact hC n
      _ = C := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hB.ne', one_pow, mul_one]
  have hrpos : (0 : ENNReal) < r := by simp [hr, hB]
  have hS : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    p.hasFPowerSeriesOnBall (hrpos.trans_le hrad)
  set G : ℝ → ℝ := fun z ↦ p.sum (z - t₁) with hG
  have hGp : HasFPowerSeriesOnBall G p t₁ p.radius := by
    simpa [hG] using hS.comp_sub t₁
  have hball : ∀ y : ℝ, |y - t₁| < B⁻¹ → AnalyticAt ℝ G y := by
    intro y hy
    refine hGp.analyticAt_of_mem (Metric.eball_subset_eball hrad ?_)
    rw [Metric.eball_coe, Metric.mem_ball, Real.dist_eq, hrB]
    exact hy
  refine ⟨G, hball s ?_, δ, hδpos, ?_⟩
  · rw [abs_of_pos (by linarith)]
    linarith
  · have hGg : G =ᶠ[nhds t₁] g := by
      filter_upwards [hGp.eventually_hasSum_sub, hgp.eventually_hasSum_sub] with y h1 h2
      exact h1.unique h2
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℝ) ?_ ?_
      isPreconnected_Ioo ⟨by linarith, by linarith⟩ hGg
    · intro y hy
      apply hball
      rw [abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    · intro y hy
      exact hg y ⟨by linarith [hy.1], hy.2⟩

end Ising3D
