import Ising.PaperI.ComplexAnalysis.GreenFunctions.ToolsPoisson

/-!
# Harnack inequalities and Harnack's principle (helpers for `CombRSTools`)

* the two-sided Harnack bounds `(R - s)/(R + s) v(c) ≤ v(w) ≤ (R + s)/(R - s) v(c)` for a
  nonnegative harmonic function, from the Poisson formula, the bounds of the Poisson kernel and
  the mean value property;
* dominated convergence for circle averages and circle integrability of bounded pointwise
  limits;
* Harnack's principle: an increasing sequence of harmonic functions on a disc, bounded at the
  centre, converges to a harmonic function (the limit has the Poisson representation).
-/

open Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace Ising3D

noncomputable section

/-- **Harnack upper bound.** If `v` is harmonic near `closedBall c R` and nonnegative on the
circle `|z - c| = R`, then `v w ≤ (R + |w - c|)/(R - |w - c|) * v c` for `|w - c| < R`. -/
theorem combRS_tools_harnack_upper {v : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v (closedBall c R))
    (hpos : ∀ z ∈ sphere c R, 0 ≤ v z) (hw : w ∈ ball c R) :
    v w ≤ (R + ‖w - c‖) / (R - ‖w - c‖) * v c := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hPF := hv.circleAverage_poissonKernel_smul hw
  have hmv : Real.circleAverage v c R = v c :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos hR])
  have hvc : ContinuousOn v (sphere c R) := hv.continuousOn.mono sphere_subset_closedBall
  have hPc := combRS_tools_continuousOn_poissonKernel hw
  have hI1 : CircleIntegrable (poissonKernel c w • v) c R :=
    (hPc.smul hvc).circleIntegrable hR.le
  set K : ℝ := (R + ‖w - c‖) / (R - ‖w - c‖) with hK
  have hI2 : CircleIntegrable (fun z ↦ K * v z) c R :=
    (continuousOn_const.mul hvc).circleIntegrable hR.le
  have hmono : Real.circleAverage (poissonKernel c w • v) c R ≤
      Real.circleAverage (fun z ↦ K * v z) c R := by
    apply Real.circleAverage_mono hI1 hI2
    intro z hz
    rw [abs_of_pos hR] at hz
    simp only [Pi.smul_apply', smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (combRS_tools_poissonKernel_le hz hw) (hpos z hz)
  have hKv : Real.circleAverage (fun z ↦ K * v z) c R = K * v c := by
    have := Real.circleAverage_fun_smul (a := K) (f := v) (c := c) (R := R)
    simp only [smul_eq_mul] at this
    rw [this, hmv]
  rw [← hPF, ← hKv]
  exact hmono

/-- **Harnack lower bound.** If `v` is harmonic near `closedBall c R` and nonnegative on the
circle `|z - c| = R`, then `(R - |w - c|)/(R + |w - c|) * v c ≤ v w` for `|w - c| < R`. -/
theorem combRS_tools_harnack_lower {v : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v (closedBall c R))
    (hpos : ∀ z ∈ sphere c R, 0 ≤ v z) (hw : w ∈ ball c R) :
    (R - ‖w - c‖) / (R + ‖w - c‖) * v c ≤ v w := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hPF := hv.circleAverage_poissonKernel_smul hw
  have hmv : Real.circleAverage v c R = v c :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos hR])
  have hvc : ContinuousOn v (sphere c R) := hv.continuousOn.mono sphere_subset_closedBall
  have hPc := combRS_tools_continuousOn_poissonKernel hw
  have hI1 : CircleIntegrable (poissonKernel c w • v) c R :=
    (hPc.smul hvc).circleIntegrable hR.le
  set K : ℝ := (R - ‖w - c‖) / (R + ‖w - c‖) with hK
  have hI2 : CircleIntegrable (fun z ↦ K * v z) c R :=
    (continuousOn_const.mul hvc).circleIntegrable hR.le
  have hmono : Real.circleAverage (fun z ↦ K * v z) c R ≤
      Real.circleAverage (poissonKernel c w • v) c R := by
    apply Real.circleAverage_mono hI2 hI1
    intro z hz
    rw [abs_of_pos hR] at hz
    simp only [Pi.smul_apply', smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (combRS_tools_le_poissonKernel hz hw) (hpos z hz)
  have hKv : Real.circleAverage (fun z ↦ K * v z) c R = K * v c := by
    have := Real.circleAverage_fun_smul (a := K) (f := v) (c := c) (R := R)
    simp only [smul_eq_mul] at this
    rw [this, hmv]
  rw [← hPF, ← hKv]
  exact hmono

/-- **Dominated convergence for circle averages.** Uniformly bounded circle-integrable
functions converging pointwise on the circle have converging circle averages. -/
theorem combRS_tools_circleAverage_tendsto {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {c : ℂ} {r M : ℝ}
    (hf : ∀ k, CircleIntegrable (f k) c r)
    (hb : ∀ k, ∀ z ∈ sphere c |r|, |f k z| ≤ M)
    (hlim : ∀ z ∈ sphere c |r|, Tendsto (fun k ↦ f k z) atTop (𝓝 (g z))) :
    Tendsto (fun k ↦ Real.circleAverage (f k) c r) atTop (𝓝 (Real.circleAverage g c r)) := by
  simp only [Real.circleAverage_def]
  apply Tendsto.const_smul
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
  · exact Eventually.of_forall fun k ↦ (intervalIntegrable_iff.1 (hf k)).aestronglyMeasurable
  · refine Eventually.of_forall fun k ↦ ae_of_all _ fun θ _ ↦ ?_
    rw [Real.norm_eq_abs]
    exact hb k _ (circleMap_mem_sphere' c r θ)
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun θ _ ↦ hlim _ (circleMap_mem_sphere' c r θ)

/-- A bounded pointwise limit (on the circle) of circle-integrable functions is circle
integrable. -/
theorem combRS_tools_circleIntegrable_of_tendsto {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {c : ℂ}
    {r M : ℝ} (hf : ∀ k, CircleIntegrable (f k) c r)
    (hb : ∀ z ∈ sphere c |r|, |g z| ≤ M)
    (hlim : ∀ z ∈ sphere c |r|, Tendsto (fun k ↦ f k z) atTop (𝓝 (g z))) :
    CircleIntegrable g c r := by
  unfold CircleIntegrable
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ M) intervalIntegrable_const ?_ ?_
  · exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (intervalIntegrable_iff.1 (hf k)).aestronglyMeasurable)
      (ae_of_all _ fun θ ↦ hlim _ (circleMap_mem_sphere' c r θ))
  · refine ae_of_all _ fun θ ↦ ?_
    simp only [Real.norm_eq_abs]
    exact hb _ (circleMap_mem_sphere' c r θ)

/-- **Harnack inequality on a disc.** A nonnegative function harmonic near `closedBall c ρ`
satisfies `v z₁ ≤ (25/9) v z₂ ≤ 64 v z₂` for `z₁, z₂ ∈ closedBall c (ρ/4)`. -/
theorem combRS_tools_harnack_disc {v : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v (closedBall c ρ))
    (hpos : ∀ z ∈ closedBall c ρ, 0 ≤ v z) {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ closedBall c (ρ / 4)) (h₂ : z₂ ∈ closedBall c (ρ / 4)) :
    v z₁ ≤ 64 * v z₂ := by
  rw [mem_closedBall, dist_eq_norm] at h₁ h₂
  have hρ0 : 0 ≤ ρ := by linarith [norm_nonneg (z₁ - c)]
  have hv2 : 0 ≤ v z₂ := hpos z₂ (by rw [mem_closedBall, dist_eq_norm]; linarith)
  rcases hρ0.eq_or_lt with hρ | hρ
  · subst hρ
    have e1 : z₁ = c := by
      have : ‖z₁ - c‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      rwa [norm_eq_zero, sub_eq_zero] at this
    have e2 : z₂ = c := by
      have : ‖z₂ - c‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      rwa [norm_eq_zero, sub_eq_zero] at this
    rw [e1, e2]
    rw [e2] at hv2
    linarith
  have hsph : ∀ z ∈ sphere c ρ, 0 ≤ v z := fun z hz ↦ hpos z (sphere_subset_closedBall hz)
  have hb1 : z₁ ∈ ball c ρ := by rw [mem_ball, dist_eq_norm]; linarith
  have hb2 : z₂ ∈ ball c ρ := by rw [mem_ball, dist_eq_norm]; linarith
  have hvc : 0 ≤ v c := hpos c (mem_closedBall_self hρ.le)
  have hu := combRS_tools_harnack_upper hv hsph hb1
  have hl := combRS_tools_harnack_lower hv hsph hb2
  have hn1 := norm_nonneg (z₁ - c)
  have hn2 := norm_nonneg (z₂ - c)
  have hk1 : (ρ + ‖z₁ - c‖) / (ρ - ‖z₁ - c‖) ≤ 5 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hk2 : 3 / 5 ≤ (ρ - ‖z₂ - c‖) / (ρ + ‖z₂ - c‖) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h1 : v z₁ ≤ 5 / 3 * v c := hu.trans (mul_le_mul_of_nonneg_right hk1 hvc)
  have h2 : 3 / 5 * v c ≤ v z₂ := (mul_le_mul_of_nonneg_right hk2 hvc).trans hl
  linarith

/-- **Harnack's principle.** An increasing sequence of harmonic functions on a disc, bounded at
the centre, converges pointwise on the disc to a harmonic function. -/
theorem combRS_tools_harnack_monotone {u : ℕ → ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hu : ∀ k, InnerProductSpace.HarmonicOnNhd (u k) (ball c ρ))
    (hmono : ∀ k, ∀ z ∈ ball c ρ, u k z ≤ u (k + 1) z)
    (hbdd : ∃ C : ℝ, ∀ k, u k c ≤ C) :
    ∃ U : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd U (ball c ρ) ∧
      ∀ z ∈ ball c ρ, Tendsto (fun k ↦ u k z) atTop (𝓝 (U z)) := by
  obtain ⟨C, hC⟩ := hbdd
  rcases le_or_gt ρ 0 with hρ | hρ
  · refine ⟨fun _ ↦ 0, fun z hz ↦ ?_, fun z hz ↦ ?_⟩ <;>
      · rw [ball_eq_empty.2 hρ] at hz
        exact absurd hz (Set.notMem_empty z)
  have hmon : ∀ z ∈ ball c ρ, Monotone fun k ↦ u k z := fun z hz ↦
    monotone_nat_of_le_succ fun k ↦ hmono k z hz
  have hcρ : c ∈ ball c ρ := mem_ball_self hρ
  -- uniform Harnack bound on smaller closed discs
  have hB : ∀ s, 0 ≤ s → s < ρ → ∃ B, ∀ k, ∀ z, ‖z - c‖ ≤ s → u k z - u 0 z ≤ B := by
    intro s hs0 hs
    set R : ℝ := (s + ρ) / 2 with hR
    have hRρ : R < ρ := by rw [hR]; linarith
    have hsR : s < R := by rw [hR]; linarith
    refine ⟨(R + s) / (R - s) * (C - u 0 c), fun k z hz ↦ ?_⟩
    have hcl : closedBall c R ⊆ ball c ρ := closedBall_subset_ball hRρ
    have hv : InnerProductSpace.HarmonicOnNhd (u k - u 0) (closedBall c R) :=
      ((hu k).sub (hu 0)).mono hcl
    have hpos : ∀ y ∈ sphere c R, 0 ≤ (u k - u 0) y := fun y hy ↦
      sub_nonneg.2 (hmon y (hcl (sphere_subset_closedBall hy)) (Nat.zero_le k))
    have hzb : z ∈ ball c R := by rw [mem_ball, dist_eq_norm]; linarith
    have h1 := combRS_tools_harnack_upper hv hpos hzb
    have hn := norm_nonneg (z - c)
    have hK' : (R + ‖z - c‖) / (R - ‖z - c‖) ≤ (R + s) / (R - s) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hc0 : 0 ≤ (u k - u 0) c := sub_nonneg.2 (hmon c hcρ (Nat.zero_le k))
    have hc1 : (u k - u 0) c ≤ C - u 0 c := by
      simp only [Pi.sub_apply]
      linarith [hC k]
    have hKpos : 0 ≤ (R + s) / (R - s) := div_nonneg (by linarith) (by linarith)
    have h2 : (u k - u 0) z ≤ (R + s) / (R - s) * (C - u 0 c) :=
      h1.trans ((mul_le_mul_of_nonneg_right hK' hc0).trans
        (mul_le_mul_of_nonneg_left hc1 hKpos))
    simpa only [Pi.sub_apply] using h2
  set U : ℂ → ℝ := fun z ↦ ⨆ k, u k z with hU
  have hbddz : ∀ z ∈ ball c ρ, BddAbove (Set.range fun k ↦ u k z) := by
    intro z hz
    have hzc : ‖z - c‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hz
    obtain ⟨B, hB'⟩ := hB ‖z - c‖ (norm_nonneg _) hzc
    refine ⟨u 0 z + B, ?_⟩
    rintro y ⟨k, rfl⟩
    have := hB' k z le_rfl
    simp only
    linarith
  have hlim : ∀ z ∈ ball c ρ, Tendsto (fun k ↦ u k z) atTop (𝓝 (U z)) := fun z hz ↦
    tendsto_atTop_ciSup (hmon z hz) (hbddz z hz)
  refine ⟨U, fun x hx ↦ ?_, hlim⟩
  -- harmonicity of the limit at `x`
  have hxc : ‖x - c‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hx
  set r : ℝ := (ρ - ‖x - c‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set s : ℝ := (ρ + ‖x - c‖) / 2 with hs
  have hsρ : s < ρ := by rw [hs]; linarith
  have hs0 : 0 ≤ s := by rw [hs]; linarith [norm_nonneg (x - c)]
  have hcl : ∀ y ∈ closedBall x r, ‖y - c‖ ≤ s := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have := norm_sub_le_norm_sub_add_norm_sub y x c
    rw [hs]
    rw [hr] at hy
    linarith
  have hclρ : closedBall x r ⊆ ball c ρ := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm]
    linarith [hcl y hy]
  obtain ⟨B, hB'⟩ := hB s hs0 hsρ
  have hu0c : ContinuousOn (u 0) (sphere x r) :=
    ((hu 0).continuousOn.mono hclρ).mono sphere_subset_closedBall
  obtain ⟨M0, hM0⟩ := (isCompact_sphere x r).exists_bound_of_continuousOn hu0c
  have hsphρ : ∀ y ∈ sphere x |r|, y ∈ ball c ρ ∧ ‖y - c‖ ≤ s := by
    intro y hy
    rw [abs_of_pos hr0] at hy
    exact ⟨hclρ (sphere_subset_closedBall hy), hcl y (sphere_subset_closedBall hy)⟩
  have hbk : ∀ k, ∀ y ∈ sphere x |r|, |u k y| ≤ M0 + |B| := by
    intro k y hy
    obtain ⟨hyρ, hys⟩ := hsphρ y hy
    have h1 := hmon y hyρ (Nat.zero_le k)
    have h2 := hB' k y hys
    have h3 := hM0 y (by rwa [abs_of_pos hr0] at hy)
    rw [Real.norm_eq_abs] at h3
    have := le_abs_self B
    have := neg_abs_le (u 0 y)
    have := le_abs_self (u 0 y)
    simp only at h1
    rw [abs_le]
    constructor <;> linarith
  have hbU : ∀ y ∈ sphere x |r|, |U y| ≤ M0 + |B| := by
    intro y hy
    obtain ⟨hyρ, hys⟩ := hsphρ y hy
    have h1 : u 0 y ≤ U y := le_ciSup (hbddz y hyρ) 0
    have h2 : U y ≤ u 0 y + B := ciSup_le fun k ↦ by linarith [hB' k y hys]
    have h3 := hM0 y (by rwa [abs_of_pos hr0] at hy)
    rw [Real.norm_eq_abs] at h3
    have := le_abs_self B
    have := neg_abs_le (u 0 y)
    have := le_abs_self (u 0 y)
    rw [abs_le]
    constructor <;> linarith
  have huint : ∀ k, CircleIntegrable (u k) x r := fun k ↦
    (((hu k).continuousOn.mono hclρ).mono sphere_subset_closedBall).circleIntegrable hr0.le
  have hUint : CircleIntegrable U x r :=
    combRS_tools_circleIntegrable_of_tendsto huint hbU fun y hy ↦ hlim y (hsphρ y hy).1
  -- the Poisson representation passes to the limit
  have hrep : ∀ w ∈ ball x r, U w = combRS_poisson U x r w := by
    intro w hw
    have hwρ : w ∈ ball c ρ := hclρ (ball_subset_closedBall hw)
    have hPc := combRS_tools_continuousOn_poissonKernel hw
    obtain ⟨KP, hKP⟩ := (isCompact_sphere x r).exists_bound_of_continuousOn hPc
    have hk : ∀ k, combRS_poisson (u k) x r w = u k w := fun k ↦
      ((hu k).mono hclρ).circleAverage_poissonKernel_smul hw
    have hfk : ∀ k, CircleIntegrable (poissonKernel x w • u k) x r := fun k ↦
      (huint k).continuousOn_smul (by rwa [abs_of_pos hr0])
    have hT : Tendsto (fun k ↦ combRS_poisson (u k) x r w) atTop
        (𝓝 (combRS_poisson U x r w)) := by
      refine combRS_tools_circleAverage_tendsto (M := KP * (M0 + |B|)) hfk ?_ ?_
      · intro k y hy
        have h1 := hKP y (by rwa [abs_of_pos hr0] at hy)
        rw [Real.norm_eq_abs] at h1
        simp only [Pi.smul_apply', smul_eq_mul]
        rw [abs_mul]
        exact mul_le_mul h1 (hbk k y hy) (abs_nonneg _) ((abs_nonneg _).trans h1)
      · intro y hy
        simp only [Pi.smul_apply', smul_eq_mul]
        exact (hlim y (hsphρ y hy).1).const_mul _
    have hT' : Tendsto (fun k ↦ u k w) atTop (𝓝 (combRS_poisson U x r w)) := by
      simpa only [hk] using hT
    exact tendsto_nhds_unique (hlim w hwρ) hT'
  have hP := combRS_tools_poisson_harmonic hUint x (mem_ball_self hr0)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 hP
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0)] with w hw using hrep w hw

end

end Ising3D
