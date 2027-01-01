import Ising.Shared.Foundations.Prelude

/-!
# Pole exclusion: moderate growth and boundedness on a real segment

A function `f` holomorphic on a punctured ball around a real point `c` with
`|f(w)| |w - c|^N ≤ C` has at worst a pole of order `N` at `c`. If moreover `f` is bounded on
the real segment to the left of `c`, there is no pole: `f` agrees off `c` with a function
analytic at `c`.

The proof is an induction on `N` on top of Riemann's removable singularity theorem. The
function `(w - c)^{N+1} f(w)` is bounded, hence extends holomorphically to `c`; the extension
vanishes at `c`, as one sees along the real segment, where it is `O(|t - c|^{N+1})`; dividing
by `w - c` (`dslope`) gives a holomorphic function that equals `(w - c)^N f(w)` off `c` and is
bounded on a smaller ball, which is the hypothesis for `N`.

* `bypass_exists_analyticAt_of_bdd` — the base case;
* `bypass_exists_analyticAt_of_growth` — the statement.
-/

open Filter Topology

namespace Ising3D

/-- **Riemann's removable singularity theorem**, in the form used below: a function holomorphic and
bounded on a punctured ball around `c` agrees, near `c` and off `c`, with a function analytic at
`c`. -/
theorem bypass_exists_analyticAt_of_bdd {f : ℂ → ℂ} {c : ℂ} {r C : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (Metric.ball c r \ {c}))
    (hb : ∀ w ∈ Metric.ball c r \ {c}, ‖f w‖ ≤ C) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ ∀ᶠ w in 𝓝[≠] c, f w = g w := by
  have hball : Metric.ball c r ∈ 𝓝 c := Metric.ball_mem_nhds c hr
  have hbdd : BddAbove (norm ∘ f '' (Metric.ball c r \ {c})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hb w hw
  have hu := Complex.differentiableOn_update_limUnder_of_bddAbove hball hd hbdd
  refine ⟨_, hu.analyticAt hball, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [Function.update_of_ne hw]

/-- **Pole exclusion.** A holomorphic function on a punctured ball around a real point `c`, of
moderate growth `‖f w‖ ‖w - c‖^N ≤ C`, and bounded on the real segment to the left of `c`, agrees
off `c` with a function analytic at `c`. -/
theorem bypass_exists_analyticAt_of_growth : ∀ (N : ℕ) {f : ℂ → ℂ} {c r C B : ℝ}, 0 < r →
    DifferentiableOn ℂ f (Metric.ball (c : ℂ) r \ {(c : ℂ)}) →
    (∀ w ∈ Metric.ball (c : ℂ) r \ {(c : ℂ)}, ‖f w‖ * ‖w - c‖ ^ N ≤ C) →
    (∀ t : ℝ, c - r < t → t < c → ‖f t‖ ≤ B) →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ ∀ᶠ w in 𝓝[≠] (c : ℂ), f w = g w := by
  intro N
  induction N with
  | zero =>
    intro f c r C B hr hd hgr _
    exact bypass_exists_analyticAt_of_bdd hr hd fun w hw ↦ by simpa using hgr w hw
  | succ N ih =>
    intro f c r C B hr hd hgr hB
    have hball : Metric.ball (c : ℂ) r ∈ 𝓝 (c : ℂ) := Metric.ball_mem_nhds _ hr
    obtain ⟨K, hK, hKeq⟩ : ∃ K : ℂ → ℂ, DifferentiableOn ℂ K (Metric.ball (c : ℂ) r) ∧
        ∀ w, w ≠ (c : ℂ) → K w = (w - c) ^ (N + 1) * f w := by
      have hkd : DifferentiableOn ℂ (fun w : ℂ ↦ (w - c) ^ (N + 1) * f w)
          (Metric.ball (c : ℂ) r \ {(c : ℂ)}) :=
        ((differentiableOn_id.sub_const _).pow _).mul hd
      have hbdd : BddAbove (norm ∘ (fun w : ℂ ↦ (w - c) ^ (N + 1) * f w) ''
          (Metric.ball (c : ℂ) r \ {(c : ℂ)})) := by
        refine ⟨C, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        have h1 := hgr w hw
        have h2 : ‖(w - c) ^ (N + 1) * f w‖ = ‖f w‖ * ‖w - c‖ ^ (N + 1) := by
          rw [norm_mul, norm_pow, mul_comm]
        exact h2.trans_le h1
      exact ⟨_, Complex.differentiableOn_update_limUnder_of_bddAbove hball hkd hbdd,
        fun w hw ↦ Function.update_of_ne hw _ _⟩
    -- `K c = 0`, read off along the real axis to the left of `c`
    have hKc : K c = 0 := by
      have hcont : ContinuousAt K (c : ℂ) := (hK.differentiableAt hball).continuousAt
      have hreal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] c) (𝓝 (c : ℂ)) :=
        (Complex.continuous_ofReal.tendsto c).mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun t : ℝ ↦ K (t : ℂ)) (𝓝[<] c) (𝓝 (K c)) :=
        hcont.tendsto.comp hreal
      have hlim : Tendsto (fun t : ℝ ↦ B * |t - c| ^ (N + 1)) (𝓝[<] c) (𝓝 0) := by
        have hc0 : Continuous fun t : ℝ ↦ B * |t - c| ^ (N + 1) := by fun_prop
        have h0 : B * |c - c| ^ (N + 1) = 0 := by
          simp
        have := hc0.tendsto c
        rw [h0] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ ↦ K (t : ℂ)) (𝓝[<] c) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [Ioo_mem_nhdsLT (show c - r < c by linarith)] with t ht
        have htc : (t : ℂ) ≠ (c : ℂ) := fun h ↦ (ne_of_lt ht.2) (Complex.ofReal_injective h)
        have hn : ‖(t : ℂ) - (c : ℂ)‖ = |t - c| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [hKeq _ htc, norm_mul, norm_pow, hn, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB t ht.1 ht.2) (by positivity)
      exact tendsto_nhds_unique h1 h2
    -- divide by `w - c`
    have hD : DifferentiableOn ℂ (dslope K c) (Metric.ball (c : ℂ) r) :=
      (Complex.differentiableOn_dslope hball).2 hK
    obtain ⟨C', hC'⟩ : ∃ C', ∀ w ∈ Metric.closedBall (c : ℂ) (r / 2), ‖dslope K c w‖ ≤ C' :=
      (isCompact_closedBall _ _).exists_bound_of_continuousOn
        (hD.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
    refine ih (r := r / 2) (C := C') (B := B) (by linarith) (hd.mono ?_) ?_ ?_
    · exact Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (by linarith))
    · intro w hw
      have hwc : w ≠ (c : ℂ) := hw.2
      have hsub : w - c ≠ 0 := sub_ne_zero.2 hwc
      have hDw : dslope K c w = (w - c) ^ N * f w := by
        rw [dslope_of_ne _ hwc, slope_def_module, hKc, sub_zero, hKeq w hwc, smul_eq_mul,
          pow_succ]
        field_simp
      have h3 := hC' w (Metric.ball_subset_closedBall hw.1)
      rw [hDw, norm_mul, norm_pow, mul_comm] at h3
      exact h3
    · intro t ht1 ht2
      exact hB t (by linarith) ht2

end Ising3D
