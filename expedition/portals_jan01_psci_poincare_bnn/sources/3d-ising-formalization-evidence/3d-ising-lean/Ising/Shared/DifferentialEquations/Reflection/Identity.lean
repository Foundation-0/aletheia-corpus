import Ising.Shared.Foundations.Prelude

/-!
# The identity theorem on the closed upper punctured half-disc

For a real point `a`, the set `D⁺(a, r) = {w : 0 < |w - a| < r, Im w ≥ 0}` is not open, but it
lies between the open upper half-disc, which is convex, and its closure; hence it is
preconnected. Two functions holomorphic on open sets containing `D⁺(a, r)` that agree on the
real segment `(a - r, a)` therefore agree on all of `D⁺(a, r)`, in particular on the real
segment `(a, a + r)`.

* `bypassUpperHalf` — the set `D⁺(a, r)`;
* `bypassUpperHalf_isPreconnected` — it is preconnected;
* `bypassUpperHalf_eqOn` — the identity theorem on it.
-/

open Complex Filter Topology

namespace Ising3D

/-- The closed upper punctured half-disc `D⁺(a, r) = {w : 0 < ‖w - a‖ < r, 0 ≤ Im w}` around the
real point `a`. It contains both real segments `(a - r, a)` and `(a, a + r)`. -/
def bypassUpperHalf (a r : ℝ) : Set ℂ := {w : ℂ | 0 < ‖w - a‖ ∧ ‖w - a‖ < r ∧ 0 ≤ w.im}

/-- The closed upper punctured half-disc is preconnected: it contains the open upper half-disc,
which is convex, and is contained in its closure. -/
theorem bypassUpperHalf_isPreconnected (a r : ℝ) : IsPreconnected (bypassUpperHalf a r) := by
  set O : Set ℂ := Metric.ball (a : ℂ) r ∩ {w | 0 < w.im} with hOdef
  have hO : IsPreconnected O :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  refine hO.subset_closure ?_ ?_
  · rintro w ⟨hw1, hw2⟩
    have hwa : w ≠ (a : ℂ) := by
      intro h; rw [h] at hw2; simp at hw2
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 hwa), by simpa [dist_eq] using hw1, le_of_lt hw2⟩
  · rintro w ⟨_, hw1, hw2⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    set y : ℝ := min (ε / 2) ((r - ‖w - a‖) / 2) with hy
    have hy0 : 0 < y := lt_min (by linarith) (by linarith)
    have hy1 : y ≤ (r - ‖w - a‖) / 2 := min_le_right _ _
    have hy2 : y ≤ ε / 2 := min_le_left _ _
    refine ⟨w + y * I, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq]
      calc ‖w + y * I - a‖ ≤ ‖w - a‖ + ‖(y : ℂ) * I‖ := by
            rw [show w + y * I - a = (w - a) + y * I by ring]; exact norm_add_le _ _
        _ = ‖w - a‖ + y := by simp [abs_of_pos hy0]
        _ < r := by linarith
    · show 0 < (w + y * I).im
      simp; linarith
    · rw [dist_eq, show w - (w + y * I) = -(y * I) by ring, norm_neg]
      simp [abs_of_pos hy0]; linarith

/-- **Identity theorem on the half-disc.** Let `F` be holomorphic on the open set `V` and `G` on
the open set `U`, with `D⁺(a, r) ⊆ U ∩ V`. If `F = G` on the real segment `(a - r, a)`, then
`F = G` on all of `D⁺(a, r)`: both functions are analytic on the connected component of `U ∩ V`
containing `a - r/2`, which is open and contains `D⁺(a, r)`. -/
theorem bypassUpperHalf_eqOn {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F V) (hG : DifferentiableOn ℂ G U) {a r : ℝ} (hr : 0 < r)
    (hD : bypassUpperHalf a r ⊆ U ∩ V) (hleft : ∀ t : ℝ, a - r < t → t < a → F t = G t) :
    Set.EqOn F G (bypassUpperHalf a r) := by
  set t₀ : ℝ := a - r / 2 with ht₀
  have hw₀ : ((t₀ : ℝ) : ℂ) ∈ bypassUpperHalf a r := by
    have hn : ‖((t₀ : ℝ) : ℂ) - (a : ℂ)‖ = r / 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ht₀]
      rw [show a - r / 2 - a = -(r / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    refine ⟨by rw [hn]; linarith, by rw [hn]; linarith, by simp⟩
  set W := connectedComponentIn (U ∩ V) ((t₀ : ℝ) : ℂ)
  have hWo : IsOpen W := (hU.inter hV).connectedComponentIn
  have hDW : bypassUpperHalf a r ⊆ W :=
    (bypassUpperHalf_isPreconnected a r).subset_connectedComponentIn hw₀ hD
  have hWsub : W ⊆ U ∩ V := connectedComponentIn_subset _ _
  have hFa : AnalyticOnNhd ℂ F W :=
    (hF.mono (hWsub.trans Set.inter_subset_right)).analyticOnNhd hWo
  have hGa : AnalyticOnNhd ℂ G W :=
    (hG.mono (hWsub.trans Set.inter_subset_left)).analyticOnNhd hWo
  have hfreq : ∃ᶠ z in 𝓝[≠] ((t₀ : ℝ) : ℂ), F z = G z := by
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] ((t₀ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto t₀).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t htt
      intro h
      exact htt (Complex.ofReal_injective h)
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show a - r < t₀ by linarith)
      (show t₀ < a by linarith))] with t ht'
    exact hleft t ht'.1 ht'.2
  exact (hFa.eqOn_of_preconnected_of_frequently_eq hGa isPreconnected_connectedComponentIn
    (mem_connectedComponentIn (hD hw₀)) hfreq).mono hDW

end Ising3D
