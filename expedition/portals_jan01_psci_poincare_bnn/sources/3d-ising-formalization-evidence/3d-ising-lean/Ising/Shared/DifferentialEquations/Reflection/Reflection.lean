import Ising.Shared.Foundations.Prelude

/-!
# Schwarz reflection across two real segments

Let `a` be real and let `F` be holomorphic on the ball `|w - a| < r` minus the downward
vertical ray from `a`, and real on both real segments `(a - r, a)` and `(a, a + r)`. Then the
function equal to `F` on the closed upper half-plane and to `w ↦ conj (F (conj w))` on the
open lower half-plane is holomorphic on the punctured ball `0 < |w - a| < r`.

No Morera argument is needed: `F` is already holomorphic across the two real segments, so by
the identity theorem `F = conj ∘ F ∘ conj` on the left half-ball `Re w < a` and on the right
half-ball `Re w > a` (both are convex, and the two functions agree at the real points). The
glued function is therefore locally equal to `F` or to `conj ∘ F ∘ conj`.

* `bypass_differentiableOn_reflect` — the statement.
-/

open Complex Filter Topology
open scoped ComplexConjugate

namespace Ising3D

/-- **Schwarz reflection.** Let `F` be holomorphic at every `w` with `‖w - a‖ < r` off the
downward vertical ray from the real point `a` (that is, `Im w > 0` or `Re w ≠ a`), and real at
the real points `t ≠ a` with `|t - a| < r`. Then the function equal to `F w` for `Im w ≥ 0` and
to `conj (F (conj w))` for `Im w < 0` is holomorphic on the punctured ball
`0 < ‖w - a‖ < r`. -/
theorem bypass_differentiableOn_reflect {F : ℂ → ℂ} {a r : ℝ} (hr : 0 < r)
    (hF : ∀ w : ℂ, ‖w - a‖ < r → (0 < w.im ∨ w.re ≠ a) → DifferentiableAt ℂ F w)
    (hreal : ∀ t : ℝ, t ≠ a → |t - a| < r → (F t).im = 0) :
    DifferentiableOn ℂ (fun w ↦ if 0 ≤ w.im then F w else conj (F (conj w)))
      (Metric.ball (a : ℂ) r \ {(a : ℂ)}) := by
  set Fs : ℂ → ℂ := fun w ↦ conj (F (conj w)) with hFsdef
  have hnc : ∀ w : ℂ, ‖conj w - a‖ = ‖w - a‖ := fun w ↦ by
    have e : conj w - (a : ℂ) = conj (w - a) := by rw [map_sub, Complex.conj_ofReal]
    rw [e, Complex.norm_conj]
  have hFs : ∀ w : ℂ, ‖w - a‖ < r → (w.im < 0 ∨ w.re ≠ a) → DifferentiableAt ℂ Fs w := by
    intro w hw hc
    have h1 : DifferentiableAt ℂ F (conj w) := hF _ (by rwa [hnc]) (by
      rcases hc with h | h
      · left; simp; linarith
      · right; simpa using h)
    have h2 := h1.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2
  -- `F = Fs` on the two half-discs
  have hside : ∀ (H : Set ℂ), IsOpen H → Convex ℝ H → H ⊆ Metric.ball (a : ℂ) r →
      (∀ w ∈ H, w.re ≠ a) → ∀ t₀ : ℝ, (t₀ : ℂ) ∈ H → Set.EqOn F Fs H := by
    intro H hHo hHc hHb hHre t₀ ht₀
    have hb : ∀ w ∈ H, ‖w - a‖ < r := fun w hw ↦ by
      simpa [dist_eq] using hHb hw
    have hFa : AnalyticOnNhd ℂ F H := fun w hw ↦
      DifferentiableOn.analyticAt (s := H)
        (fun z hz ↦ (hF z (hb z hz) (Or.inr (hHre z hz))).differentiableWithinAt)
        (hHo.mem_nhds hw)
    have hFsa : AnalyticOnNhd ℂ Fs H := fun w hw ↦
      DifferentiableOn.analyticAt (s := H)
        (fun z hz ↦ (hFs z (hb z hz) (Or.inr (hHre z hz))).differentiableWithinAt)
        (hHo.mem_nhds hw)
    have hfreq : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ), F z = Fs z := by
      have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Complex.continuous_ofReal.tendsto t₀).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t htt
        intro h
        exact htt (Complex.ofReal_injective h)
      refine ht.frequently (Eventually.frequently ?_)
      have hpre : (fun t : ℝ ↦ (t : ℂ)) ⁻¹' H ∈ 𝓝 t₀ :=
        Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hHo.mem_nhds ht₀)
      filter_upwards [nhdsWithin_le_nhds hpre] with t ht'
      have htH : (t : ℂ) ∈ H := ht'
      have hta : t ≠ a := by
        intro h; exact hHre _ htH (by simp [h])
      have htr : |t - a| < r := by
        have := hb _ htH
        rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
      have him := hreal t hta htr
      simp only [hFsdef, Complex.conj_ofReal]
      exact (Complex.conj_eq_iff_im.2 him).symm
    exact hFa.eqOn_of_preconnected_of_frequently_eq hFsa hHc.isPreconnected ht₀ hfreq
  set Hl : Set ℂ := Metric.ball (a : ℂ) r ∩ {w | w.re < a}
  set Hr : Set ℂ := Metric.ball (a : ℂ) r ∩ {w | a < w.re}
  have hHlo : IsOpen Hl :=
    Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hHro : IsOpen Hr :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hl : Set.EqOn F Fs Hl := hside Hl hHlo ((convex_ball _ _).inter (convex_halfSpace_re_lt a))
    Set.inter_subset_left (fun w hw ↦ ne_of_lt hw.2) (a - r / 2)
    ⟨by rw [Metric.mem_ball, dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show a - r / 2 - a = -(r / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith,
      by show (((a - r / 2 : ℝ)) : ℂ).re < a; simp; linarith⟩
  have hrr : Set.EqOn F Fs Hr := hside Hr hHro ((convex_ball _ _).inter (convex_halfSpace_re_gt a))
    Set.inter_subset_left (fun w hw ↦ ne_of_gt hw.2) (a + r / 2)
    ⟨by rw [Metric.mem_ball, dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show a + r / 2 - a = r / 2 by ring, abs_of_pos (by linarith)]; linarith,
      by show a < (((a + r / 2 : ℝ)) : ℂ).re; simp; linarith⟩
  intro w hw
  obtain ⟨hw1, hw2⟩ := hw
  have hwr : ‖w - a‖ < r := by simpa [dist_eq] using hw1
  have hwa : w ≠ (a : ℂ) := hw2
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_trichotomy w.im 0 with him | him | him
  · have hev : (fun w ↦ if 0 ≤ w.im then F w else Fs w) =ᶠ[𝓝 w] Fs := by
      filter_upwards [(Complex.continuous_im.tendsto w).eventually (gt_mem_nhds him)] with z hz
      simp [not_le.2 hz]
    exact (hFs w hwr (Or.inl him)).congr_of_eventuallyEq hev
  · have hre : w.re ≠ a := by
      intro h; apply hwa; apply Complex.ext <;> simp [h, him]
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · have hev : (fun w ↦ if 0 ≤ w.im then F w else Fs w) =ᶠ[𝓝 w] F := by
        filter_upwards [hHlo.mem_nhds ⟨hw1, hlt⟩] with z hz
        split_ifs
        · rfl
        · exact (hl hz).symm
      exact (hF w hwr (Or.inr hre)).congr_of_eventuallyEq hev
    · have hev : (fun w ↦ if 0 ≤ w.im then F w else Fs w) =ᶠ[𝓝 w] F := by
        filter_upwards [hHro.mem_nhds ⟨hw1, hgt⟩] with z hz
        split_ifs
        · rfl
        · exact (hrr hz).symm
      exact (hF w hwr (Or.inr hre)).congr_of_eventuallyEq hev
  · have hev : (fun w ↦ if 0 ≤ w.im then F w else Fs w) =ᶠ[𝓝 w] F := by
      filter_upwards [(Complex.continuous_im.tendsto w).eventually (lt_mem_nhds him)] with z hz
      simp [hz.le]
    exact (hF w hwr (Or.inl him)).congr_of_eventuallyEq hev

end Ising3D
