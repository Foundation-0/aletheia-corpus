import Ising.PaperI.ComplexAnalysis.GreenFunctions.Symmetry

/-!
# The Harnack chain of Lemma `lem:green` at the fibre points (tex l.2460-2473)

`manuscript/ising_obstructions_combined.tex`, l.2460-2473 (proof of Lemma `lem:green`, audit
entry GNp2/GREEN CHAIN, steps (D4)-(D7)). The tex fixes a coordinate circle `C_ε` about `p`,
puts it together with the other points `p_1, …, p_l` of the fibre `π⁻¹(0)` into a connected,
relatively compact open subset of `S \ {p}`, and derives from the Harnack inequality, the mean
value property and eq. `eq:greenfiber` (in its form after the symmetry of the Green function)
the lower bound `r_R ≥ c log R - C` with `c = (1 + Σ e_i C_i)⁻¹`. This file states the chain
at the points `p_i` as the tex writes it.

Proved here:
* `combQ2X_green_domain`: the Harnack domain of l.2460-2461;
* `combQ2X_green_harnack_chain`: every displayed line of l.2462-2472, with constants `C_i > 0`
  and `R₀` independent of `R` and of the Green function;
* `combQ2X_green_lower_explicit`: `r_R ≥ c log R - C` with the explicit `c = (1 + Σ e_i C_i)⁻¹`.

## Route

* The coordinate: `combRS_green_mean` gives `δ > 0` and the local inverse `s` of `π` at `p` on
  `|z| < δ`, together with the mean value identity `avg_ε (g ∘ s) = r - log ε` for `ε < δ` and
  large `R`.
* The domain: `Ω = S_{R₀} \ {p}` with `R₀ ≥ max(R_c, δ, 1)`; it is open, connected for
  `R₀ ≥ R_c` (`combRS_sublevel_diff_connected`), its closure lies in the compact set
  `π⁻¹(|z| ≤ R₀)` (properness), it contains `C_ε` (`|π| = ε < δ`) and the `p_i` (`π = 0`), and
  `Ω ⊆ S_R` for `R ≥ R₀`.
* Harnack: `K = (π⁻¹(0) \ {p}) ∪ s(|z| = ε)` is compact (a finite set and the image of a
  circle) and `K ⊆ Ω`; `combRS_harnack_compact` gives one `C > 0` with `v a ≤ C v b` on `K` for
  every positive harmonic `v` on `Ω`; for `R ≥ R₀` the Green function `g_R(·, p)` is such a `v`.
  The constants `C_i` are all taken equal to this `C` (the tex only needs some `C_i`
  independent of `R`).
* Averaging `g(p_i) ≤ C g(s z)` over `|z| = ε` gives `g(p_i) ≤ C avg_ε (g ∘ s) = C (r - log ε)`.
* `combQX_greenfiber_sym` (`log R = r + Σ e_i g(p_i)`) and `e_i ≥ 0` give
  `log R ≤ r + Σ e_i C_i (r - log ε)`; with `A = Σ e_i C_i ≥ 0` this is
  `log R + A log ε ≤ (1 + A) r`, and dividing by `1 + A > 0` gives the last two displays.
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

/-- **The Harnack domain** (l.2460-2461). In the coordinate `z = π` at `p` (local inverse `s` of
`π` on `|z| < δ`), for every coordinate circle `C_ε = s(|z| = ε)`, `0 < ε < δ`, there is a
connected, relatively compact open subset `Ω` of `S \ {p}` containing `C_ε` and the points
`p_1, …, p_l` of `π⁻¹(0) \ {p}`, and `Ω ⊆ S_R` for all sufficiently large `R`. -/
theorem combQ2X_green_domain (hπ : combRS_CoverData π p) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s : ℂ → S, s 0 = p ∧
      (∀ z ∈ ball (0 : ℂ) δ, π (s z) = z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s z) ∧
      ∀ ε : ℝ, 0 < ε → ε < δ → ∃ Ω : Set S, IsOpen Ω ∧ IsConnected Ω ∧
        IsCompact (closure Ω) ∧ p ∉ Ω ∧ s '' sphere (0 : ℂ) ε ⊆ Ω ∧ π ⁻¹' {0} \ {p} ⊆ Ω ∧
        ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → Ω ⊆ combRS_sublevel π R := by
  obtain ⟨δ, hδ, s, hs0, hs, -, -⟩ := combRS_green_mean hπ
  refine ⟨δ, hδ, s, hs0, hs, fun ε hε0 hεδ ↦ ?_⟩
  obtain ⟨Rc, hRc⟩ := combRS_sublevel_diff_connected hπ
  set R₁ : ℝ := max Rc δ with hR₁
  have hsph : sphere (0 : ℂ) ε ⊆ ball 0 δ :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hεδ)
  have hsub : combRS_sublevel π R₁ \ {p} ⊆ π ⁻¹' closedBall (0 : ℂ) R₁ :=
    fun q hq ↦ ball_subset_closedBall hq.1
  refine ⟨combRS_sublevel π R₁ \ {p},
    (isOpen_ball.preimage hπ.holo.continuous).sdiff isClosed_singleton,
    hRc R₁ (le_max_left _ _),
    (hπ.proper.isCompact_preimage (isCompact_closedBall _ _)).of_isClosed_subset
      isClosed_closure (closure_minimal hsub
        (isClosed_closedBall.preimage hπ.holo.continuous)),
    fun h ↦ h.2 rfl, ?_, ?_, R₁, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ = ε := by simpa using hz
    refine ⟨?_, fun hzp ↦ ?_⟩
    · simp only [combRS_sublevel, Set.mem_preimage, mem_ball_zero_iff, (hs z (hsph hz)).1]
      rw [hz']
      exact hεδ.trans_le (le_max_right _ _)
    · have h := (hs z (hsph hz)).1
      rw [Set.mem_singleton_iff.1 hzp, hπ.over0] at h
      rw [← h, norm_zero] at hz'
      exact hε0.ne hz'
  · rintro q ⟨hq, hqp⟩
    refine ⟨?_, hqp⟩
    simp only [combRS_sublevel, Set.mem_preimage, mem_ball_zero_iff]
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hq
    rw [hq, norm_zero]
    exact hδ.trans_le (le_max_right _ _)
  · rintro R hR q ⟨hq, -⟩
    simp only [combRS_sublevel, Set.mem_preimage, mem_ball_zero_iff] at hq ⊢
    exact hq.trans_le hR

/-- **The Harnack chain of Lemma `lem:green` as written** (l.2460-2473). In the coordinate
`z = π` at `p` (local inverse `s` of `π` on `|z| < δ`), fix a coordinate circle
`C_ε = s(|z| = ε)`, `0 < ε < δ`. There are constants `C_i > 0` (`Cc q₀`, one for each point
`q₀ = p_i` of `π⁻¹(0) \ {p}`) and `R₀`, all independent of `R`, such that for every `R ≥ R₀`
and every Green function `g = g_R(·, p)` of `S_R` with pole `p` and regular part `r = r_R`:

* `g_R(p_i, p) ≤ C_i g_R(q, p)` for `q ∈ C_ε` (l.2462);
* `g_R(p_i, p) ≤ C_i · (1/2π) ∫₀^{2π} g_R(q_θ, p) dθ` (l.2463), and the mean value is
  `r_R - log ε` (l.2465), so `g_R(p_i, p) ≤ C_i (r_R - log ε)`;
* `log R ≤ r_R + Σ_i e_i C_i (r_R - log ε)` (l.2469);
* `r_R ≥ (log R + Σ_i e_i C_i log ε) / (1 + Σ_i e_i C_i) = c log R - C` with the explicit
  constants `c = (1 + Σ_i e_i C_i)⁻¹ > 0` and `C = -c Σ_i e_i C_i log ε` (l.2470-2472).

The sums are over `π⁻¹(0) \ {p}` and `e_i = combQX_ramIdx π p_i`. -/
theorem combQ2X_green_harnack_chain (hπ : combRS_CoverData π p) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s : ℂ → S, s 0 = p ∧
      (∀ z ∈ ball (0 : ℂ) δ, π (s z) = z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s z) ∧
      ∀ ε : ℝ, 0 < ε → ε < δ → ∃ Cc : S → ℝ, (∀ q₀, 0 < Cc q₀) ∧ ∃ R₀ : ℝ,
        ∀ R : ℝ, R₀ ≤ R → ∀ (g : S → ℝ) (r : ℝ), combRS_IsGreenFn π p R g r →
          (∀ q₀ ∈ π ⁻¹' {0} \ {p}, ∀ z ∈ sphere (0 : ℂ) ε, g q₀ ≤ Cc q₀ * g (s z)) ∧
          (∀ q₀ ∈ π ⁻¹' {0} \ {p}, g q₀ ≤ Cc q₀ * Real.circleAverage (g ∘ s) 0 ε) ∧
          Real.circleAverage (g ∘ s) 0 ε = r - Real.log ε ∧
          (∀ q₀ ∈ π ⁻¹' {0} \ {p}, g q₀ ≤ Cc q₀ * (r - Real.log ε)) ∧
          Real.log R ≤ r + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p},
            (combQX_ramIdx π q₀ : ℝ) * Cc q₀ * (r - Real.log ε) ∧
          (Real.log R + (∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * Cc q₀) *
              Real.log ε) /
            (1 + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * Cc q₀) ≤ r ∧
          (1 + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * Cc q₀)⁻¹ * Real.log R -
            -((1 + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * Cc q₀)⁻¹ *
              ((∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * Cc q₀) *
                Real.log ε)) ≤ r := by
  obtain ⟨δ, hδ, s, hs0, hs, R₁, hmean⟩ := combRS_green_mean hπ
  refine ⟨δ, hδ, s, hs0, hs, fun ε hε0 hεδ ↦ ?_⟩
  obtain ⟨Rc, hRc⟩ := combRS_sublevel_diff_connected hπ
  obtain ⟨d, hd⟩ := hπ.finDeg
  set F : Set S := π ⁻¹' {0} \ {p} with hFdef
  have hF : F.Finite := (Set.finite_of_encard_le_coe (hd 0)).subset Set.sdiff_subset
  set R₀ : ℝ := max (max Rc R₁) (max 1 δ) with hR₀
  set Ω : Set S := combRS_sublevel π R₀ \ {p} with hΩ
  have hsph : sphere (0 : ℂ) ε ⊆ ball 0 δ :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hεδ)
  have hsc : ContinuousOn s (sphere 0 ε) := fun z hz ↦
    (hs z (hsph hz)).2.continuousAt.continuousWithinAt
  have hΩo : IsOpen Ω := (isOpen_ball.preimage hπ.holo.continuous).sdiff isClosed_singleton
  have hΩc : IsConnected Ω := hRc R₀ ((le_max_left _ _).trans (le_max_left _ _))
  have hKc : IsCompact (F ∪ s '' sphere (0 : ℂ) ε) :=
    hF.isCompact.union ((isCompact_sphere 0 ε).image_of_continuousOn hsc)
  have hKΩ : F ∪ s '' sphere (0 : ℂ) ε ⊆ Ω := by
    rintro q (⟨hq, hqp⟩ | ⟨z, hz, rfl⟩)
    · refine ⟨?_, hqp⟩
      simp only [combRS_sublevel, Set.mem_preimage, mem_ball_zero_iff]
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hq
      rw [hq, norm_zero]
      exact one_pos.trans_le ((le_max_left _ _).trans (le_max_right _ _))
    · have hz' : ‖z‖ = ε := by simpa using hz
      refine ⟨?_, fun hzp ↦ ?_⟩
      · simp only [combRS_sublevel, Set.mem_preimage, mem_ball_zero_iff, (hs z (hsph hz)).1]
        rw [hz']
        exact hεδ.trans_le ((le_max_right _ _).trans (le_max_right _ _))
      · have h := (hs z (hsph hz)).1
        rw [Set.mem_singleton_iff.1 hzp, hπ.over0] at h
        rw [← h, norm_zero] at hz'
        exact hε0.ne hz'
  obtain ⟨C, hC, hH⟩ := combRS_harnack_compact hΩo hΩc hKc hKΩ
  refine ⟨fun _ ↦ C, fun _ ↦ hC, R₀, fun R hR g r hg ↦ ?_⟩
  have hR1 : (1 : ℝ) ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRpos : 0 < R := one_pos.trans_le hR1
  have hmean' := hmean R (((le_max_right _ _).trans (le_max_left _ _)).trans hR) g r hg ε
    hε0 hεδ
  have hsym := combQX_greenfiber_sym hπ hRpos hg
  obtain ⟨hharm, hpos, -, -⟩ := hg
  have hΩR : Ω ⊆ combRS_sublevel π R \ {p} := by
    rintro q ⟨hq, hqp⟩
    refine ⟨?_, hqp⟩
    simp only [combRS_sublevel, Set.mem_preimage, mem_ball_zero_iff] at hq ⊢
    exact hq.trans_le hR
  have hgH : ∀ q ∈ Ω, combRS_MHarmonicAt g q := fun q hq ↦ hharm q (hΩR hq).1 (hΩR hq).2
  have hgP : ∀ q ∈ Ω, 0 < g q := fun q hq ↦ hpos q (hΩR hq).1 (hΩR hq).2
  have hint : CircleIntegrable (g ∘ s) 0 ε := by
    refine ContinuousOn.circleIntegrable' ?_
    rw [abs_of_pos hε0]
    intro z hz
    have hsK : s z ∈ Ω := hKΩ (Or.inr ⟨z, hz, rfl⟩)
    exact ((combRS_continuousAt_of_mharmonicAt (hgH _ hsK)).comp
      (hs z (hsph hz)).2.continuousAt).continuousWithinAt
  have h1 : ∀ q₀ ∈ F, ∀ z ∈ sphere (0 : ℂ) ε, g q₀ ≤ C * g (s z) := fun q₀ hq₀ z hz ↦
    hH g hgH hgP q₀ (Or.inl hq₀) (s z) (Or.inr ⟨z, hz, rfl⟩)
  have h2 : ∀ q₀ ∈ F, g q₀ ≤ C * Real.circleAverage (g ∘ s) 0 ε := by
    intro q₀ hq₀
    have hav : g q₀ / C ≤ Real.circleAverage (g ∘ s) 0 ε := by
      calc g q₀ / C = Real.circleAverage (fun _ ↦ g q₀ / C) 0 ε :=
            (Real.circleAverage_const _ _ _).symm
        _ ≤ Real.circleAverage (g ∘ s) 0 ε := by
          refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hint fun z hz ↦ ?_
          rw [abs_of_pos hε0] at hz
          rw [div_le_iff₀ hC, Function.comp_apply, mul_comm]
          exact h1 q₀ hq₀ z hz
    rw [div_le_iff₀ hC] at hav
    linarith
  have h4 : ∀ q₀ ∈ F, g q₀ ≤ C * (r - Real.log ε) := fun q₀ hq₀ ↦ hmean' ▸ h2 q₀ hq₀
  set A : ℝ := ∑ᶠ q₀ ∈ F, (combQX_ramIdx π q₀ : ℝ) * C with hA
  have hA0 : 0 ≤ A := finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ by positivity
  have h5 : Real.log R ≤ r + ∑ᶠ q₀ ∈ F, (combQX_ramIdx π q₀ : ℝ) * C * (r - Real.log ε) := by
    rw [hsym, finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF]
    refine add_le_add le_rfl (Finset.sum_le_sum fun q₀ hq₀ ↦ ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4 q₀ (hF.mem_toFinset.1 hq₀)) (Nat.cast_nonneg _)
  have hfac : ∑ᶠ q₀ ∈ F, (combQX_ramIdx π q₀ : ℝ) * C * (r - Real.log ε) =
      A * (r - Real.log ε) := by
    rw [hA, finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
      Finset.sum_mul]
  rw [hfac] at h5
  have h6 : (Real.log R + A * Real.log ε) / (1 + A) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨h1, h2, hmean', h4, hfac ▸ h5, h6, ?_⟩
  calc (1 + A)⁻¹ * Real.log R - -((1 + A)⁻¹ * (A * Real.log ε)) =
        (Real.log R + A * Real.log ε) / (1 + A) := by ring
    _ ≤ r := h6

/-- **The lower bound of Lemma `lem:green` with its explicit constant** (l.2470-2472): there
are constants `C_i > 0` at the points `p_i` of `π⁻¹(0) \ {p}` (the Harnack constants of
`combQ2X_green_harnack_chain`) and constants `C`, `R₀` such that, with
`c = (1 + Σ_i e_i C_i)⁻¹ > 0`, every Green function of `S_R` with pole `p` and regular part
`r_R`, `R ≥ R₀`, satisfies `r_R ≥ c log R - C`. -/
theorem combQ2X_green_lower_explicit (hπ : combRS_CoverData π p) :
    ∃ Cc : S → ℝ, (∀ q₀, 0 < Cc q₀) ∧
      0 < (1 + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * Cc q₀)⁻¹ ∧
      ∃ C R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ (g : S → ℝ) (r : ℝ), combRS_IsGreenFn π p R g r →
        (1 + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * Cc q₀)⁻¹ * Real.log R - C ≤
          r := by
  obtain ⟨δ, hδ, s, -, -, hchain⟩ := combQ2X_green_harnack_chain hπ
  obtain ⟨Cc, hCc, R₀, hR₀⟩ := hchain (δ / 2) (half_pos hδ) (half_lt_self hδ)
  set A : ℝ := ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * Cc q₀ with hA
  have hA0 : 0 ≤ A := finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hCc _).le
  refine ⟨Cc, hCc, inv_pos.2 (by positivity), -((1 + A)⁻¹ * (A * Real.log (δ / 2))), R₀,
    fun R hR g r hg ↦ ?_⟩
  exact (hR₀ R hR g r hg).2.2.2.2.2.2

end

end Ising3D
