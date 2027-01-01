import Ising.Shared.Criticality.Susceptibility.Limit

/-!
# Analyticity of the susceptibility at a coupling of finite susceptibility

Let `0 < β₀` with `Σ_x ⟨σ_0 σ_x⟩_{β₀} < ∞`. The Ott expansion in the coupling and the field
(`ottField_zeroFree`) gives a polydisc `‖z‖, ‖w‖ < ε` free of zeros of the partition functions of
the cubes of side `N s`, hence a uniform bound `136 / ε` on the complex finite-volume
susceptibilities `suscFin Λ_N (β₀ + z)` for `‖z‖ < ε / 2` (`suscFin_norm_le`). Therefore:

* `suscAnalytic_summable_twoPoint_add`: the two-point function is summable at every real
  coupling `β₀ + h` with `|h| < δ`, for some `δ > 0` (the bound at real couplings and
  `summable_twoPoint_of_suscFinReal_le`); in particular the set of couplings of finite
  susceptibility is open to the right (`suscAnalytic_summable_twoPoint_right`);
* `susceptibility_analyticAt`: the susceptibility is real-analytic at `β₀` (the finite-volume
  susceptibilities converge on the real diameter, `tendsto_suscFinReal`, and the Vitali-type
  theorem `ottLimit_analyticAt_of_tendsto_re` applies).

The hypothesis is summability AT `β₀`; no comparison with the critical coupling is used.
-/

open Filter Topology

namespace Ising3D

/-- The cubes of side `N s` (`N, s ≥ 1`) are nonempty. -/
theorem suscAnalytic_cube_nonempty {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    (box ![N * s, N * s, N * s]).Nonempty := by
  rw [← Finset.card_pos, card_box]
  have h : 0 < N * s := Nat.mul_pos hN hs
  exact Nat.mul_pos (Nat.mul_pos h h) h

/-- A box has at most three bonds per site. -/
theorem suscAnalytic_card_bonds_le (L : Fin 3 → ℕ) :
    (bonds (box L)).card ≤ 3 * (box L).card := by
  rw [card_box]
  exact card_bonds_box_le_three_mul L

/-- **Analyticity and local summability, combined.** For `0 < β₀` with summable two-point
function there is `δ > 0` such that the two-point function is summable at `β₀ + h` for all real
`|h| < δ`, and the susceptibility is real-analytic at `β₀`. -/
theorem suscAnalytic_main {β₀ : ℝ} (hβ : 0 < β₀) (hχ : Summable (twoPoint β₀)) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ → Summable (twoPoint (β₀ + h))) ∧
      AnalyticAt ℝ susceptibility β₀ := by
  obtain ⟨ε, s, hε, hs, hzero⟩ := ottField_zeroFree hβ hχ
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ → ℂ,
      g = fun N z ↦ suscFin (box ![N * s, N * s, N * s]) ((β₀ : ℂ) + z) := ⟨_, rfl⟩
  have hdiff : ∀ N : ℕ, 1 ≤ N → DifferentiableOn ℂ (g N) (Metric.ball 0 ε) := by
    intro N hN
    rw [hg]
    exact suscFin_differentiableOn (suscAnalytic_cube_nonempty hN hs)
      fun z hz ↦ hzero N hN z 0 hz (by simpa using hε)
  have hbound : ∀ N : ℕ, 1 ≤ N → ∀ z : ℂ, ‖z‖ < ε / 2 → ‖g N z‖ ≤ 136 / ε := by
    intro N hN z hz
    rw [hg]
    exact suscFin_norm_le (suscAnalytic_cube_nonempty hN hs) (suscAnalytic_card_bonds_le _) hε
      (hzero N hN) hz
  have hreal : ∀ (N : ℕ) (h : ℝ),
      g N (h : ℂ) = (suscFinReal (box ![N * s, N * s, N * s]) (β₀ + h) : ℂ) := by
    intro N h
    rw [hg, ← suscFin_ofReal]
    push_cast
    rfl
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / 2) β₀ := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (half_pos hε) hβ
  have hδε : δ ≤ ε / 2 := hδdef ▸ min_le_left _ _
  have hδβ : δ ≤ β₀ := hδdef ▸ min_le_right _ _
  have hB := ottLimit_tendsto_cube hs
  -- summability on the real diameter
  have hsum : ∀ h : ℝ, |h| < δ → Summable (twoPoint (β₀ + h)) := by
    intro h hh
    have hβh : 0 ≤ β₀ + h := by linarith [(abs_lt.1 hh).1]
    refine (summable_twoPoint_of_suscFinReal_le (M := 136 / ε) hβh hB ?_).1
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 := hbound N hN (h : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith)
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  refine ⟨⟨δ, hδ, hsum⟩, ?_⟩
  -- analyticity
  have hsub : Metric.ball (0 : ℂ) δ ⊆ Metric.ball 0 ε := Metric.ball_subset_ball (by linarith)
  refine ottLimit_analyticAt_of_tendsto_re (M := 136 / ε) hδ g
    ((eventually_ge_atTop 1).mono fun N hN ↦ (hdiff N hN).mono hsub)
    ((eventually_ge_atTop 1).mono fun N hN z hz ↦ hbound N hN z (by
      rw [mem_ball_zero_iff] at hz
      linarith)) fun h hh ↦ ?_
  have hβh : 0 ≤ β₀ + h := by linarith [(abs_lt.1 hh).1]
  have ht := (tendsto_suscFinReal hβh (hsum h hh)).comp hB
  refine ht.congr fun N ↦ ?_
  rw [hreal, Complex.ofReal_re]
  rfl

/-- **Local summability.** If `0 < β₀` and the two-point function at `β₀` is summable, then it
is summable at all couplings `β₀ + h`, `|h| < δ`, for some `δ > 0`. -/
theorem suscAnalytic_summable_twoPoint_add {β₀ : ℝ} (hβ : 0 < β₀)
    (hχ : Summable (twoPoint β₀)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ → Summable (twoPoint (β₀ + h)) :=
  (suscAnalytic_main hβ hχ).1

/-- **Right-openness of the set of couplings of finite susceptibility.** If `0 < β₀` and the
two-point function at `β₀` is summable, then it is summable on `[β₀, β₀ + δ)` for some
`δ > 0`. -/
theorem suscAnalytic_summable_twoPoint_right {β₀ : ℝ} (hβ : 0 < β₀)
    (hχ : Summable (twoPoint β₀)) :
    ∃ δ > 0, ∀ h ∈ Set.Ico (0 : ℝ) δ, Summable (twoPoint (β₀ + h)) := by
  obtain ⟨δ, hδ, hsum⟩ := suscAnalytic_summable_twoPoint_add hβ hχ
  exact ⟨δ, hδ, fun h hh ↦ hsum h (by rw [abs_of_nonneg hh.1]; exact hh.2)⟩

/-- **Analyticity of the susceptibility.** If `0 < β₀` and the two-point function at `β₀` is
summable, the susceptibility `χ(β) = Σ_x ⟨σ_0 σ_x⟩_β` is real-analytic at `β₀`. -/
theorem susceptibility_analyticAt {β₀ : ℝ} (hβ : 0 < β₀) (hχ : Summable (twoPoint β₀)) :
    AnalyticAt ℝ susceptibility β₀ :=
  (suscAnalytic_main hβ hχ).2

end Ising3D
