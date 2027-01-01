import Ising.PaperI.ComplexAnalysis.GreenFunctions.ToolsMax
import Ising.PaperI.ComplexAnalysis.GreenFunctions.ToolsHarnack

/-!
# Plane potential theory missing from Mathlib (stage G-T; locked statements)

Tools for Lemma `lem:green` (`manuscript/ising_obstructions_combined.tex` l.2432-2487) and for
the existence of the Green function by Perron's method. Mathlib (rev e62b985) has harmonic
functions (`InnerProductSpace.HarmonicAt`), the mean value property
(`InnerProductSpace.HarmonicOnNhd.circleAverage_eq`), the Poisson formula for harmonic functions
(`InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul`), harmonic = real part of
holomorphic on a ball (`InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`), the
analyticity of the Herglotz-Riesz integral (`analyticOnNhd_circleAverage_herglotzRieszKernel_smul`,
`Mathlib/Analysis/Complex/Poisson.lean`) and maximum modulus
(`Complex.norm_eventually_eq_of_isLocalMax`, `Mathlib/Analysis/Complex/AbsMax.lean`); it lacks
the statements below.

* `combRS_harmonic_eventually_eq_of_isLocalMax`: strong local maximum principle. Route: on a
  ball `u = Re F` with `F` analytic (`exists_analyticOnNhd_ball_re_eq`), `‖exp F‖ = exp u` has a
  local maximum, `Complex.norm_eventually_eq_of_isLocalMax`.
* `combRS_harmonic_le_zero_of_finite`: maximum principle on a bounded open set with finitely
  many exceptional points where `u` is bounded above. Route: `u + δ log (|p| / M)` with
  `p z = Π_{e ∈ E ∩ U} (z - e)` and `|p| ≤ M` on `U`; maximise on the compact closure of a
  superlevel set, then maximise `Re z` on the set of maximum points and use the strong principle;
  `δ → 0`.
* `combRS_harnack_disc`: Harnack inequality `v(z₁) ≤ 64 v(z₂)` on `closedBall c (ρ/4)`. Route:
  the Poisson formula with the kernel bounds `(ρ - s)/(ρ + s) ≤ P ≤ (ρ + s)/(ρ - s)` and the mean
  value property give `v(z₁) ≤ (5/3) v(c) ≤ (25/9) v(z₂)`.
* `combRS_harmonic_removable`: a bounded harmonic function on a punctured disc extends
  harmonically. Route: Poisson integral `P` of `u` on the circle of radius `ρ/2`; `± (u - P)` and
  `combRS_harmonic_le_zero_of_finite` with `E = {c}`.
* `combRS_poisson_harmonic`, `combRS_poisson_tendsto`: the Dirichlet problem on a disc. Route:
  real part of the Herglotz-Riesz integral (analytic in `w`); boundary continuity by the
  approximate-identity property of the Poisson kernel (`poissonKernel` is positive, has average
  `1` — the Poisson formula for the constant `1` — and is `≤ 4 (r² - |w - c|²)/δ²` away from
  the `δ`-neighbourhood of `ζ`).
* `combRS_harnack_monotone`: Harnack's principle for increasing sequences. Route: the Harnack
  upper bound for `u_k - u_0 ≥ 0` gives uniform bounds on smaller discs; the limit has the
  Poisson representation on small circles (dominated convergence), hence is harmonic.

The general lemmas are proved in `CombRSToolsPoisson.lean`, `CombRSToolsMax.lean` and
`CombRSToolsHarnack.lean`.
-/

open Filter Topology Metric
open scoped ContDiff

namespace Ising3D

noncomputable section

/-- **Strong local maximum principle.** A function harmonic near `z` with a local maximum at `z`
is constant near `z`. -/
theorem combRS_harmonic_eventually_eq_of_isLocalMax {u : ℂ → ℝ} {z : ℂ}
    (hu : InnerProductSpace.HarmonicAt u z) (hmax : IsLocalMax u z) :
    ∀ᶠ w in 𝓝 z, u w = u z := by
  exact combRS_tools_eventually_eq_of_isLocalMax hu hmax

/-- **Maximum principle with finitely many exceptional points.** Let `U ⊆ ℂ` be bounded and open,
`E` finite, `u` harmonic on `U \ E` and bounded above near every point of `E ∩ U`, with
`limsup u ≤ 0` at every frontier point of `U` (approach from `U \ E`). Then `u ≤ 0` on `U \ E`.
(Used for the fibre-sum identity, repair of l.2451-2454.) -/
theorem combRS_harmonic_le_zero_of_finite {U : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {E : Set ℂ} (hE : E.Finite) {u : ℂ → ℝ}
    (hu : ∀ z ∈ U \ E, InnerProductSpace.HarmonicAt u z)
    (hbdd : ∀ e ∈ E ∩ U, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] e, u z ≤ C)
    (hbd : ∀ ζ ∈ frontier U, ∀ ε > 0, ∀ᶠ z in 𝓝[U \ E] ζ, u z < ε) :
    ∀ z ∈ U \ E, u z ≤ 0 := by
  exact combRS_tools_le_zero_of_finite hU hUb hE hu hbdd hbd

/-- **Harnack inequality on a disc** (l.2460-2462). A nonnegative function harmonic near
`closedBall c ρ` satisfies `v z₁ ≤ 64 v z₂` for `z₁, z₂ ∈ closedBall c (ρ/4)`. -/
theorem combRS_harnack_disc {v : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v (closedBall c ρ))
    (hpos : ∀ z ∈ closedBall c ρ, 0 ≤ v z) {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ closedBall c (ρ / 4)) (h₂ : z₂ ∈ closedBall c (ρ / 4)) :
    v z₁ ≤ 64 * v z₂ := by
  exact combRS_tools_harnack_disc hv hpos h₁ h₂

/-- **Removable singularity for bounded harmonic functions.** A function harmonic and bounded on
the punctured disc `0 < |z - c| < ρ` agrees there with a function harmonic on the whole disc.
(Used at the pole of the Perron solution: `g + log |π|` is bounded near `p`.) -/
theorem combRS_harmonic_removable {u : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hu : ∀ z ∈ ball c ρ, z ≠ c → InnerProductSpace.HarmonicAt u z)
    (hb : ∃ C : ℝ, ∀ z ∈ ball c ρ, z ≠ c → |u z| ≤ C) :
    ∃ v : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd v (ball c ρ) ∧
      ∀ z ∈ ball c ρ, z ≠ c → v z = u z := by
  obtain ⟨C, hC⟩ := hb
  rcases le_or_gt ρ 0 with hρ | hρ
  · refine ⟨u, fun z hz ↦ ?_, fun z _ _ ↦ rfl⟩
    rw [ball_eq_empty.2 hρ] at hz
    exact absurd hz (Set.notMem_empty z)
  set r : ℝ := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrρ : r < ρ := by linarith
  have hsph : ∀ ζ ∈ sphere c r, ζ ∈ ball c ρ ∧ ζ ≠ c := by
    intro ζ hζ
    refine ⟨sphere_subset_ball hrρ hζ, ?_⟩
    rintro rfl
    rw [mem_sphere, dist_self] at hζ
    linarith
  have hucont : ContinuousOn u (sphere c r) := fun ζ hζ ↦
    (hu ζ (hsph ζ hζ).1 (hsph ζ hζ).2).1.continuousAt.continuousWithinAt
  set P : ℂ → ℝ := combRS_poisson u c r with hP
  have hPh : InnerProductSpace.HarmonicOnNhd P (ball c r) :=
    combRS_tools_poisson_harmonic (hucont.circleIntegrable hr0.le)
  have hcmp : ∀ σ : ℝ, |σ| ≤ 1 → ∀ z ∈ ball c r \ {c}, σ * (u z - P z) ≤ 0 := by
    intro σ hσ
    refine combRS_tools_le_zero_of_finite (u := fun z ↦ σ * (u z - P z)) isOpen_ball
      isBounded_ball (Set.finite_singleton c) ?_ ?_ ?_
    · intro z hz
      have hzρ : z ∈ ball c ρ := ball_subset_ball hrρ.le hz.1
      have h1 := ((hu z hzρ hz.2).sub (hPh z hz.1)).const_smul (c := σ)
      exact h1
    · rintro e ⟨he, -⟩
      rw [Set.mem_singleton_iff] at he
      subst he
      have hPc : ContinuousAt P e := (hPh e (mem_ball_self hr0)).1.continuousAt
      refine ⟨C + |P e| + 1, ?_⟩
      have h1 : ∀ᶠ z in 𝓝 e, |P z - P e| < 1 := by
        filter_upwards [hPc.eventually (ball_mem_nhds (P e) one_pos)] with z hz
        rwa [Real.dist_eq] at hz
      have h2 : ∀ᶠ z in 𝓝[≠] e, z ∈ ball e ρ :=
        nhdsWithin_le_nhds (ball_mem_nhds e hρ)
      filter_upwards [nhdsWithin_le_nhds h1, h2, self_mem_nhdsWithin] with z hz1 hz2 hz3
      have h3 := hC z hz2 hz3
      have h4 : σ * (u z - P z) ≤ |u z - P z| := by
        calc σ * (u z - P z) ≤ |σ * (u z - P z)| := le_abs_self _
          _ = |σ| * |u z - P z| := abs_mul _ _
          _ ≤ 1 * |u z - P z| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
          _ = |u z - P z| := one_mul _
      have h5 := abs_sub (u z) (P z)
      have h6 := abs_sub_abs_le_abs_sub (P z) (P e)
      linarith
    · intro ζ hζ ε hε
      rw [frontier_ball c hr0.ne'] at hζ
      have huc : Tendsto u (𝓝[ball c r \ {c}] ζ) (𝓝 (u ζ)) :=
        (hu ζ (hsph ζ hζ).1 (hsph ζ hζ).2).1.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hPt : Tendsto P (𝓝[ball c r \ {c}] ζ) (𝓝 (u ζ)) :=
        (combRS_tools_poisson_tendsto hr0 hucont hζ).mono_left
          (nhdsWithin_mono _ Set.sdiff_subset)
      have hT := (huc.sub hPt).const_mul σ
      rw [sub_self, mul_zero] at hT
      exact hT.eventually (gt_mem_nhds hε)
  set v : ℂ → ℝ := fun z ↦ if z = c then P c else u z with hv
  refine ⟨v, fun z hz ↦ ?_, fun z _ hzc ↦ by simp only [v, hzc, ite_false]⟩
  by_cases hzc : z = c
  · subst hzc
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hPh z (mem_ball_self hr0))
    filter_upwards [ball_mem_nhds z hr0] with y hy
    by_cases hyc : y = z
    · simp only [v, hyc, ite_true]
    · simp only [v, hyc, ite_false]
      have h1 := hcmp 1 (by simp) y ⟨hy, hyc⟩
      have h2 := hcmp (-1) (by simp) y ⟨hy, hyc⟩
      linarith
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hu z hz hzc)
    filter_upwards [isOpen_ne.mem_nhds hzc] with y hy
    simp only [v, hy, ite_false]

/-- **Dirichlet problem on a disc, interior.** The Poisson integral of a function continuous on
the circle `|ζ - c| = r` is harmonic in the open disc. -/
theorem combRS_poisson_harmonic {φ : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hφ : ContinuousOn φ (sphere c r)) :
    InnerProductSpace.HarmonicOnNhd (combRS_poisson φ c r) (ball c r) := by
  exact combRS_tools_poisson_harmonic (hφ.circleIntegrable hr.le)

/-- **Dirichlet problem on a disc, boundary values.** The Poisson integral of a function
continuous on the circle tends to the boundary value at every point of the circle. -/
theorem combRS_poisson_tendsto {φ : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hφ : ContinuousOn φ (sphere c r)) {ζ : ℂ} (hζ : ζ ∈ sphere c r) :
    Tendsto (combRS_poisson φ c r) (𝓝[ball c r] ζ) (𝓝 (φ ζ)) := by
  exact combRS_tools_poisson_tendsto hr hφ hζ

/-- **Harnack's principle.** An increasing sequence of harmonic functions on a disc, bounded at
the centre, converges pointwise on the disc to a harmonic function. -/
theorem combRS_harnack_monotone {u : ℕ → ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hu : ∀ k, InnerProductSpace.HarmonicOnNhd (u k) (ball c ρ))
    (hmono : ∀ k, ∀ z ∈ ball c ρ, u k z ≤ u (k + 1) z)
    (hbdd : ∃ C : ℝ, ∀ k, u k c ≤ C) :
    ∃ U : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd U (ball c ρ) ∧
      ∀ z ∈ ball c ρ, Tendsto (fun k ↦ u k z) atTop (𝓝 (U z)) := by
  exact combRS_tools_harnack_monotone hu hmono hbdd

end

end Ising3D
