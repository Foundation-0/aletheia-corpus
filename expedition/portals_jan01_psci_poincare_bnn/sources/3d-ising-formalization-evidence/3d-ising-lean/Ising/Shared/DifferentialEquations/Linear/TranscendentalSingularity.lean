import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.Arithmetic.Integrality.DescentRat
import Ising.Shared.DifferentialEquations.Linear.ODEOfFormal
import Ising.Shared.DifferentialEquations.Linear.ODETaylorBound
import Ising.Shared.Analysis.Convergence.AnalyticExtension

/-!
# A D-finite rational power series has no transcendental real singular point (Route 2A)

The reduction "a genuine singularity of the high-temperature germ at a transcendental point
implies non-D-finiteness" of the handoff (`ROUTES.md`, Route 2, sufficient claim A; `D8` of the
package), for an arbitrary power series with rational coefficients.
-/

open scoped Polynomial

namespace Ising3D

/-- Let `P ∈ ℚ⟦t⟧` and let `g` be a real-analytic continuation of `P` along `[0, s)` (analytic
near `[0, s)`, with Taylor series `P` at `0`) that cannot be continued analytically through `s`.
If `s` is transcendental, then `P` is not D-finite. -/
theorem not_isDFinite_of_transcendental_singularity (P : PowerSeries ℚ) (s : ℝ) (hs0 : 0 < s)
    (hs : Transcendental ℚ s) (g : ℝ → ℝ) (hg : AnalyticOnNhd ℝ g (Set.Ico 0 s))
    (hgerm : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ ((PowerSeries.coeff n P : ℚ) : ℝ)) 0)
    (hsing : ¬ ∃ g' : ℝ → ℝ, AnalyticOnNhd ℝ g' (Set.Icc 0 s) ∧ Set.EqOn g' g (Set.Ico 0 s)) :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) P) := by
  intro hD
  obtain ⟨q, hq0, hq⟩ := exists_rat_annihilator P hD
  have hne : q.support.Nonempty := Finsupp.support_nonempty_iff.mpr hq0
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = q.support.max' hne := ⟨_, rfl⟩
  have hqr : q r ≠ 0 := Finsupp.mem_support_iff.mp (hr ▸ q.support.max'_mem hne)
  have hsupp : ∀ i ∈ q.support, i ≤ r := fun i hi ↦ hr ▸ q.support.le_max' i hi
  -- The leading coefficient does not vanish at the transcendental point `s`.
  have has : ((q r).map (algebraMap ℚ ℝ)).eval s ≠ 0 := by
    rw [Polynomial.eval_map_algebraMap]
    exact fun h ↦ hs ⟨q r, hqr, h⟩
  have hcont : ContinuousAt (fun t ↦ ((q r).map (algebraMap ℚ ℝ)).eval t) s :=
    (Polynomial.continuous _).continuousAt
  obtain ⟨η₀, hη₀, hη₀'⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne has)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₀ / 2) (s / 2) := ⟨_, rfl⟩
  have hηpos : 0 < η := hη ▸ lt_min (half_pos hη₀) (half_pos hs0)
  have hη₁ : η ≤ η₀ / 2 := hη ▸ min_le_left _ _
  have hη₂ : η ≤ s / 2 := hη ▸ min_le_right _ _
  have hlead : ∀ t ∈ Set.Icc (s - η) s, ((q r).map (algebraMap ℚ ℝ)).eval t ≠ 0 := by
    intro t ht
    apply hη₀'
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  -- The differential equation on `[0, s)`, as a sum over `range (r + 1)`.
  have hode : ∀ t ∈ Set.Ico 0 s, ∑ i ∈ Finset.range (r + 1),
      ((q i).map (algebraMap ℚ ℝ)).eval t * iteratedDeriv i g t = 0 := by
    intro t ht
    rw [← ode_of_formal_annihilator P q hq g s hg hgerm t ht]
    symm
    apply Finset.sum_subset
    · exact fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hsupp i hi))
    · intro i _ hi
      simp [Finsupp.notMem_support_iff.mp hi]
  obtain ⟨B, hB, hbound⟩ :=
    exists_taylor_bound_of_ode (fun i ↦ (q i).map (algebraMap ℚ ℝ)) r (s - η) s hlead
  have hIoo : Set.Ioo (s - η) s ⊆ Set.Ico 0 s := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hbd : ∀ t₁ ∈ Set.Ioo (s - η) s, ∃ C : ℝ, ∀ n : ℕ,
      |iteratedDeriv n g t₁| / (n.factorial : ℝ) ≤ C * B ^ n := by
    intro t₁ ht₁
    apply hbound g t₁ (Set.Ioo_subset_Icc_self ht₁)
    filter_upwards [Ioo_mem_nhds ht₁.1 ht₁.2] with t ht
    exact ⟨hg t (hIoo ht), hode t (hIoo ht)⟩
  obtain ⟨G, hG, ε, hε, hGg⟩ :=
    exists_analyticAt_extension g s η B hηpos hB (hg.mono hIoo) hbd
  -- Glue `g` on `(-∞, s)` with the extension `G` on `[s, ∞)`.
  apply hsing
  refine ⟨fun t ↦ if t < s then g t else G t, ?_, ?_⟩
  · intro t ht
    rcases lt_or_eq_of_le ht.2 with hts | hts
    · have heq : g =ᶠ[nhds t] fun y ↦ if y < s then g y else G y := by
        filter_upwards [Iio_mem_nhds hts] with y hy
        simp [Set.mem_Iio.mp hy]
      exact (hg t ⟨ht.1, hts⟩).congr heq
    · rw [hts]
      have heq : G =ᶠ[nhds s] fun y ↦ if y < s then g y else G y := by
        filter_upwards [Ioi_mem_nhds (show s - ε < s by linarith)] with y hy
        by_cases hys : y < s
        · simp [hys, hGg ⟨Set.mem_Ioi.mp hy, hys⟩]
        · simp [hys]
      exact hG.congr heq
  · intro t ht
    simp [ht.2]

/-- **Route 2A for the 3D Ising series.** If the isotropic high-temperature series `p` has a
real-analytic continuation `g` along `[0, s)` that cannot be continued analytically through `s`
(for `s = t_c` this is the handoff's `H-sing_L`), and `s` is transcendental (`H-ρ′`), then `p` is
not D-finite. Both hypotheses are open for the 3D Ising model. -/
theorem isotropicSeries_not_isDFinite_of_transcendental_singularity (s : ℝ) (hs0 : 0 < s)
    (hs : Transcendental ℚ s) (g : ℝ → ℝ) (hg : AnalyticOnNhd ℝ g (Set.Ico 0 s))
    (hgerm : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)) 0)
    (hsing : ¬ ∃ g' : ℝ → ℝ, AnalyticOnNhd ℝ g' (Set.Icc 0 s) ∧ Set.EqOn g' g (Set.Ico 0 s)) :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) :=
  not_isDFinite_of_transcendental_singularity isotropicSeries s hs0 hs g hg hgerm hsing

end Ising3D
