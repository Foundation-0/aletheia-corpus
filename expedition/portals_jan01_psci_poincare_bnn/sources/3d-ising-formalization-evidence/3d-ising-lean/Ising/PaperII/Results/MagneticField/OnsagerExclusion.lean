import Ising.PaperII.Results.Definitions.ExactSolution
import Ising.PaperII.Results.MagneticField.MagneticOnsager

/-!
# Paper II, revision 84385d0: new results (onsager_exclusion_local, countable_exceptions)

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- **C86 (Theorem `thm:magnetic-onsager` with the local hypotheses of 84385d0).** (06:1035-1042)
"In a neighbourhood of each field value the formula is to hold with single-valued branches of the
logarithms holomorphic jointly in `ξ` and `z` near the fixed tori. Consequently
(eq:excluded-onsager) cannot hold on any nonempty open set of temperatures and fields, even with
arbitrary temperature dependence of the coefficients." Here all the data (`A`, `c_ℓ`, `P_ℓ`, the
branches `Λ_ℓ`) may change from point to point of `U`; C73 requires one data set `R(K)` per
temperature, valid at every point of `U`, so it is weaker than this. -/
theorem onsager_exclusion_local (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hpos : U ⊆ Set.Ioi 0 ×ˢ Set.univ) :
    ¬ ∀ p ∈ U, ∃ R : OnsagerData,
      R.ValidAt ((xiOf (Real.exp (-4 * p.1)) p.2 : ℝ) : ℂ) ∧
      ∀ᶠ h in 𝓝 p.2, ((pressure3D (Real.exp (-4 * p.1)) h : ℝ) : ℂ) =
        R.eval ((xiOf (Real.exp (-4 * p.1)) h : ℝ) : ℂ) := by
  intro hall
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hp
  have hp1 : 0 < p.1 := (hpos hp).1
  obtain ⟨T, hT, htr, hy0, hy1⟩ := Ising3D.p2R_transcendental_temperature (J := 1) one_pos
    (a := 1 / (p.1 + ε)) (b := 1 / p.1) (by positivity)
    (one_div_lt_one_div_of_lt hp1 (by linarith))
  have hT0 : 0 < T := (by positivity : (0 : ℝ) < 1 / (p.1 + ε)).trans hT.1
  have hK1 : p.1 < 1 / T := by
    rw [lt_one_div hp1 hT0]
    exact hT.2
  have hK2 : 1 / T < p.1 + ε := by
    rw [one_div_lt hT0 (by linarith)]
    exact hT.1
  obtain ⟨h₀, hh₀, hdist⟩ : ∃ h₀ : ℝ, h₀ ≠ 0 ∧ |h₀ - p.2| < ε := by
    rcases le_or_gt 0 p.2 with h | h
    · exact ⟨p.2 + ε / 2, by positivity, by rw [abs_lt]; constructor <;> linarith⟩
    · exact ⟨p.2 - ε / 2, by linarith, by rw [abs_lt]; constructor <;> linarith⟩
  have hmem : ((1 / T, h₀) : ℝ × ℝ) ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, hdist⟩
  obtain ⟨R, hRv, hev⟩ := hall _ hmem
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.mp hev
  set d : ℝ := min δ |h₀| with hd
  have hd0 : 0 < d := lt_min hδ (abs_pos.mpr hh₀)
  have hsign : 0 ≤ h₀ - d ∨ h₀ + d ≤ 0 := by
    rcases lt_or_gt_of_ne hh₀ with h | h
    · right
      have : d ≤ |h₀| := min_le_right _ _
      rw [abs_of_neg h] at this
      linarith
    · left
      have : d ≤ |h₀| := min_le_right _ _
      rw [abs_of_pos h] at this
      linarith
  have hc : h₀ ∈ Set.Ioo (h₀ - d) (h₀ + d) := ⟨by linarith, by linarith⟩
  refine (onsager_exclusion_fixed_temperature _ hy0 hy1 htr).2.2 (h₀ - d) (h₀ + d)
    (by linarith) hsign h₀ hc R hRv fun h hh ↦ hδev ?_
  rw [Real.dist_eq, abs_lt]
  have : d ≤ δ := min_le_left _ _
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

/-- **C93 (all but countably many temperatures).** (01:327-330 of 7431775a; the abstract of 84385d0)
The couplings `K > 0` at which the pressure is differentially algebraic over `ℂ(h)` on some open
interval of fields of one sign form a countable set. (C72 with the countability of the algebraic
reals.) -/
theorem countable_exceptions :
    {K : ℝ | 0 < K ∧ ∃ a b : ℝ, a < b ∧ (0 ≤ a ∨ b ≤ 0) ∧
      IsDiffAlgOnReal (Set.Ioo a b) (pressure3D (Real.exp (-4 * K)))}.Countable := by
  have hsub : {K : ℝ | 0 < K ∧ ∃ a b : ℝ, a < b ∧ (0 ≤ a ∨ b ≤ 0) ∧
      IsDiffAlgOnReal (Set.Ioo a b) (pressure3D (Real.exp (-4 * K)))} ⊆
      (fun K : ℝ ↦ Real.exp (-4 * K)) ⁻¹' {x : ℝ | IsAlgebraic ℚ x} := by
    rintro K ⟨hK, a, b, hab, hs, hDA⟩
    by_contra htr
    have hy1 : Real.exp (-4 * K) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact ((onsager_exclusion_fixed_temperature _ (Real.exp_pos _) hy1 htr).1 a b hab hs).1 hDA
  refine ((Algebraic.countable ℚ ℝ).preimage ?_).mono hsub
  intro x y hxy
  have := Real.exp_injective hxy
  linarith

end IsingGalois
