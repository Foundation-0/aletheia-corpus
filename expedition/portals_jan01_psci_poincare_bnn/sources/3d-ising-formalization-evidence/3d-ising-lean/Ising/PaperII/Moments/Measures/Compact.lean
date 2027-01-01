import Ising.PaperII.Moments.Measures.Moments

/-!
# Stage ExAB: existence of the limit measure by compactness

Generic form of the existence argument of tex 640 of `cubic_ising_onsager.tex`: "compactness
gives subsequential weak limits of the probability measures; the moments are fixed; all
subsequential limits agree; thus the thermodynamic measure exists". For probability measures
`ν_i` carried by `[0,1]` whose moments converge along a nontrivial filter,
`exAB_exists_limit` produces a probability measure `ν` carried by `[0,1]` with the limiting
moments and `ν_i → ν` weakly; by `exAB_determinacy` it is the only such measure. Compactness is
Prokhorov's theorem for the tight family of measures carried by `[0,1]`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Ising3D

/-- The bounded continuous function `t ↦ (max 0 (min t 1))^n` on `ℝ`; it equals `t^n` on
`[0,1]`. -/
noncomputable def exAB_clampPow (n : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : ℝ ↦ (max 0 (min t 1)) ^ n)
    (by fun_prop) 1 (fun t ↦ by
      have h0 : (0 : ℝ) ≤ max 0 (min t 1) := le_max_left _ _
      have h1 : max 0 (min t 1) ≤ (1 : ℝ) := max_le zero_le_one (min_le_right _ _)
      rw [Real.norm_of_nonneg (pow_nonneg h0 n)]
      exact pow_le_one₀ h0 h1)

/-- For a measure carried by `[0,1]`, the integral of the clamped power is the moment `M_n`. -/
theorem exAB_integral_clampPow (ν : Measure ℝ) (hν : ν (Set.Icc 0 1)ᶜ = 0) (n : ℕ) :
    ∫ t, exAB_clampPow n t ∂ν = exAB_moment ν n := by
  refine integral_congr_ae ?_
  filter_upwards [exAB_ae_mem ν hν] with t ht
  show (max 0 (min t 1)) ^ n = t ^ n
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- **Existence of the limit measure (tex 640).** Let `ν_i` be probability measures on `ℝ`
carried by `[0,1]`, indexed along a nontrivial filter, such that for every `n ≥ 1` the moments
`M_n(ν_i)` converge to a number `m_n`. Then there is a probability measure `ν` carried by
`[0,1]` with `M_n(ν) = m_n` for all `n ≥ 1`, and `ν_i → ν` weakly. (The measure is unique by
`exAB_determinacy`.) The proof is the paper's: compactness gives a subsequential weak limit, its
moments are the `m_n`, and the moments determine the limit. -/
theorem exAB_exists_limit {ι : Type*} (l : Filter ι) [l.NeBot]
    (νs : ι → ProbabilityMeasure ℝ) (hs : ∀ i, (νs i : Measure ℝ) (Set.Icc 0 1)ᶜ = 0)
    (m : ℕ → ℝ)
    (hm : ∀ n : ℕ, 1 ≤ n →
      Tendsto (fun i ↦ exAB_moment (νs i : Measure ℝ) n) l (𝓝 (m n))) :
    ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
      (∀ n : ℕ, 1 ≤ n → exAB_moment (ν : Measure ℝ) n = m n) ∧ Tendsto νs l (𝓝 ν) := by
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) |
      μ ∈ {μ : ProbabilityMeasure ℝ | (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0}} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨Set.Icc 0 1, isCompact_Icc, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    rw [hμ]
    exact zero_le
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  have hle : map νs l ≤ 𝓟 (closure {μ : ProbabilityMeasure ℝ |
      (μ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0}) := by
    rw [le_principal_iff]
    exact Filter.mem_map.2 (Filter.Eventually.of_forall fun i ↦ subset_closure (hs i))
  obtain ⟨ν, -, hcl⟩ := hcomp hle
  obtain ⟨U, hU, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hν : (ν : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 := by
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hUt
      (isClosed_Icc (a := (0 : ℝ)) (b := 1)).isOpen_compl
    have hz : (fun i ↦ (νs i : Measure ℝ) (Set.Icc 0 1)ᶜ) = fun _ ↦ 0 := funext hs
    rw [hz, liminf_const] at h
    exact le_antisymm h zero_le
  have hmom : ∀ n : ℕ, 1 ≤ n → exAB_moment (ν : Measure ℝ) n = m n := by
    intro n hn
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hUt) (exAB_clampPow n)
    rw [exAB_integral_clampPow _ hν] at h1
    have h2 : (fun i ↦ ∫ t, exAB_clampPow n t ∂(νs i : Measure ℝ)) =
        fun i ↦ exAB_moment (νs i : Measure ℝ) n :=
      funext fun i ↦ exAB_integral_clampPow _ (hs i) n
    rw [h2] at h1
    exact tendsto_nhds_unique h1 ((hm n hn).mono_left hU)
  refine ⟨ν, hν, hmom, exAB_weak_convergence l νs ν (Eventually.of_forall hs) hν fun n hn ↦ ?_⟩
  rw [hmom n hn]
  exact hm n hn

end Ising3D
