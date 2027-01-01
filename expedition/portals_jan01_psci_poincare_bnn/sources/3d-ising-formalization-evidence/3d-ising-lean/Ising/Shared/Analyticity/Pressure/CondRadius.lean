import Ising.Shared.Analysis.Convergence.PringsheimReal
import Ising.Shared.Pressure.Convergence.PhysicalReduction

/-!
# `H-sing_L` and the radius of convergence (statement C57 of `Challenge_full.lean`)

For eventually nonnegative coefficients, `H-sing_L` is *unconditionally* equivalent to "the
radius of convergence of `p` is at most `t_c`" (`hSingL_iff_not_summable_above_criticalT`): the
forward direction is elementary, the converse is the real Pringsheim lemma applied at the
radius of convergence. The remaining half of C57, "the radius is at least `t_c`", is proved from
the analyticity of the reduced physical pressure on `(0, t_c)` (Ott's theorem, a hypothesis
here) and again the Pringsheim lemma (`summable_below_criticalT_of_ott`); it does not use
`H-sing_L`. Together they give C57 with Ott's theorem as its only extra hypothesis
(`hSingL_iff_radius_eq_criticalT_of_ott`).
-/

open Filter Topology

open scoped ENNReal

namespace Ising3D

/-- `t_c = tanh² K_c` is nonnegative. -/
theorem criticalT_nonneg : 0 ≤ criticalT := sq_nonneg _

/-- **C57, the half of "⇒" that needs nothing.** If `H-sing_L` holds, the isotropic series is
not absolutely summable at any `r > t_c`: otherwise its sum would be analytic on a
neighbourhood of `[0, t_c]`. -/
theorem not_summable_above_criticalT_of_hSingL (h : HSingL) (r : ℝ) (hr : criticalT < r) :
    ¬ Summable fun n : ℕ ↦ |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * r ^ n := by
  intro hs
  have hr0 : 0 ≤ r := criticalT_nonneg.trans hr.le
  have hrad := ofReal_le_radius_of_summable_abs _ hr0 hs
  refine h ⟨_, fun t ht ↦ ?_, Eventually.of_forall fun _ ↦ rfl⟩
  refine analyticAt_tsum_of_lt_radius _ (lt_of_lt_of_le ?_ hrad)
  rw [abs_of_nonneg ht.1]
  exact (ENNReal.ofReal_lt_ofReal_iff (criticalT_nonneg.trans_lt hr)).2 (ht.2.trans_lt hr)

/-- **C57, "⇐", in its sharp form.** If the coefficients of the isotropic series are
eventually nonnegative and the series is not absolutely summable at any `r > t_c` (its radius of
convergence is at most `t_c`), then `H-sing_L` holds: by Pringsheim's lemma the sum cannot be
continued analytically through its radius of convergence. -/
theorem hSingL_of_not_summable_above_criticalT
    (hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ PowerSeries.coeff n isotropicSeries)
    (h2 : ∀ r : ℝ, criticalT < r →
      ¬ Summable fun n : ℕ ↦ |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * r ^ n) :
    HSingL := by
  set a : ℕ → ℝ := fun n ↦ ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) with ha
  have hb : ∀ᶠ n in atTop, 0 ≤ a n := hpos.mono fun n hn ↦ Rat.cast_nonneg.2 hn
  -- the radius of convergence is a real number `R₀` with `0 < R₀ ≤ t_c`
  have hle : (FormalMultilinearSeries.ofScalars ℝ a).radius ≤ ENNReal.ofReal criticalT := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    exact h2 r ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg criticalT_nonneg).1 hr1)
      (summable_abs_of_lt_radius a hr0 hr2)
  have htop : (FormalMultilinearSeries.ofScalars ℝ a).radius ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hpos' : 0 < (FormalMultilinearSeries.ofScalars ℝ a).radius :=
    (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 200)).trans_le
      ofReal_le_radius_isotropic_real
  set R₀ : ℝ := (FormalMultilinearSeries.ofScalars ℝ a).radius.toReal with hR₀
  have hrad : (FormalMultilinearSeries.ofScalars ℝ a).radius = ENNReal.ofReal R₀ :=
    (ENNReal.ofReal_toReal htop).symm
  have hR₀pos : 0 < R₀ := ENNReal.toReal_pos hpos'.ne' htop
  have hR₀le : R₀ ≤ criticalT := ENNReal.toReal_le_of_le_ofReal criticalT_nonneg hle
  rintro ⟨g, hg, hgerm⟩
  -- `g` is the sum of the series on `[0, R₀)`
  have hS : AnalyticOnNhd ℝ (fun t : ℝ ↦ ∑' n : ℕ, a n * t ^ n) (Set.Ico 0 R₀) := fun t ht ↦ by
    refine analyticAt_tsum_of_lt_radius a ?_
    rw [hrad, abs_of_nonneg ht.1]
    exact (ENNReal.ofReal_lt_ofReal_iff hR₀pos).2 ht.2
  have hgU : AnalyticOnNhd ℝ g (Set.Ico 0 R₀) :=
    fun t ht ↦ hg t ⟨ht.1, ht.2.le.trans hR₀le⟩
  have hEq := hgU.eqOn_of_preconnected_of_eventuallyEq hS isPreconnected_Ico
    (Set.left_mem_Ico.2 hR₀pos) hgerm
  refine real_pringsheim_radius hR₀pos hb hrad (hg R₀ ⟨hR₀pos.le, hR₀le⟩) ?_
  filter_upwards [Ioo_mem_nhdsLT hR₀pos] with t ht using hEq ⟨ht.1.le, ht.2⟩

/-- **C57 without the lower bound on the radius: an unconditional equivalence.** For eventually
nonnegative coefficients, `H-sing_L` holds if and only if the isotropic series is not absolutely
summable at any `r > t_c`, that is, if and only if its radius of convergence is at most `t_c`. -/
theorem hSingL_iff_not_summable_above_criticalT
    (hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ PowerSeries.coeff n isotropicSeries) :
    HSingL ↔ ∀ r : ℝ, criticalT < r →
      ¬ Summable fun n : ℕ ↦ |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * r ^ n :=
  ⟨not_summable_above_criticalT_of_hSingL, hSingL_of_not_summable_above_criticalT hpos⟩

/-- **C57, "⇐".** If the coefficients of the isotropic series are eventually nonnegative and its
radius of convergence is exactly `t_c`, then `H-sing_L` holds. (Only the upper bound on the
radius is used.) -/
theorem hSingL_of_radius_eq_criticalT
    (hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ PowerSeries.coeff n isotropicSeries)
    (h : (∀ r : ℝ, 0 ≤ r → r < criticalT →
          Summable fun n : ℕ ↦ |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * r ^ n) ∧
        ∀ r : ℝ, criticalT < r →
          ¬ Summable fun n : ℕ ↦ |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * r ^ n) :
    HSingL :=
  hSingL_of_not_summable_above_criticalT hpos h.2

/-- **The lower bound on the radius, from Ott's theorem.** If the reduced physical pressure is
real-analytic on `(0, t_c)` and the coefficients of the isotropic series are eventually
nonnegative, then the series is absolutely summable at every `r ∈ [0, t_c)`: otherwise its
radius of convergence `R₀ < t_c` would be a point where the reduced pressure, which is the sum
of the series on `(0, R₀)`, is analytic, against Pringsheim's lemma. -/
theorem summable_below_criticalT_of_ott
    (hOtt : AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT))
    (hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ PowerSeries.coeff n isotropicSeries)
    (r : ℝ) (hr0 : 0 ≤ r) (hr : r < criticalT) :
    Summable fun n : ℕ ↦ |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * r ^ n := by
  set a : ℕ → ℝ := fun n ↦ ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) with ha
  have hb : ∀ᶠ n in atTop, 0 ≤ a n := hpos.mono fun n hn ↦ Rat.cast_nonneg.2 hn
  by_contra hns
  -- the radius of convergence is a real number `R₀` with `1/200 ≤ R₀ ≤ r < t_c`
  have hle : (FormalMultilinearSeries.ofScalars ℝ a).radius ≤ ENNReal.ofReal r :=
    not_lt.1 fun hlt ↦ hns (summable_abs_of_lt_radius a hr0 hlt)
  have htop : (FormalMultilinearSeries.ofScalars ℝ a).radius ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  set R₀ : ℝ := (FormalMultilinearSeries.ofScalars ℝ a).radius.toReal with hR₀
  have hrad : (FormalMultilinearSeries.ofScalars ℝ a).radius = ENNReal.ofReal R₀ :=
    (ENNReal.ofReal_toReal htop).symm
  have hR₀le : R₀ ≤ r := ENNReal.toReal_le_of_le_ofReal hr0 hle
  have hR₀ge : 1 / 200 ≤ R₀ := by
    have h := ofReal_le_radius_isotropic_real
    rw [hrad] at h
    by_contra hlt
    rw [not_le] at hlt
    exact absurd h (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hlt))
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le (by norm_num) hR₀ge
  have hmem : R₀ ∈ Set.Ioo 0 criticalT := ⟨hR₀pos, hR₀le.trans_lt hr⟩
  -- the reduced pressure is the sum of the series on `(0, R₀)`
  have hS : AnalyticOnNhd ℝ (fun t : ℝ ↦ ∑' n : ℕ, a n * t ^ n) (Set.Ioo 0 R₀) := fun t ht ↦ by
    refine analyticAt_tsum_of_lt_radius a ?_
    rw [hrad, abs_of_pos ht.1]
    exact (ENNReal.ofReal_lt_ofReal_iff hR₀pos).2 ht.2
  have hP : AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 R₀) :=
    fun t ht ↦ hOtt t ⟨ht.1, ht.2.trans hmem.2⟩
  have hz : (1 / 400 : ℝ) ∈ Set.Ioo 0 R₀ := ⟨by norm_num, lt_of_lt_of_le (by norm_num) hR₀ge⟩
  have hnear : reducedPressure =ᶠ[𝓝 (1 / 400 : ℝ)] fun t : ℝ ↦ ∑' n : ℕ, a n * t ^ n := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 400)
      (by norm_num : (1 / 400 : ℝ) < 1 / 100)] with t ht
    exact reducedPressure_eq_series t ht.1.le ht.2
  have hEq := hP.eqOn_of_preconnected_of_eventuallyEq hS isPreconnected_Ioo hz hnear
  refine real_pringsheim_radius hR₀pos hb hrad (hOtt R₀ hmem) ?_
  filter_upwards [Ioo_mem_nhdsLT hR₀pos] with t ht using hEq ht

/-- **C57, conditional on Ott's theorem.** If the reduced physical pressure is real-analytic on
`(0, t_c)` and the high-temperature `t`-coefficients are eventually `≥ 0`, then `H-sing_L` holds
if and only if the radius of convergence of `p` is `t_c`. The statement C57 of
`Challenge_full.lean` is this theorem with the hypothesis `hOtt` discharged. -/
theorem hSingL_iff_radius_eq_criticalT_of_ott
    (hOtt : AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT))
    (hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ PowerSeries.coeff n isotropicSeries) :
    HSingL ↔
      (∀ r : ℝ, 0 ≤ r → r < criticalT →
          Summable fun n : ℕ ↦ |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * r ^ n) ∧
        ∀ r : ℝ, criticalT < r →
          ¬ Summable fun n : ℕ ↦ |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * r ^ n :=
  ⟨fun h ↦ ⟨summable_below_criticalT_of_ott hOtt hpos, not_summable_above_criticalT_of_hSingL h⟩,
    hSingL_of_radius_eq_criticalT hpos⟩

end Ising3D
