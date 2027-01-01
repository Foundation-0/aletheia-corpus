import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.Arithmetic.Integrality.DescentRat
import Ising.Shared.DifferentialEquations.Linear.ODEOnDisc
import Ising.Shared.DifferentialEquations.Linear.ODETaylorBoundComplex
import Ising.Shared.Analysis.Convergence.RadiusFromDerivBounds

/-!
# The radius of convergence of a D-finite rational power series is an algebraic number

An intrinsic form of the handoff's Route 2A: no analytic continuation, no identification of the
radius with the critical point, no physics hypothesis.
-/

open scoped Polynomial ENNReal

namespace Ising3D

/-- The modulus of a complex number algebraic over `ℚ` is algebraic over `ℚ`
(`‖s‖ ^ 2 = s * conj s`). -/
theorem isAlgebraic_norm_of_isAlgebraic (s : ℂ) (hs : IsAlgebraic ℚ s) : IsAlgebraic ℚ ‖s‖ := by
  have hconj : IsAlgebraic ℚ ((starRingEnd ℂ) s) := hs.algHom (starRingEnd ℂ).toRatAlgHom
  have hsq : IsAlgebraic ℚ (((‖s‖ : ℝ) : ℂ) ^ 2) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    exact hs.mul hconj
  exact (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp (hsq.of_pow two_pos)

/-- A nonzero complex polynomial with no root on the circle `‖z‖ = R` has no root in some closed
annulus `ρ₀ ≤ ‖z‖ ≤ R` with `0 < ρ₀ < R`. -/
theorem exists_annulus_eval_ne_zero (p : ℂ[X]) (hp : p ≠ 0) (R : ℝ) (hR : 0 < R)
    (h : ∀ z : ℂ, ‖z‖ = R → p.eval z ≠ 0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < R ∧ ∀ z : ℂ, ρ₀ ≤ ‖z‖ → ‖z‖ ≤ R → p.eval z ≠ 0 := by
  set T : Finset ℝ := insert (R / 2)
    ((p.roots.toFinset.filter fun z ↦ ‖z‖ < R).image fun z ↦ ‖z‖) with hT
  have hTlt : ∀ x ∈ T, x < R := by
    intro x hx
    rw [hT, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨z, hz, rfl⟩
    · linarith
    · exact (Finset.mem_filter.mp hz).2
  have hmR : T.max' (Finset.insert_nonempty _ _) < R := hTlt _ (Finset.max'_mem _ _)
  have hm : R / 2 ≤ T.max' (Finset.insert_nonempty _ _) :=
    Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  refine ⟨(T.max' (Finset.insert_nonempty _ _) + R) / 2, by linarith, by linarith,
    fun z hz1 hz2 hz ↦ ?_⟩
  have hzR : ‖z‖ < R := lt_of_le_of_ne hz2 fun h' ↦ h z h' hz
  have hmem : ‖z‖ ∈ T := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, ?_, rfl⟩)
    exact Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hz), hzR⟩
  have := Finset.le_max' T ‖z‖ hmem
  linarith

/-- If `P ∈ ℚ⟦t⟧` is D-finite and has radius of convergence `R ∈ (0, ∞)`, then `R` is an algebraic
number: the leading coefficient of an annihilating operator over `ℚ[t]` has a root of modulus
`R`. -/
theorem isAlgebraic_radius_of_isDFinite (P : PowerSeries ℚ)
    (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) P)) (R : ℝ) (hR : 0 < R)
    (hrad : (cSeries P).radius = ENNReal.ofReal R) : IsAlgebraic ℚ R := by
  obtain ⟨q, hq0, hq⟩ := exists_rat_annihilator P hD
  have hne : q.support.Nonempty := Finsupp.support_nonempty_iff.mpr hq0
  set r := q.support.max' hne with hr
  have hqr : q r ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have hsupp : q.support ⊆ Finset.range (r + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hi))
  set a : ℕ → ℂ[X] := fun i ↦ (q i).map (algebraMap ℚ ℂ) with ha
  have har : a r ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hqr
  have hlt : ∀ z : ℂ, ‖z‖ < R → (‖z‖₊ : ℝ≥0∞) < (cSeries P).radius := by
    intro z hz
    rw [hrad]
    calc (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := by
          rw [← coe_nnNorm z, ENNReal.ofReal_coe_nnreal]
      _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR).mpr hz
  have hrpos : 0 < (cSeries P).radius := by rw [hrad]; exact ENNReal.ofReal_pos.mpr hR
  have hU : AnalyticOnNhd ℂ (cSeries P).sum (Metric.eball 0 (cSeries P).radius) :=
    ((cSeries P).hasFPowerSeriesOnBall hrpos).analyticOnNhd
  have hUi : ∀ i, AnalyticOnNhd ℂ (iteratedDeriv i (cSeries P).sum)
      (Metric.eball 0 (cSeries P).radius) := by
    intro i
    rw [iteratedDeriv_eq_iterate]
    exact hU.iterated_deriv i
  have hode : ∀ z : ℂ, ‖z‖ < R →
      ∑ i ∈ Finset.range (r + 1), (a i).eval z * iteratedDeriv i (cSeries P).sum z = 0 := by
    intro z hz
    rw [← Finset.sum_subset hsupp]
    · exact ode_on_disc_of_formal_annihilator P q hq z (hlt z hz)
    · intro i _ hi
      simp [ha, Finsupp.notMem_support_iff.mp hi]
  obtain ⟨s, hsR, hs⟩ : ∃ s : ℂ, ‖s‖ = R ∧ (a r).eval s = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ρ₀, hρ₀, hρ₀R, hann⟩ := exists_annulus_eval_ne_zero (a r) har R hR hcon
    set K : Set ℂ := Metric.closedBall 0 R ∩ {z | ρ₀ ≤ ‖z‖} with hK
    have hKc : IsCompact K :=
      (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_norm)
    have hKlead : ∀ z ∈ K, (a r).eval z ≠ 0 := fun z hz ↦
      hann z hz.2 (mem_closedBall_zero_iff.mp hz.1)
    obtain ⟨B, hB, hTay⟩ := exists_taylor_bound_of_ode_complex a r K hKc hKlead
    set ρ := max ρ₀ (R - 1 / (2 * B)) with hρ
    have hρpos : 0 < ρ := lt_max_of_lt_left hρ₀
    have hB2 : 0 < 1 / (2 * B) := by positivity
    have hρR : ρ < R := max_lt hρ₀R (by linarith)
    have hρB : R < ρ + 1 / B := by
      have h1 : R - 1 / (2 * B) ≤ ρ := le_max_right _ _
      have h2 : 1 / (2 * B) < 1 / B := one_div_lt_one_div_of_lt hB (by linarith)
      linarith
    set g : ℂ → ℝ := fun z ↦
      ∑ j ∈ Finset.range r, ‖iteratedDeriv j (cSeries P).sum z‖ / (j.factorial : ℝ) with hg
    have hsph : Metric.sphere (0 : ℂ) ρ ⊆ Metric.eball 0 (cSeries P).radius := by
      intro z hz
      exact mem_eball_zero_iff.2 (hlt z (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hρR))
    have hgc : ContinuousOn g (Metric.sphere 0 ρ) := by
      refine continuousOn_finsetSum _ fun j _ ↦ ?_
      exact (((hUi j).continuousOn.mono hsph).norm).div_const _
    obtain ⟨C₀, hC₀⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn hgc
    have hbound : ∀ z : ℂ, ‖z‖ = ρ → ∀ n : ℕ,
        ‖iteratedDeriv n (cSeries P).sum z‖ / (n.factorial : ℝ) ≤ C₀ * B ^ n := by
      intro z hz n
      have hzK : z ∈ K := by
        refine ⟨mem_closedBall_zero_iff.mpr (hz ▸ hρR.le), ?_⟩
        change ρ₀ ≤ ‖z‖
        rw [hz]
        exact le_max_left _ _
      have hev : ∀ᶠ w in nhds z, AnalyticAt ℂ (cSeries P).sum w ∧
          ∑ i ∈ Finset.range (r + 1), (a i).eval w * iteratedDeriv i (cSeries P).sum w = 0 := by
        have hopen : IsOpen {w : ℂ | ‖w‖ < R} := isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds (show ‖z‖ < R by rw [hz]; exact hρR)] with w hw
        exact ⟨hU w (mem_eball_zero_iff.2 (hlt w hw)), hode w hw⟩
      have h1 := hTay (cSeries P).sum z hzK hev n
      have h2 : g z ≤ C₀ :=
        (Real.le_norm_self _).trans (hC₀ z (mem_sphere_zero_iff_norm.mpr hz))
      calc _ ≤ g z * B ^ n := h1
        _ ≤ C₀ * B ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)
    have hρlt : ENNReal.ofReal ρ < (cSeries P).radius := by
      rw [hrad]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hρR
    have key := le_radius_of_iteratedDeriv_bound (fun n ↦ ((PowerSeries.coeff n P : ℚ) : ℂ))
      ρ B C₀ hρpos hB hρlt hbound
    change ENNReal.ofReal (ρ + 1 / B) ≤ (cSeries P).radius at key
    rw [hrad, ENNReal.ofReal_le_ofReal_iff hR.le] at key
    linarith
  have hsalg : IsAlgebraic ℚ s :=
    ⟨q r, hqr, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hs⟩
  rw [← hsR]
  exact isAlgebraic_norm_of_isAlgebraic s hsalg

/-- **Intrinsic Route 2A for the 3D Ising series.** If the radius of convergence of the isotropic
high-temperature series `p` is a transcendental number, then `p` is not D-finite. -/
theorem isotropicSeries_not_isDFinite_of_transcendental_radius (R : ℝ) (hR : 0 < R)
    (hrad : (cSeries isotropicSeries).radius = ENNReal.ofReal R) (hT : Transcendental ℚ R) :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) :=
  fun hD ↦ hT (isAlgebraic_radius_of_isDFinite isotropicSeries hD R hR hrad)

end Ising3D
