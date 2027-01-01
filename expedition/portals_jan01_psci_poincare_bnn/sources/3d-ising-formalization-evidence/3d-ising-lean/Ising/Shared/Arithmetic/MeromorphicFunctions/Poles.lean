import Ising.Shared.Arithmetic.MeromorphicFunctions.Germ

/-!
# Clearing the poles of a meromorphic continuation on a disc

Let `f ∈ ℂ⟦z⟧` converge near `0`, and let `c` be meromorphic on `ℂ` with `c = Σ fₙ zⁿ` on a
punctured neighbourhood of `0`. For every `R > 0` there is a polynomial `Q` with `Q(0) = 1` such
that the coefficients of `Q f` satisfy the Cauchy bound `‖(Q f)ₙ‖ ≤ K R⁻ⁿ`
(`artMer_exists_pole_clearing`).

Proof: after correcting `c` at `0` it is analytic at `0`; the points of the closed disc
`|z| ≤ R` where it is not analytic form a compact discrete, hence finite, set `S`, and
`0 ∉ S`. At each `u ∈ S` some `(z - u)^{n_u} c(z)` is analytic, so
`Q = Π_{u ∈ S} (z - u)^{n_u} / Q₀(0)` makes `Q c` analytic on the closed disc. Its Cauchy power
series on the circle of radius `R` is the Taylor series `Q f`.
-/

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial NNReal ENNReal

namespace Ising3D

/-- The sum of a geometrically bounded series has the power series `Σ fₙ zⁿ` at `0`. -/
theorem artMer_hasFPowerSeriesAt (g : ℂ⟦X⟧) (hg : artMerGeom g) :
    HasFPowerSeriesAt (artMerSum g)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n g) 0 := by
  obtain ⟨C, B, hB, h⟩ := hg
  have hC := artMer_bound_const_nonneg h
  set p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n g with hp
  have hrad : 0 < p.radius := by
    set r : ℝ≥0 := ⟨B⁻¹, (inv_pos.mpr hB).le⟩ with hrdef
    have hrB : (r : ℝ) = B⁻¹ := rfl
    have hr : (r : ℝ≥0∞) ≤ p.radius := by
      refine p.le_radius_of_bound C fun n ↦ ?_
      rw [hp, FormalMultilinearSeries.ofScalars_norm, hrB]
      calc ‖coeff n g‖ * B⁻¹ ^ n ≤ C * B ^ n * B⁻¹ ^ n :=
            mul_le_mul_of_nonneg_right (h n) (by positivity)
        _ = C := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hB.ne', one_pow, mul_one]
    refine lt_of_lt_of_le ?_ hr
    exact ENNReal.coe_pos.mpr (by rw [← NNReal.coe_pos, hrB]; exact inv_pos.mpr hB)
  have hsum : p.sum = artMerSum g := by
    funext z
    rw [FormalMultilinearSeries.sum, artMerSum]
    exact tsum_congr fun n ↦ by
      rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [← hsum]
  exact (p.hasFPowerSeriesOnBall hrad).hasFPowerSeriesAt

/-- Polynomials are geometrically bounded. -/
theorem artMer_geom_poly (Q : ℂ[X]) : artMerGeom (Q : ℂ⟦X⟧) := by
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖, 1, one_pos, fun n ↦ ?_⟩
  rw [Polynomial.coeff_coe, one_pow, mul_one]
  rcases le_or_gt n Q.natDegree with hn | hn
  · exact Finset.single_le_sum (f := fun i ↦ ‖Q.coeff i‖) (fun i _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, norm_zero]
    exact Finset.sum_nonneg fun i _ ↦ norm_nonneg _

/-- The sum of a polynomial is its value. -/
theorem artMerSum_poly (Q : ℂ[X]) (z : ℂ) : artMerSum (Q : ℂ⟦X⟧) z = Q.eval z := by
  rw [artMerSum, Polynomial.eval_eq_sum_range,
    tsum_eq_sum (s := Finset.range (Q.natDegree + 1)) fun n hn ↦ by
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by simpa using hn), zero_mul]]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.coeff_coe]

/-- **Clearing the poles on a disc.** If `f` converges near `0` and agrees on a punctured
neighbourhood of `0` with a function `c` meromorphic on `ℂ`, then for every `R > 0` some
polynomial `Q` with `Q(0) = 1` has `‖(Q f)ₙ‖ ≤ K R⁻ⁿ` for all `n`. -/
theorem artMer_exists_pole_clearing (fc : ℂ⟦X⟧) (hf : artMerGeom fc) (c : ℂ → ℂ)
    (hc : MeromorphicOn c Set.univ)
    (hcf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), c z = artMerSum fc z) (R : ℝ≥0) (hR : 0 < R) :
    ∃ Q : ℂ[X], Q.coeff 0 = 1 ∧ ∃ K : ℝ, ∀ n, ‖coeff n ((Q : ℂ⟦X⟧) * fc)‖ ≤ K * (R : ℝ)⁻¹ ^ n := by
  classical
  -- correct `c` at `0`
  set c' : ℂ → ℂ := Function.update c 0 (artMerSum fc 0) with hc'
  have hc'eq : c' =ᶠ[𝓝 0] artMerSum fc := by
    have h1 := eventually_nhdsWithin_iff.mp hcf
    filter_upwards [h1] with z hz
    by_cases hz0 : z = 0
    · rw [hz0, hc', Function.update_self]
    · rw [hc', Function.update_of_ne hz0, hz hz0]
  have hc'0 : AnalyticAt ℂ c' 0 :=
    (artMer_hasFPowerSeriesAt fc hf).analyticAt.congr hc'eq.symm
  have hc'm : ∀ u, MeromorphicAt c' u := fun u ↦ (hc u (Set.mem_univ u)).update 0 _
  -- the non-analytic points in the closed disc
  set S : Set ℂ := Metric.closedBall 0 R ∩ {u | AnalyticAt ℂ c' u}ᶜ with hS
  have hScomp : IsCompact S :=
    (isCompact_closedBall 0 R).inter_right (isOpen_analyticAt ℂ c').isClosed_compl
  have hSdisc : IsDiscrete S := by
    rw [isDiscrete_iff_nhdsNE]
    intro x _
    rw [inf_principal_eq_bot]
    filter_upwards [(hc'm x).eventually_analyticAt] with z hz
    exact fun hzS ↦ hzS.2 hz
  have hSfin : S.Finite := hScomp.finite hSdisc
  have h0S : (0 : ℂ) ∉ S := fun h ↦ h.2 hc'0
  choose ord hord using hc'm
  -- the clearing polynomial
  set T := hSfin.toFinset with hT
  set Q₀ : ℂ[X] := ∏ u ∈ T, (Polynomial.X - Polynomial.C u) ^ ord u with hQ₀
  have hQ₀eval : ∀ z, Q₀.eval z = ∏ u ∈ T, (z - u) ^ ord u := fun z ↦ by
    simp [hQ₀, Polynomial.eval_prod]
  have hQ₀0 : Q₀.eval 0 ≠ 0 := by
    rw [hQ₀eval]
    refine Finset.prod_ne_zero_iff.mpr fun u hu ↦ pow_ne_zero _ ?_
    rw [zero_sub, neg_ne_zero]
    rintro rfl
    exact h0S (hSfin.mem_toFinset.mp hu)
  set Q : ℂ[X] := Polynomial.C (Q₀.eval 0)⁻¹ * Q₀ with hQ
  have hQ0 : Q.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.eval_mul, Polynomial.eval_C,
      inv_mul_cancel₀ hQ₀0]
  refine ⟨Q, hQ0, ?_⟩
  -- `Q c'` is analytic on the closed disc
  set h : ℂ → ℂ := fun z ↦ Q.eval z * c' z with hh
  have hQdiff : Differentiable ℂ fun z ↦ Q.eval z := Q.differentiable
  have hana : ∀ v ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ h v := by
    intro v hv
    by_cases hvS : v ∈ S
    · have hvT : v ∈ T := hSfin.mem_toFinset.mpr hvS
      have e : h = fun z ↦ ((Q₀.eval 0)⁻¹ * ∏ u ∈ T.erase v, (z - u) ^ ord u) *
          ((z - v) ^ ord v • c' z) := by
        funext z
        show Q.eval z * c' z = _
        rw [hQ, Polynomial.eval_mul, Polynomial.eval_C, hQ₀eval z,
          ← Finset.mul_prod_erase T _ hvT, smul_eq_mul]
        ring
      rw [e]
      refine AnalyticAt.mul ?_ (hord v)
      exact (Differentiable.analyticAt (by fun_prop) v)
    · have hv' : AnalyticAt ℂ c' v := by
        by_contra hna
        exact hvS ⟨hv, hna⟩
      exact (hQdiff.analyticAt v).mul hv'
  have hdiff : DifferentiableOn ℂ h (Metric.closedBall 0 R) := fun v hv ↦
    (hana v hv).differentiableAt.differentiableWithinAt
  have hps := DifferentiableOn.hasFPowerSeriesOnBall hdiff hR
  -- `h` agrees near `0` with the sum of `Q f`
  have hQf := artMer_geom_mul (artMer_geom_poly Q) hf
  have heq : h =ᶠ[𝓝 0] artMerSum ((Q : ℂ⟦X⟧) * fc) := by
    filter_upwards [hc'eq, artMerSum_mul (artMer_geom_poly Q) hf] with z hz hmul
    show Q.eval z * c' z = _
    rw [hz, hmul, artMerSum_poly]
  have hser := (hps.hasFPowerSeriesAt.congr heq).eq_formalMultilinearSeries
    (artMer_hasFPowerSeriesAt _ hQf)
  refine ⟨(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖h (circleMap 0 R θ)‖, fun n ↦ ?_⟩
  have hnorm := norm_cauchyPowerSeries_le h 0 R n
  rw [hser, FormalMultilinearSeries.ofScalars_norm, abs_of_pos (NNReal.coe_pos.mpr hR)] at hnorm
  exact hnorm

end Ising3D
