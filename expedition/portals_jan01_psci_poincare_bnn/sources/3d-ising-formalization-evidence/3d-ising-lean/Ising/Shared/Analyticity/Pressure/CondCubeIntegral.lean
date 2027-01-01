import Ising.Shared.Analyticity.Pressure.CondDefs

/-!
# The Riesz-type integral over the unit cube is a positive number

For `s > -3` the double integral `∫∫_{[0,1]³ × [0,1]³} |u - v|^s du dv` of hypothesis B1 is
positive (`unitCube_integral_pos`). The point is that both Bochner integrals are integrals of
integrable functions (a non-integrable function has integral `0` in Lean): `x ↦ ‖x‖^s` is
integrable on balls of `ℝ³` exactly because `s > -3`, which bounds the inner integral uniformly
in `u`.
-/

open Filter Topology MeasureTheory

namespace Ising3D

/-- The unit cube is closed. -/
theorem isClosed_unitCube : IsClosed unitCube := by
  have h : unitCube = ⋂ i : Fin 3, {u : EuclideanSpace ℝ (Fin 3) | u i ∈ Set.Icc (0 : ℝ) 1} := by
    ext u
    simp [unitCube]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- The unit cube is measurable. -/
theorem measurableSet_unitCube : MeasurableSet unitCube := isClosed_unitCube.measurableSet

/-- Two points of the unit cube are at distance less than `2`. -/
theorem norm_sub_lt_two_of_mem_unitCube {u v : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ unitCube)
    (hv : v ∈ unitCube) : ‖u - v‖ < 2 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
  have h : ∀ i : Fin 3, ‖(u - v) i‖ ^ 2 ≤ 1 := fun i ↦ by
    have h1 := hu i
    have h2 := hv i
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h3 : |u i - v i| ≤ 1 := abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    calc (u i - v i) ^ 2 = |u i - v i| ^ 2 := (sq_abs _).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = 1 := one_pow 2
  calc ∑ i : Fin 3, ‖(u - v) i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ h i
    _ < 2 ^ 2 := by norm_num

/-- The centre of the unit cube. -/
noncomputable def unitCubeCentre : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ ↦ 1 / 2

/-- The ball of radius `1/2` around the centre lies in the unit cube. -/
theorem ball_unitCubeCentre_subset : Metric.ball unitCubeCentre (1 / 2) ⊆ unitCube := by
  intro u hu i
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have h1 : ‖(u - unitCubeCentre) i‖ ≤ ‖u - unitCubeCentre‖ := PiLp.norm_apply_le _ i
  have h2 : (u - unitCubeCentre) i = u i - 1 / 2 := by
    simp [unitCubeCentre]
  rw [h2, Real.norm_eq_abs] at h1
  have h3 := abs_lt.1 (h1.trans_lt hu)
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- The unit cube has positive volume. -/
theorem volume_unitCube_pos : 0 < volume unitCube :=
  (Metric.measure_ball_pos volume unitCubeCentre (by norm_num)).trans_le
    (measure_mono ball_unitCubeCentre_subset)

/-- The unit cube has finite volume. -/
theorem volume_unitCube_ne_top : volume unitCube ≠ ⊤ := by
  have hc : unitCubeCentre ∈ unitCube :=
    ball_unitCubeCentre_subset (Metric.mem_ball_self (by norm_num))
  have hsub : unitCube ⊆ Metric.ball unitCubeCentre 2 := fun u hu ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact norm_sub_lt_two_of_mem_unitCube hu hc
  exact ((measure_mono hsub).trans_lt measure_ball_lt_top).ne

/-- In `ℝ³` the function `x ↦ ‖x‖^s` is integrable on every ball when `s > -3`. -/
theorem integrableOn_norm_rpow_ball {s : ℝ} (hs : -3 < s) (r : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ s) (Metric.ball 0 r) volume := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -s) (by rw [hfin]; norm_num)
    (by rw [hfin]; push_cast; linarith) (Eventually.of_forall fun x ↦ ?_)
    (continuous_norm.measurable.pow_const s).aestronglyMeasurable
  rw [neg_neg, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s)]

/-- **The integral of hypothesis B1 is a positive number.** For `s > -3`,
`∫∫_{[0,1]³ × [0,1]³} ‖u - v‖^s du dv > 0`; in particular neither Bochner integral is the junk
value of a non-integrable function. -/
theorem unitCube_integral_pos {s : ℝ} (hs : -3 < s) :
    0 < ∫ u in unitCube, ∫ v in unitCube, ‖u - v‖ ^ s := by
  -- the truncated radial function `ψ`, integrable on the whole space
  set ψ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2).indicator fun x ↦ ‖x‖ ^ s with hψ
  have hψint : Integrable ψ volume :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_norm_rpow_ball hs 2)
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x ↦
    Set.indicator_nonneg (fun y _ ↦ Real.rpow_nonneg (norm_nonneg y) s) x
  have hψeq : ∀ u ∈ unitCube, ∀ v ∈ unitCube, ψ (u - v) = ‖u - v‖ ^ s := fun u hu v hv ↦
    Set.indicator_of_mem (mem_ball_zero_iff.2 (norm_sub_lt_two_of_mem_unitCube hu hv)) _
  set G : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ ∫ v in unitCube, ‖u - v‖ ^ s with hG
  -- the inner integral: integrable integrand, positive and uniformly bounded on the cube
  have hinner : ∀ u ∈ unitCube,
      IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖u - v‖ ^ s) unitCube volume :=
    fun u hu ↦ ((hψint.comp_sub_left u).integrableOn (s := unitCube)).congr_fun
      (fun v hv ↦ hψeq u hu v hv) measurableSet_unitCube
  have hGle : ∀ u ∈ unitCube, G u ≤ ∫ x, ψ x := fun u hu ↦ by
    have h1 : G u = ∫ v in unitCube, ψ (u - v) :=
      setIntegral_congr_fun measurableSet_unitCube fun v hv ↦ (hψeq u hu v hv).symm
    rw [h1, ← integral_sub_left_eq_self ψ volume u]
    exact setIntegral_le_integral (hψint.comp_sub_left u)
      (Eventually.of_forall fun v ↦ hψ0 (u - v))
  have hG0 : ∀ u, 0 ≤ G u := fun u ↦
    setIntegral_nonneg measurableSet_unitCube fun v _ ↦ Real.rpow_nonneg (norm_nonneg _) s
  have hGpos : ∀ u ∈ unitCube, 0 < G u := fun u hu ↦ by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun v ↦ Real.rpow_nonneg (norm_nonneg _) s) (hinner u hu)).2 ?_
    have hsub : unitCube \ {u} ⊆
        Function.support (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖u - v‖ ^ s) ∩ unitCube := by
      rintro v ⟨hv, hvu⟩
      refine ⟨?_, hv⟩
      rw [Function.mem_support]
      exact (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hvu h.symm)) s).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_sdiff_null (measure_singleton u)]
    exact volume_unitCube_pos
  -- the outer integral
  have hGmeas : StronglyMeasurable G := by
    have h : StronglyMeasurable (Function.uncurry
        fun u v : EuclideanSpace ℝ (Fin 3) ↦ ‖u - v‖ ^ s) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const s).stronglyMeasurable
    exact h.integral_prod_right
  have hGint : IntegrableOn G unitCube volume :=
    Measure.integrableOn_of_bounded volume_unitCube_ne_top hGmeas.aestronglyMeasurable
      (M := ∫ x, ψ x) ((ae_restrict_iff' measurableSet_unitCube).2
        (Eventually.of_forall fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hG0 u)]
          exact hGle u hu))
  refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hG0) hGint).2 ?_
  have hsub : unitCube ⊆ Function.support G ∩ unitCube :=
    fun u hu ↦ ⟨(hGpos u hu).ne', hu⟩
  exact volume_unitCube_pos.trans_le (measure_mono hsub)

end Ising3D
