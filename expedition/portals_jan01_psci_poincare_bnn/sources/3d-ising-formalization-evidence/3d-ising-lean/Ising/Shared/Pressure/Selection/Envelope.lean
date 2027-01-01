import Ising.Shared.Pressure.Selection.Thermo
import Ising.Shared.Pressure.Selection.Nest
import Ising.Shared.Pressure.Selection.Compact
import Ising.Shared.Pressure.Selection.LevelOne

/-!
# The finite structural selector, stage F5: energy enclosure and envelopes

* `fss_energy_mem` (claim (C)): `L_R(K) ≤ U(K) ≤ U_R(K)` at every `K ≥ 0` (the free-state
  witness `fss_freeMarginal_mem`), in particular `L_R ≤ ψ' ≤ U_R` wherever `ψ` is differentiable.
* `fss_env_L_bounds`, `fss_env_U_bounds`, `fss_env_L_le_U`: `-3 ≤ L_R ≤ U_R ≤ 3` on `[0, ∞)`.
* `fss_env_intervalIntegrable_L`, `fss_env_intervalIntegrable_U`: `L_R` and `U_R` are interval
  integrable between nonnegative couplings (bounded; measurable because semicontinuous on
  `[0, ∞)`, `fss_env_lsc`, `fss_env_usc`).
* `fss_envelope` (claim (C)): `A_R(T) ≤ A_{R+1}(T) ≤ ψ(T) ≤ B_{R+1}(T) ≤ B_R(T)`, by integrating
  the order `fss_order` and the enclosure against the library's `ψ(T) = log 2 + ∫₀ᵀ U`.
* `fss_level_one_env` (claim (C)): `A_1(T) = log 2`, `B_1(T) = log 2 + (1/2) log cosh 6T`.
-/

open Filter Topology MeasureTheory

namespace Ising3D

/-- **(C) Energy enclosure.** For `R ≥ 1` and every `K ≥ 0`, `L_R(K) ≤ U(K) ≤ U_R(K)`; in
particular `L_R(K) ≤ ψ'(K) ≤ U_R(K)` at every `K > 0` where `ψ` is differentiable. -/
theorem fss_energy_mem {R : ℕ} (hR : 1 ≤ R) {K : ℝ} (hK : 0 ≤ K) :
    fss_L R K ≤ zeroField_U K ∧ zeroField_U K ≤ fss_U R K ∧
      ∀ u : ℝ, 0 < K → HasDerivAt isoPressure u K → fss_L R K ≤ u ∧ u ≤ fss_U R K := by
  obtain ⟨hmem, hobj⟩ := fss_freeMarginal_mem hR hK
  have h1 : fss_L R K ≤ zeroField_U K := hobj ▸ fss_L_le_obj hmem
  have h2 : zeroField_U K ≤ fss_U R K := hobj ▸ fss_obj_le_U hmem
  refine ⟨h1, h2, fun u hK' hu ↦ ?_⟩
  have hu' : u = zeroField_U K := by
    rw [← hu.deriv]
    exact zeroField_deriv_eq_U.1 K hK' hu.differentiableAt
  rw [hu']
  exact ⟨h1, h2⟩

/-- `L_R ≤ U_R` on `[0, ∞)`. -/
theorem fss_env_L_le_U {R : ℕ} (hR : 1 ≤ R) {K : ℝ} (hK : 0 ≤ K) : fss_L R K ≤ fss_U R K :=
  (fss_energy_mem hR hK).1.trans (fss_energy_mem hR hK).2.1

/-- `-3 ≤ L_R ≤ 3` on `[0, ∞)`. -/
theorem fss_env_L_bounds {R : ℕ} (hR : 1 ≤ R) {K : ℝ} (hK : 0 ≤ K) :
    -3 ≤ fss_L R K ∧ fss_L R K ≤ 3 :=
  ⟨(fss_order hR hK).1, (fss_env_L_le_U hR hK).trans (fss_order hR hK).2.2.2.2.1⟩

/-- `-3 ≤ U_R ≤ 3` on `[0, ∞)`. -/
theorem fss_env_U_bounds {R : ℕ} (hR : 1 ≤ R) {K : ℝ} (hK : 0 ≤ K) :
    -3 ≤ fss_U R K ∧ fss_U R K ≤ 3 :=
  ⟨(fss_order hR hK).1.trans (fss_env_L_le_U hR hK), (fss_order hR hK).2.2.2.2.1⟩

/-- The extension of `L_R` by its value at `0` to the negative axis is lower semicontinuous. -/
theorem fss_env_lsc {R : ℕ} (hR : 1 ≤ R) : LowerSemicontinuous fun K : ℝ ↦ fss_L R (max K 0) := by
  intro x y hy
  have h := (fss_semicont hR).1 (max x 0) (Set.mem_Ici.2 (le_max_right _ _)) y hy
  have ht : Tendsto (fun K : ℝ ↦ max K 0) (𝓝 x) (𝓝[Set.Ici 0] (max x 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.max continuous_const).tendsto x)
      (Eventually.of_forall fun K ↦ le_max_right K 0)
  exact ht.eventually h

/-- The extension of `U_R` by its value at `0` to the negative axis is upper semicontinuous. -/
theorem fss_env_usc {R : ℕ} (hR : 1 ≤ R) : UpperSemicontinuous fun K : ℝ ↦ fss_U R (max K 0) := by
  intro x y hy
  have h := (fss_semicont hR).2 (max x 0) (Set.mem_Ici.2 (le_max_right _ _)) y hy
  have ht : Tendsto (fun K : ℝ ↦ max K 0) (𝓝 x) (𝓝[Set.Ici 0] (max x 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.max continuous_const).tendsto x)
      (Eventually.of_forall fun K ↦ le_max_right K 0)
  exact ht.eventually h

/-- A function on `[0, ∞)` bounded by `3` whose extension by its value at `0` is measurable is
interval integrable between nonnegative reals. -/
theorem fss_env_intervalIntegrable_of_bdd {f : ℝ → ℝ} (hm : Measurable fun K : ℝ ↦ f (max K 0))
    (hf : ∀ K : ℝ, 0 ≤ K → |f K| ≤ 3) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f volume a b := by
  have hpos : ∀ x ∈ Set.uIoc a b, 0 ≤ x := fun x hx ↦ (le_min ha hb).trans hx.1.le
  have hae : (fun K : ℝ ↦ f (max K 0)) =ᵐ[volume.restrict (Set.uIoc a b)] f :=
    (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx ↦ by
      simp [max_eq_left (hpos x hx)])
  refine (intervalIntegrable_const (c := (3 : ℝ))).mono_fun'
    (hm.aestronglyMeasurable.congr hae) ?_
  exact (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hf x (hpos x hx))

/-- `L_R` is interval integrable between nonnegative couplings. -/
theorem fss_env_intervalIntegrable_L {R : ℕ} (hR : 1 ≤ R) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fss_L R) volume a b :=
  fss_env_intervalIntegrable_of_bdd (fss_env_lsc hR).measurable
    (fun _ hK ↦ abs_le.2 (fss_env_L_bounds hR hK)) ha hb

/-- `U_R` is interval integrable between nonnegative couplings. -/
theorem fss_env_intervalIntegrable_U {R : ℕ} (hR : 1 ≤ R) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fss_U R) volume a b :=
  fss_env_intervalIntegrable_of_bdd (fss_env_usc hR).measurable
    (fun _ hK ↦ abs_le.2 (fss_env_U_bounds hR hK)) ha hb

/-- **(C) Envelopes.** For `R ≥ 1` and `T ≥ 0`:
`A_R(T) ≤ A_{R+1}(T) ≤ ψ(T) ≤ B_{R+1}(T) ≤ B_R(T)`. -/
theorem fss_envelope {R : ℕ} (hR : 1 ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    fss_A R T ≤ fss_A (R + 1) T ∧ fss_A (R + 1) T ≤ isoPressure T ∧
      isoPressure T ≤ fss_B (R + 1) T ∧ fss_B (R + 1) T ≤ fss_B R T := by
  have hR1 : 1 ≤ R + 1 := by omega
  have iL := fss_env_intervalIntegrable_L hR le_rfl hT
  have iL1 := fss_env_intervalIntegrable_L hR1 le_rfl hT
  have iU := fss_env_intervalIntegrable_U hR le_rfl hT
  have iU1 := fss_env_intervalIntegrable_U hR1 le_rfl hT
  have iE := zeroField_U_intervalIntegrable (le_refl (0 : ℝ)) hT
  have h1 := intervalIntegral.integral_mono_on hT iL iL1
    fun K hK ↦ (fss_order hR hK.1).2.1
  have h2 := intervalIntegral.integral_mono_on hT iL1 iE
    fun K hK ↦ (fss_energy_mem hR1 hK.1).1
  have h3 := intervalIntegral.integral_mono_on hT iE iU1
    fun K hK ↦ (fss_energy_mem hR1 hK.1).2.1
  have h4 := intervalIntegral.integral_mono_on hT iU1 iU
    fun K hK ↦ (fss_order hR hK.1).2.2.2.1
  rw [zeroField_thermal_integral hT]
  unfold fss_A fss_B
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **(C) First-level envelopes.** `A_1(T) = log 2` and `B_1(T) = log 2 + (1/2) log cosh 6T`. -/
theorem fss_level_one_env {T : ℝ} (hT : 0 ≤ T) :
    fss_A 1 T = Real.log 2 ∧ fss_B 1 T = Real.log 2 + Real.log (Real.cosh (6 * T)) / 2 := by
  have hpos : ∀ K ∈ Set.uIcc 0 T, 0 ≤ K := fun K hK ↦ by
    rw [Set.uIcc_of_le hT] at hK
    exact hK.1
  constructor
  · unfold fss_A
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      fun K hK ↦ (fss_level_one (hpos K hK)).1]
    simp
  · unfold fss_B
    have hcongr : ∫ K in (0 : ℝ)..T, fss_U 1 K =
        ∫ K in (0 : ℝ)..T, 3 * (Real.sinh (6 * K) / Real.cosh (6 * K)) :=
      intervalIntegral.integral_congr fun K hK ↦ by
        simp only [(fss_level_one (hpos K hK)).2, Real.tanh_eq_sinh_div_cosh]
    have hderiv : ∀ K ∈ Set.uIcc 0 T, HasDerivAt (fun s : ℝ ↦ Real.log (Real.cosh (6 * s)) / 2)
        (3 * (Real.sinh (6 * K) / Real.cosh (6 * K))) K := by
      intro K _
      have h6 : HasDerivAt (fun s : ℝ ↦ 6 * s) 6 K := by
        simpa using (hasDerivAt_id K).const_mul (6 : ℝ)
      have hl := (h6.cosh.log (Real.cosh_pos _).ne').div_const 2
      convert hl using 1
      ring
    have hint : IntervalIntegrable (fun K : ℝ ↦ 3 * (Real.sinh (6 * K) / Real.cosh (6 * K)))
        volume 0 T :=
      (continuous_const.mul ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
        fun x ↦ (Real.cosh_pos _).ne')).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp

end Ising3D
