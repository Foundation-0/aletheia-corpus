import Ising.PaperII.Results.CriticalPhenomena.UniformHotMoments
import Ising.PaperII.Results.Pressure.ExactSolution
import Ising.PaperII.Results.Pressure.Bounds

/-!
# Paper II, revision 6a8987da: section 8, part C

Theorems: critical_row, critical_moment_edge, heat_difference_error_row.

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.

The proofs follow 08:109-174. The helper lemmas `chR6aC_aux_*` give the upper edge of a
probability measure carried by `[0, 1]` (the limit of its `Lⁿ` norms, and the criterion for
`1 ∈ supp ν`), the bound `m_sp² ≤ 4 r m_r`, the inequality `y_c - y ≤ 4 r m_r(y)` below `T_c`, the
beta integral of the row `n²`, and the upper limit `ŷ_n → y_c` from C103.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-! ### The upper edge of a probability measure carried by `[0, 1]` -/

/-- The levels `a ∈ [0, 1]` with `ν([a, ∞)) > 0`. -/
def chR6aC_aux_levels (ν : Measure ℝ) : Set ℝ :=
  {a | a ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < ν (Set.Ici a)}

/-- The upper edge `sup {a ∈ [0, 1] : ν([a, ∞)) > 0}` of `ν` (the top of its support). -/
def chR6aC_aux_edge (ν : Measure ℝ) : ℝ := sSup (chR6aC_aux_levels ν)

/-- The levels are bounded above by `1`. -/
theorem chR6aC_aux_levels_bdd (ν : Measure ℝ) : BddAbove (chR6aC_aux_levels ν) :=
  ⟨1, fun _ ha ↦ ha.1.2⟩

/-- `0` is a level of a probability measure carried by `[0, 1]`. -/
theorem chR6aC_aux_zero_mem (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) : (0 : ℝ) ∈ chR6aC_aux_levels ν := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  have h1 : ν (Set.Icc 0 1) = 1 := (prob_compl_eq_zero_iff measurableSet_Icc).1 hν
  have h2 := measure_mono (μ := ν) (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0)
  rw [h1] at h2
  exact zero_lt_one.trans_le h2

/-- `0 ≤ edge ν ≤ 1`. -/
theorem chR6aC_aux_edge_mem (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) : 0 ≤ chR6aC_aux_edge ν ∧ chR6aC_aux_edge ν ≤ 1 :=
  ⟨le_csSup (chR6aC_aux_levels_bdd ν) (chR6aC_aux_zero_mem ν hν),
    csSup_le ⟨0, chR6aC_aux_zero_mem ν hν⟩ fun _ ha ↦ ha.1.2⟩

/-- Above the edge, `ν([a, ∞)) = 0`. -/
theorem chR6aC_aux_Ici_null (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) {a : ℝ} (ha : chR6aC_aux_edge ν < a) : ν (Set.Ici a) = 0 := by
  by_contra h
  have hpos : 0 < ν (Set.Ici a) := pos_iff_ne_zero.2 h
  have h0 := (chR6aC_aux_edge_mem ν hν).1
  rcases le_or_gt a 1 with ha1 | ha1
  · have hmem : a ∈ chR6aC_aux_levels ν := ⟨⟨by linarith, ha1⟩, hpos⟩
    exact absurd (le_csSup (chR6aC_aux_levels_bdd ν) hmem) (not_le.2 ha)
  · have hsub : Set.Ici a ⊆ (Set.Icc 0 1)ᶜ := fun x hx hx' ↦ by
      have := hx'.2
      have := Set.mem_Ici.1 hx
      linarith
    exact h (measure_mono_null hsub hν)

/-- Above the edge, almost every point lies in `[0, 1]` below `a`. -/
theorem chR6aC_aux_ae_lt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) {a : ℝ} (ha : chR6aC_aux_edge ν < a) :
    ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 ∧ x < a := by
  have h2 : ∀ᵐ x ∂ν, x ∉ Set.Ici a := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ by simpa using hx) (chR6aC_aux_Ici_null ν hν ha)
  filter_upwards [Ising3D.exAB_ae_mem ν hν, h2] with x hx1 hx2
  exact ⟨hx1, not_le.1 hx2⟩

/-- The powers `x^n` are integrable. -/
theorem chR6aC_aux_integrable_pow (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) ν :=
  Ising3D.exAB_integrable_of_bound ν hν _ (continuous_pow n).aestronglyMeasurable 1
    fun t ht ↦ by
      rw [abs_of_nonneg (pow_nonneg ht.1 n)]
      exact pow_le_one₀ ht.1 ht.2

/-- The moments are nonnegative. -/
theorem chR6aC_aux_moment_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (n : ℕ) : 0 ≤ ∫ x, x ^ n ∂ν :=
  integral_nonneg_of_ae ((Ising3D.exAB_ae_mem ν hν).mono fun _ hx ↦ pow_nonneg hx.1 n)

/-- The moments are at most `1`. -/
theorem chR6aC_aux_moment_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (n : ℕ) : ∫ x, x ^ n ∂ν ≤ 1 := by
  have h := integral_mono_ae (chR6aC_aux_integrable_pow ν hν n) (integrable_const (1 : ℝ))
    ((Ising3D.exAB_ae_mem ν hν).mono fun _ hx ↦ pow_le_one₀ hx.1 hx.2)
  simpa using h

/-- Above the edge: `∫ x^n dν ≤ a^n`. -/
theorem chR6aC_aux_moment_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) {a : ℝ} (ha : chR6aC_aux_edge ν < a) (n : ℕ) :
    ∫ x, x ^ n ∂ν ≤ a ^ n := by
  have h := integral_mono_ae (chR6aC_aux_integrable_pow ν hν n) (integrable_const (a ^ n))
    ((chR6aC_aux_ae_lt ν hν ha).mono fun _ hx ↦ pow_le_pow_left₀ hx.1.1 hx.2.le n)
  simpa using h

/-- At a level `b`: `ν([b, ∞)) b^n ≤ ∫ x^n dν`. -/
theorem chR6aC_aux_moment_ge (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) {b : ℝ} (hb : b ∈ chR6aC_aux_levels ν) (n : ℕ) :
    ν.real (Set.Ici b) * b ^ n ≤ ∫ x, x ^ n ∂ν := by
  have h := integral_mono_ae ((integrable_const (b ^ n)).indicator measurableSet_Ici)
    (chR6aC_aux_integrable_pow ν hν n) ((Ising3D.exAB_ae_mem ν hν).mono fun x hx ↦ by
      by_cases hxb : x ∈ Set.Ici b
      · rw [Set.indicator_of_mem hxb]
        exact pow_le_pow_left₀ hb.1.1 hxb n
      · rw [Set.indicator_of_notMem hxb]
        exact pow_nonneg hx.1 n)
  rwa [integral_indicator_const _ measurableSet_Ici, smul_eq_mul] at h

/-- **The `Lⁿ` norms tend to the edge**: `(∫ x^n dν)^{1/n} → edge ν`. -/
theorem chR6aC_aux_tendsto_root (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) :
    Tendsto (fun n : ℕ ↦ (∫ x, x ^ n ∂ν) ^ (1 / (n : ℝ))) atTop
      (𝓝 (chR6aC_aux_edge ν)) := by
  have hs0 := (chR6aC_aux_edge_mem ν hν).1
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall fun n ↦
        ha0.trans_le (Real.rpow_nonneg (chR6aC_aux_moment_nonneg ν hν n) _)
    obtain ⟨b, hb, hab⟩ := exists_lt_of_lt_csSup ⟨0, chR6aC_aux_zero_mem ν hν⟩ ha
    set c := ν.real (Set.Ici b) with hcdef
    have hc : 0 < c := by
      rw [hcdef, measureReal_def]
      exact ENNReal.toReal_pos hb.2.ne' (measure_ne_top ν _)
    have hlim : Tendsto (fun n : ℕ ↦ c ^ (1 / (n : ℝ)) * b) atTop (𝓝 (c ^ (0 : ℝ) * b)) :=
      (((Real.continuousAt_const_rpow hc.ne').tendsto).comp
        tendsto_one_div_atTop_nhds_zero_nat).mul_const b
    rw [Real.rpow_zero, one_mul] at hlim
    filter_upwards [(tendsto_order.1 hlim).1 a hab, eventually_ge_atTop 1] with n hn hn1
    refine hn.trans_le ?_
    have hle := chR6aC_aux_moment_ge ν hν hb n
    have hb0 := hb.1.1
    have hcb : 0 ≤ c * b ^ n := by positivity
    calc c ^ (1 / (n : ℝ)) * b = (c * b ^ n) ^ (1 / (n : ℝ)) := by
          rw [Real.mul_rpow hc.le (pow_nonneg hb0 n), one_div,
            Real.pow_rpow_inv_natCast hb0 (by omega)]
      _ ≤ _ := Real.rpow_le_rpow hcb hle (by positivity)
  · obtain ⟨a', ha', ha'a⟩ := exists_between ha
    filter_upwards [eventually_ge_atTop 1] with n hn1
    refine lt_of_le_of_lt ?_ ha'a
    calc (∫ x, x ^ n ∂ν) ^ (1 / (n : ℝ)) ≤ (a' ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (chR6aC_aux_moment_nonneg ν hν n) (chR6aC_aux_moment_le ν hν ha' n)
            (by positivity)
      _ = a' := by rw [one_div, Real.pow_rpow_inv_natCast (by linarith) (by omega)]

/-- `1 ∈ supp ν` exactly when the edge is `1`. -/
theorem chR6aC_aux_one_mem_support_iff (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) : (1 : ℝ) ∈ ν.support ↔ chR6aC_aux_edge ν = 1 := by
  have hs1 := (chR6aC_aux_edge_mem ν hν).2
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro h
    by_contra hne
    have hlt : chR6aC_aux_edge ν < 1 := lt_of_le_of_ne hs1 hne
    have h1 := h (Set.Ioi ((chR6aC_aux_edge ν + 1) / 2)) (Ioi_mem_nhds (by linarith))
    have h2 := chR6aC_aux_Ici_null ν hν
      (show chR6aC_aux_edge ν < (chR6aC_aux_edge ν + 1) / 2 by linarith)
    exact absurd (measure_mono_null Set.Ioi_subset_Ici_self h2) h1.ne'
  · intro h U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨b, hb, hab⟩ := exists_lt_of_lt_csSup ⟨0, chR6aC_aux_zero_mem ν hν⟩
      (show 1 - ε < chR6aC_aux_edge ν by rw [h]; linarith)
    have hsub : Set.Ici b ⊆ U ∪ (Set.Icc 0 1)ᶜ := by
      intro x hx
      by_cases hx1 : x ≤ 1
      · left
        apply hball
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith [Set.mem_Ici.1 hx], by linarith⟩
      · right
        intro hx'
        exact hx1 hx'.2
    have h3 := (measure_mono hsub).trans (measure_union_le (μ := ν) U (Set.Icc (0 : ℝ) 1)ᶜ)
    rw [hν, add_zero] at h3
    exact hb.2.trans_le h3

/-- Below `1`: the moments are dominated by a geometric sequence `a^n`, `a < 1`. -/
theorem chR6aC_aux_geom_of_lt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (h : chR6aC_aux_edge ν < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ n : ℕ, ∫ x, x ^ n ∂ν ≤ a ^ n :=
  ⟨(chR6aC_aux_edge ν + 1) / 2, by linarith [(chR6aC_aux_edge_mem ν hν).1], by linarith,
    chR6aC_aux_moment_le ν hν (by linarith)⟩

/-! ### The moments `m_n(y)` as moments of `ν_y` -/

/-- `B_0 = 1/2`. -/
theorem chR6aC_aux_Bval_zero (y : ℝ) : Bval 0 y = 1 / 2 := by
  simp [Bval, Bpoly, Cpoly]

/-- `m_0(y) = 1`. -/
theorem chR6aC_aux_moment_zero (y : ℝ) : moment 0 y = 1 := by
  rw [moment, chR6aC_aux_Bval_zero]
  norm_num

/-- For `0 < y ≤ 1` and every `n`: `m_n(y) = ∫ λ^n dν_y`, `ν_y = ν_K` at `K = -¼ log y`. -/
theorem chR6aC_aux_moment_eq_integral (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (n : ℕ) :
    moment n y = ∫ x, x ^ n ∂(Ising3D.exAG_nu (Ising3D.p2F_K y)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [chR6aC_aux_moment_zero]
    simp
  · rw [chP_aux_moment_eq n hn y hy0,
      Ising3D.exAG_nu_moment _ (Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩)]

/-- `0 ≤ m_n(y) ≤ 1` for `0 < y ≤ 1`. -/
theorem chR6aC_aux_moment_mem (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (n : ℕ) :
    0 ≤ moment n y ∧ moment n y ≤ 1 := by
  rw [chR6aC_aux_moment_eq_integral y hy0 hy1 n]
  exact ⟨chR6aC_aux_moment_nonneg _ (Ising3D.exAG_nu_support _) n,
    chR6aC_aux_moment_le_one _ (Ising3D.exAG_nu_support _) n⟩

/-! ### `m_sp² ≤ 4 r m_r` (proof of `thm:critical-row`, 08:150-152) -/

/-- `1/(1 - t w) ≤ r + t^r/(1 - w)` for `t ∈ [0, 1]`, `w ∈ [0, 1)`. -/
theorem chR6aC_aux_resolvent_le (t w : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw0 : 0 ≤ w)
    (hw1 : w < 1) (r : ℕ) : 1 / (1 - t * w) ≤ r + t ^ r / (1 - w) := by
  have hx0 : 0 ≤ t * w := mul_nonneg ht0 hw0
  have hxw : t * w ≤ w := mul_le_of_le_one_left hw0 ht1
  have hx1 : 0 < 1 - t * w := by linarith
  have hw : 0 < 1 - w := by linarith
  have hgeom := mul_neg_geom_sum (t * w) r
  have hsum : ∑ j ∈ Finset.range r, (t * w) ^ j ≤ r := by
    have := Finset.sum_le_card_nsmul (Finset.range r) (fun j ↦ (t * w) ^ j) 1
      fun j _ ↦ pow_le_one₀ hx0 (by linarith)
    simpa using this
  have hpow : (t * w) ^ r ≤ t ^ r := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (pow_nonneg ht0 r) (pow_le_one₀ hw0 hw1.le)
  have h3 : t ^ r ≤ t ^ r / (1 - w) * (1 - t * w) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ht0 r)
  rw [div_le_iff₀ hx1]
  nlinarith [mul_le_mul_of_nonneg_left hsum hx1.le]

/-- `m(K, h) ≤ r tanh h + M_r(K)/tanh h` for `K ≥ 0`, `h > 0`. -/
theorem chR6aC_aux_mag_le (K : ℝ) (hK : 0 ≤ K) (r : ℕ) (h : ℝ) (hh : 0 < h) :
    Ising3D.exAG_mag K h ≤ r * Real.tanh h + Ising3D.exAE_M r K / Real.tanh h := by
  obtain ⟨hint, heq⟩ := Ising3D.exAG_mag_formula K hK h hh
  have hu := Ising3D.exAP_tanh_pos h hh
  have hu1 : Real.tanh h < 1 := Real.tanh_lt_one h
  set u := Real.tanh h
  have hw0 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hw1 : 1 - u ^ 2 < 1 := by nlinarith
  have hν := Ising3D.exAG_nu_support K
  have hpow := chR6aC_aux_integrable_pow (Ising3D.exAG_nu K) hν r
  have hb : ∫ t, 1 / (1 - t * (1 - u ^ 2)) ∂(Ising3D.exAG_nu K) ≤
      r + Ising3D.exAE_M r K / u ^ 2 := by
    calc _ ≤ ∫ t, ((r : ℝ) + t ^ r / (1 - (1 - u ^ 2))) ∂(Ising3D.exAG_nu K) := by
          refine integral_mono_ae hint ((integrable_const _).add (hpow.div_const _)) ?_
          filter_upwards [Ising3D.exAB_ae_mem _ hν] with t ht
          exact chR6aC_aux_resolvent_le t _ ht.1 ht.2 hw0 hw1 r
      _ = r + Ising3D.exAE_M r K / u ^ 2 := by
          rw [integral_add (integrable_const _) (hpow.div_const _), integral_const, integral_div,
            Ising3D.exAG_nu_moment K hK r]
          simp
  rw [heq]
  calc u * ∫ t, 1 / (1 - t * (1 - u ^ 2)) ∂(Ising3D.exAG_nu K)
      ≤ u * (r + Ising3D.exAE_M r K / u ^ 2) := mul_le_mul_of_nonneg_left hb hu.le
    _ = r * u + Ising3D.exAE_M r K / u := by
        field_simp

/-- `m_sp(K) ≤ r u + M_r(K)/u` for `0 < u < 1` (`u = tanh h`). -/
theorem chR6aC_aux_msp_le (K : ℝ) (hK : 0 ≤ K) (r : ℕ) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    Ising3D.spontaneousMagnetization K ≤ r * u + Ising3D.exAE_M r K / u := by
  have hh := Real.artanh_pos ⟨hu0, hu1⟩
  have ht := Real.tanh_artanh ⟨by linarith, hu1⟩
  have hmono : MonotoneOn (Ising3D.exAG_mag K) (Set.Ioi 0) :=
    ((Ising3D.exAG_pressure_convex _).subset (Set.subset_univ _) (convex_Ioi 0)).monotoneOn_deriv
      fun x hx ↦ (Ising3D.exAG_mag_hasDerivAt _ hK x hx).differentiableAt
  have h1 : Ising3D.spontaneousMagnetization K ≤ Ising3D.exAG_mag K (Real.artanh u) := by
    refine le_of_tendsto (Ising3D.exAG_mag_tendsto _ hK) ?_
    filter_upwards [Ioo_mem_nhdsGT hh] with h' hh'
    exact hmono hh'.1 hh hh'.2.le
  have h2 := chR6aC_aux_mag_le K hK r _ hh
  rw [ht] at h2
  exact h1.trans h2

/-- **`m_sp² ≤ 4 r m_r`** (08:150-152). -/
theorem chR6aC_aux_msp_sq_le (K : ℝ) (hK : 0 ≤ K) (r : ℕ) (hr : 1 ≤ r) :
    Ising3D.spontaneousMagnetization K ^ 2 ≤ 4 * r * Ising3D.exAE_M r K := by
  have hM := Ising3D.exAP_M_nonneg K hK r
  have hm0 := Ising3D.spontaneousMagnetization_nonneg K
  have hm1 := Ising3D.spontaneousMagnetization_le_one K
  set m := Ising3D.spontaneousMagnetization K
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rcases hm0.eq_or_lt with h0 | h0
  · rw [← h0, sq, zero_mul]
    positivity
  · have hu0 : 0 < m / (2 * r) := by positivity
    have hu1 : m / (2 * r) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have h := chR6aC_aux_msp_le K hK r _ hu0 hu1
    rw [div_div_eq_mul_div] at h
    have e : (r : ℝ) * (m / (2 * r)) = m / 2 := by field_simp
    rw [e] at h
    have h' : m / 2 ≤ Ising3D.exAE_M r K * (2 * r) / m := by linarith
    rw [le_div_iff₀ h0] at h'
    nlinarith

/-- **`y_c - y ≤ 4 r m_r(y)`** for `0 < y ≤ y_c`, `r ≥ 1` (08:153-156). -/
theorem chR6aC_aux_gap_le (y : ℝ) (hy0 : 0 < y) (hyc : y ≤ Real.exp (-4 * critCoupling))
    (r : ℕ) (hr : 1 ≤ r) : Real.exp (-4 * critCoupling) - y ≤ 4 * r * moment r y := by
  have hc := Ising3D.criticalCoupling_pos
  have hcc := chCr_aux_critCoupling_eq
  have hyc1 : Real.exp (-4 * critCoupling) < 1 := Real.exp_lt_one_iff.2 (by rw [hcc]; linarith)
  have hy1 : y ≤ 1 := by linarith
  rw [chP_aux_moment_eq r hr y hy0]
  have hM := Ising3D.exAP_M_nonneg _ (Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩) r
  rcases hyc.eq_or_lt with heq | hlt
  · rw [sub_eq_zero.2 heq.symm]
    exact mul_nonneg (by positivity) hM
  set K := Ising3D.p2F_K y with hKdef
  have hyK : y = Real.exp (-4 * K) := by
    rw [hKdef, Ising3D.p2F_K, show -4 * (-(1 / 4) * Real.log y) = Real.log y by ring,
      Real.exp_log hy0]
  have hKc : Ising3D.criticalCoupling < K := by
    rw [hyK, hcc, Real.exp_lt_exp] at hlt
    linarith
  have hK0 : 0 < K := hc.trans hKc
  set θ := Ising3D.criticalCoupling / K with hθdef
  have hθ0 : 0 < θ := div_pos hc hK0
  have hθ1 : θ < 1 := (div_lt_one hK0).2 hKc
  have hconv := convexOn_exp.2 (Set.mem_univ (-4 * K)) (Set.mem_univ 0) hθ0.le
    (by linarith : (0 : ℝ) ≤ 1 - θ) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
  have e : θ * (-4 * K) = -4 * Ising3D.criticalCoupling := by
    rw [hθdef]
    field_simp
  rw [e, ← hyK] at hconv
  have hmf := Ising3D.chCr_aux_mf_sharp hKc.le
  have hsq := chR6aC_aux_msp_sq_le K hK0.le r hr
  rw [hcc]
  have hθsq : θ ^ 2 ≤ θ := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hθ1.le) hy0.le]


/-! ### The beta integral and the lower bound `y_c ≤ ŷ_n` -/

/-- `m_r` is continuous. -/
theorem chR6aC_aux_moment_continuous (r : ℕ) : Continuous (moment r) := by
  unfold moment Bval
  exact (continuous_const.mul (((continuous_const.sub continuous_id).div_const 4).pow r)).mul
    (Polynomial.continuous_aeval _)

/-- `∫_0^1 y^a (1 - y)^b dy = a! b!/(a + b + 1)!`. -/
theorem chR6aC_aux_beta (a b : ℕ) :
    ∫ y in (0 : ℝ)..1, y ^ a * (1 - y) ^ b =
      (a.factorial * b.factorial : ℝ) / (a + b + 1).factorial := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, Nat.factorial_zero, Nat.cast_one,
      add_zero]
    rw [zero_pow (by omega), sub_zero, Nat.factorial_succ]
    push_cast
    field_simp
  | succ b ih =>
    have e : ∀ y : ℝ, y ^ a * (1 - y) ^ (b + 1) =
        y ^ a * (1 - y) ^ b - y ^ (a + 1) * (1 - y) ^ b := fun y ↦ by ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ih a, ih (a + 1),
      show a + (b + 1) + 1 = (a + b + 1) + 1 by ring, show a + 1 + b + 1 = (a + b + 1) + 1 by ring,
      Nat.factorial_succ (a + b + 1), Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    field_simp
    ring

/-- **The beta integral** (08:157-161):
`∫_0^1 y^n m_{n²}(y) dy = bracket/(4(n² + 1)(n + 1)(n + 2))`. -/
theorem chR6aC_aux_integral_eq (n : ℕ) (hn : 1 ≤ n) :
    ∫ y in (0 : ℝ)..1, y ^ n * moment (n ^ 2) y =
      (critRowBracket n : ℝ) / (4 * (((n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have hfun : ∀ y : ℝ, y ^ n * moment (n ^ 2) y = ∑ k ∈ Finset.range (2 * n ^ 2 + 1),
      2 * (((Bpoly (n ^ 2)).coeff k : ℚ) : ℝ) / 4 ^ (n ^ 2) *
        (y ^ (n + k) * (1 - y) ^ (n ^ 2)) := by
    intro y
    rw [moment, chR84A_aux_Bval_eq_sum _ hn2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, pow_add]
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  simp_rw [intervalIntegral.integral_const_mul, chR6aC_aux_beta]
  rw [critRowBracket]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc := Nat.add_choose_mul_factorial_mul_factorial (n + k) (n ^ 2 + 1)
  rw [show n + k + (n ^ 2 + 1) = n ^ 2 + n + k + 1 by ring] at hc
  have hc' : ((Nat.choose (n ^ 2 + n + k + 1) (n ^ 2 + 1) : ℕ) : ℝ) * (n + k).factorial *
      (n ^ 2 + 1).factorial = (n ^ 2 + n + k + 1).factorial := by exact_mod_cast hc
  have hch : ((Nat.choose (n ^ 2 + n + k + 1) (n ^ 2 + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hf1 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hf2 : ((n ^ 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [show n + k + n ^ 2 + 1 = n ^ 2 + n + k + 1 by ring, ← hc', Nat.factorial_succ (n ^ 2)]
  push_cast
  field_simp
  ring

/-- **The lower bound** (08:162-164): `y_c^{n+2}/(4n²(n+1)(n+2)) ≤ ∫_0^1 y^n m_{n²}(y) dy`. -/
theorem chR6aC_aux_integral_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-4 * critCoupling) ^ (n + 2) /
        (4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
      ∫ y in (0 : ℝ)..1, y ^ n * moment (n ^ 2) y := by
  set yc := Real.exp (-4 * critCoupling) with hyc
  have hc := chR84B_aux_critCoupling_pos
  have hyc0 : 0 < yc := Real.exp_pos _
  have hyc1 : yc < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcont : Continuous fun y : ℝ ↦ y ^ n * moment (n ^ 2) y :=
    (continuous_pow n).mul (chR6aC_aux_moment_continuous _)
  have hII : ∀ a b : ℝ, IntervalIntegrable (fun y ↦ y ^ n * moment (n ^ 2) y) volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 yc) (hII yc 1)]
  have h2 : 0 ≤ ∫ y in yc..1, y ^ n * moment (n ^ 2) y :=
    intervalIntegral.integral_nonneg hyc1.le fun y hy ↦ mul_nonneg
      (pow_nonneg (hyc0.le.trans hy.1) n) (chR6aC_aux_moment_mem y (hyc0.trans_le hy.1) hy.2 _).1
  have h1 : ∫ y in (0 : ℝ)..yc, y ^ n * ((yc - y) / (4 * ((n ^ 2 : ℕ) : ℝ))) ≤
      ∫ y in (0 : ℝ)..yc, y ^ n * moment (n ^ 2) y := by
    refine intervalIntegral.integral_mono_on hyc0.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hII 0 yc) fun y hy ↦ ?_
    rcases hy.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_pow (by omega), zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0.le n)
      rw [div_le_iff₀ (by positivity)]
      have := chR6aC_aux_gap_le y h0 hy.2 (n ^ 2) hn2
      linarith
  have h3 : ∫ y in (0 : ℝ)..yc, y ^ n * ((yc - y) / (4 * ((n ^ 2 : ℕ) : ℝ))) =
      yc ^ (n + 2) / (4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    have e : ∀ y : ℝ, y ^ n * ((yc - y) / (4 * ((n ^ 2 : ℕ) : ℝ))) =
        yc / (4 * ((n ^ 2 : ℕ) : ℝ)) * y ^ n - 1 / (4 * ((n ^ 2 : ℕ) : ℝ)) * y ^ (n + 1) :=
      fun y ↦ by ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, zero_pow (by omega),
      zero_pow (by omega)]
    push_cast
    field_simp
    ring
  linarith

/-- For `n ≥ 1`: the bracket is positive, `ŷ_n^{n+2}` is the bracket, and `y_c ≤ ŷ_n`. -/
theorem chR6aC_aux_row_facts (n : ℕ) (hn : 1 ≤ n) :
    0 < critRowBracket n ∧ critRowY n ^ (n + 2) = critRowBracket n ∧
      Real.exp (-4 * critCoupling) ≤ critRowY n := by
  have hI := chR6aC_aux_integral_eq n hn
  have hge := chR6aC_aux_integral_ge n hn
  set yc := Real.exp (-4 * critCoupling) with hyc
  have hyc0 : 0 < yc := Real.exp_pos _
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 0 < 4 * (((n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
  have h1 : yc ^ (n + 2) / (4 * (((n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 2))) ≤
      yc ^ (n + 2) / (4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  rw [hI] at hge
  have hB : yc ^ (n + 2) ≤ (critRowBracket n : ℝ) :=
    (div_le_div_iff_of_pos_right hD).1 (h1.trans hge)
  have hB0 : (0 : ℝ) < critRowBracket n := (pow_pos hyc0 _).trans_le hB
  have hpow : critRowY n ^ (n + 2) = critRowBracket n := by
    rw [critRowY, show 1 / ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ)⁻¹ by push_cast; ring]
    exact Real.rpow_inv_natCast_pow hB0.le (by omega)
  refine ⟨by exact_mod_cast hB0, hpow, ?_⟩
  rw [← hpow] at hB
  exact (pow_le_pow_iff_left₀ hyc0.le (Real.rpow_nonneg hB0.le _) (by omega)).1 hB

/-! ### The upper limit `ŷ_n → y_c` (08:165-170, by C103) -/

/-- **The upper limit**: for `b > y_c`, eventually `ŷ_n ≤ b`. -/
theorem chR6aC_aux_eventually_le (b : ℝ) (hb : Real.exp (-4 * critCoupling) < b) :
    ∀ᶠ n : ℕ in atTop, critRowY n ≤ b := by
  set yc := Real.exp (-4 * critCoupling) with hyc
  have hc := chR84B_aux_critCoupling_pos
  have hyc0 : 0 < yc := Real.exp_pos _
  have hyc1 : yc < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set ε := min ((b - yc) / 2) ((1 - yc) / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε < 1 - yc := (min_le_right _ _).trans_lt (by linarith)
  have hεb : yc + ε < b := by
    have := min_le_left ((b - yc) / 2) ((1 - yc) / 2)
    linarith
  have hε2 : yc + ε < 1 := by linarith
  set a := yc + ε with hadef
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨δ, C, hδ, hC⟩ := uniform_hot_moments ε hε hε1
  have hmC : ∀ y ∈ Set.Icc a 1, ∀ r : ℕ, moment r y * (1 + δ) ^ r ≤ C := by
    intro y hy r
    obtain ⟨hs, hle, -⟩ := hC δ hδ le_rfl y hy
    have hy0 : 0 < y := ha0.trans_le hy.1
    exact (hs.le_tsum r fun j _ ↦
      mul_nonneg (chR6aC_aux_moment_mem y hy0 hy.2 j).1 (by positivity)).trans hle
  have hC1 : 1 ≤ C := by
    have := hmC 1 ⟨hε2.le, le_rfl⟩ 0
    rwa [chR6aC_aux_moment_zero, pow_zero, mul_one] at this
  set q := 1 / (1 + δ) with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    rw [hqdef, div_lt_one (by linarith)]
    linarith
  have hmq : ∀ y ∈ Set.Icc a 1, ∀ r : ℕ, moment r y ≤ C * q ^ r := by
    intro y hy r
    rw [hqdef, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    exact hmC y hy r
  have hI : ∀ n : ℕ, 1 ≤ n →
      ∫ y in (0 : ℝ)..1, y ^ n * moment (n ^ 2) y ≤ a ^ n + C * q ^ (n ^ 2) := by
    intro n hn
    have hcont : Continuous fun y : ℝ ↦ y ^ n * moment (n ^ 2) y :=
      (continuous_pow n).mul (chR6aC_aux_moment_continuous _)
    have hII : ∀ a b : ℝ, IntervalIntegrable (fun y ↦ y ^ n * moment (n ^ 2) y) volume a b :=
      fun a b ↦ hcont.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 a) (hII a 1)]
    have h1 : ∫ y in (0 : ℝ)..a, y ^ n * moment (n ^ 2) y ≤ ∫ y in (0 : ℝ)..a, y ^ n :=
      intervalIntegral.integral_mono_on ha0.le (hII 0 a)
        (Continuous.intervalIntegrable (continuous_pow n) _ _) fun y hy ↦ by
          rcases hy.1.eq_or_lt with h0 | h0
          · rw [← h0, zero_pow (by omega), zero_mul]
          · exact mul_le_of_le_one_right (pow_nonneg h0.le n)
              (chR6aC_aux_moment_mem y h0 (hy.2.trans hε2.le) _).2
    have h2 : ∫ y in a..1, y ^ n * moment (n ^ 2) y ≤ ∫ _ in a..1, C * q ^ (n ^ 2) :=
      intervalIntegral.integral_mono_on hε2.le (hII a 1) intervalIntegrable_const fun y hy ↦ by
        have hy0 : 0 < y := ha0.trans_le hy.1
        have hm := chR6aC_aux_moment_mem y hy0 hy.2 (n ^ 2)
        calc y ^ n * moment (n ^ 2) y ≤ 1 * moment (n ^ 2) y :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hy0.le hy.2) hm.1
          _ ≤ C * q ^ (n ^ 2) := by
              rw [one_mul]
              exact hmq y hy _
    rw [integral_pow, zero_pow (by omega), sub_zero] at h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have h3 : a ^ (n + 1) / ((n : ℝ) + 1) ≤ a ^ n :=
      (div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans
        (pow_le_pow_of_le_one ha0.le hε2.le (by omega))
    have h4 : (1 - a) * (C * q ^ (n ^ 2)) ≤ C * q ^ (n ^ 2) :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    linarith
  have hr : |a / b| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hb0]
    exact hεb
  have hev1 : ∀ᶠ n : ℕ in atTop, q ^ n ≤ a :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).eventually (eventually_le_nhds ha0)
  have hev2 : ∀ᶠ n : ℕ in atTop, 48 * (1 + C) * ((n : ℝ) ^ 4 * (a / b) ^ n) ≤ b ^ 2 := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 hr).const_mul (48 * (1 + C))
    rw [mul_zero] at h
    exact h.eventually (eventually_le_nhds (by positivity))
  filter_upwards [hev1, hev2, eventually_ge_atTop 1] with n h1 h2 hn
  obtain ⟨hB, hpow, -⟩ := chR6aC_aux_row_facts n hn
  have hB0 : (0 : ℝ) < critRowBracket n := by exact_mod_cast hB
  have hI' := hI n hn
  rw [chR6aC_aux_integral_eq n hn] at hI'
  have hqn : q ^ (n ^ 2) ≤ a ^ n := by
    rw [sq, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hq0.le n) h1 n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 0 < 4 * (((n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
  have hP : 4 * (((n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 48 * (n : ℝ) ^ 4 := by
    have h2n : (n : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have h3n : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 6 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul h2n h3n (by positivity) (by positivity)]
  rw [div_le_iff₀ hD] at hI'
  have hab : (a / b) ^ n * b ^ n = a ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  have hCq : a ^ n + C * q ^ (n ^ 2) ≤ (1 + C) * a ^ n := by
    nlinarith [mul_le_mul_of_nonneg_left hqn (by linarith : (0 : ℝ) ≤ C)]
  have hfin : critRowY n ^ (n + 2) ≤ b ^ (n + 2) := by
    rw [hpow]
    calc (critRowBracket n : ℝ)
        ≤ (a ^ n + C * q ^ (n ^ 2)) * (4 * (((n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
          hI'
      _ ≤ ((1 + C) * a ^ n) * (48 * (n : ℝ) ^ 4) :=
          mul_le_mul hCq hP hD.le (by positivity)
      _ = 48 * (1 + C) * ((n : ℝ) ^ 4 * (a / b) ^ n) * b ^ n := by
          rw [← hab]
          ring
      _ ≤ b ^ 2 * b ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = b ^ (n + 2) := by ring
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hB0.le _) hb0.le (by omega)).1 hfin

/-- `ŷ_n → y_c`. -/
theorem chR6aC_aux_tendsto : Tendsto critRowY atTop (𝓝 (Real.exp (-4 * critCoupling))) := by
  rw [tendsto_order]
  refine ⟨fun c hc' ↦ ?_, fun c hc' ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact hc'.trans_le (chR6aC_aux_row_facts n hn).2.2
  · obtain ⟨b, hb1, hb2⟩ := exists_between hc'
    filter_upwards [chR6aC_aux_eventually_le b hb1] with n hn
    exact hn.trans_lt hb2


/-! ### The edge of `ν_y` and the critical point -/

/-- `c^{1/n} → 1` for `c > 0`. -/
theorem chR6aC_aux_const_rpow_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ c ^ (1 / (n : ℝ))) atTop (𝓝 (c ^ (0 : ℝ))) :=
    ((Real.continuousAt_const_rpow hc.ne').tendsto).comp tendsto_one_div_atTop_nhds_zero_nat
  rwa [Real.rpow_zero] at h

/-- `m_n(y)^{1/n} → ℓ(y)`, the edge of `ν_y` (`0 < y ≤ 1`). -/
theorem chR6aC_aux_moment_root (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Tendsto (fun n : ℕ ↦ moment n y ^ (1 / (n : ℝ))) atTop
      (𝓝 (chR6aC_aux_edge (Ising3D.exAG_nu (Ising3D.p2F_K y)))) := by
  simp_rw [chR6aC_aux_moment_eq_integral y hy0 hy1]
  exact chR6aC_aux_tendsto_root _ (Ising3D.exAG_nu_support _)

/-- Below `y_c` the coupling exceeds `K_c`. -/
theorem chR6aC_aux_K_gt (y : ℝ) (hy0 : 0 < y) (hlt : y < Real.exp (-4 * critCoupling)) :
    Ising3D.criticalCoupling < Ising3D.p2F_K y := by
  have h := Real.log_lt_log hy0 hlt
  rw [Real.log_exp, chCr_aux_critCoupling_eq] at h
  rw [Ising3D.p2F_K]
  linarith

/-- **The edge of `ν_y` is `1` exactly when `y ≤ y_c`** (08:109-123): below `T_c` by
`m_sp² ≤ 4 n m_n`, at `T_c` by the divergence of `Σ m_n` (C95), above `T_c` by C103. -/
theorem chR6aC_aux_edge_eq_one_iff (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    chR6aC_aux_edge (Ising3D.exAG_nu (Ising3D.p2F_K y)) = 1 ↔
      y ≤ Real.exp (-4 * critCoupling) := by
  set yc := Real.exp (-4 * critCoupling) with hyc
  have hν := Ising3D.exAG_nu_support (Ising3D.p2F_K y)
  have hmem := chR6aC_aux_edge_mem _ hν
  have hmom := chR6aC_aux_moment_eq_integral y hy0 hy1
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨δ, C, hδ, hC⟩ := uniform_hot_moments ((y - yc) / 2) (by linarith) (by linarith)
    obtain ⟨hs, hle, -⟩ := hC δ hδ le_rfl y ⟨by linarith, hy1⟩
    have hmC : ∀ r : ℕ, moment r y * (1 + δ) ^ r ≤ C := fun r ↦
      (hs.le_tsum r fun j _ ↦
        mul_nonneg (chR6aC_aux_moment_mem y hy0 hy1 j).1 (by positivity)).trans hle
    have hC1 : 1 ≤ C := by
      have := hmC 0
      rwa [chR6aC_aux_moment_zero, pow_zero, mul_one] at this
    have hq0 : 0 < 1 / (1 + δ) := by positivity
    have hq1 : 1 / (1 + δ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hup : Tendsto (fun n : ℕ ↦ C ^ (1 / (n : ℝ)) * (1 / (1 + δ))) atTop
        (𝓝 (1 * (1 / (1 + δ)))) :=
      (chR6aC_aux_const_rpow_tendsto C (by linarith)).mul_const _
    have hlim := chR6aC_aux_moment_root y hy0 hy1
    rw [h] at hlim
    have hle1 : (1 : ℝ) ≤ 1 * (1 / (1 + δ)) := by
      refine le_of_tendsto_of_tendsto hlim hup ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hb : moment n y ≤ C * (1 / (1 + δ)) ^ n := by
        rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
        exact hmC n
      calc moment n y ^ (1 / (n : ℝ)) ≤ (C * (1 / (1 + δ)) ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (chR6aC_aux_moment_mem y hy0 hy1 n).1 hb (by positivity)
        _ = C ^ (1 / (n : ℝ)) * (1 / (1 + δ)) := by
            rw [Real.mul_rpow (by linarith) (by positivity), one_div (n : ℝ),
              Real.pow_rpow_inv_natCast hq0.le (by omega)]
    linarith
  · intro h
    by_contra hne
    obtain ⟨a, ha0, ha1, hb⟩ :=
      chR6aC_aux_geom_of_lt _ hν (lt_of_le_of_ne hmem.2 hne)
    have hma : ∀ n : ℕ, moment n y ≤ a ^ n := fun n ↦ by rw [hmom n]; exact hb n
    rcases h.lt_or_eq with hlt | heq
    · have hK := chR6aC_aux_K_gt y hy0 hlt
      have hm := Ising3D.spontaneousMagnetization_pos_of_criticalCoupling_lt hK
      have hK0 : 0 ≤ Ising3D.p2F_K y := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
      have ht : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) ^ 1 * a ^ n)) atTop (𝓝 (4 * 0)) :=
        (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
          (by rw [abs_of_nonneg ha0]; exact ha1)).const_mul 4
      rw [mul_zero] at ht
      obtain ⟨n, hn1, hn⟩ := ((tendsto_order.1 ht).2 _ (pow_pos hm 2)).and
        (eventually_ge_atTop 1) |>.exists
      have hsq := chR6aC_aux_msp_sq_le _ hK0 n hn
      rw [← chP_aux_moment_eq n hn y hy0] at hsq
      have := hma n
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [pow_one] at hn1
      nlinarith
    · have hns := (critical_susceptibility).2.2.2.1
      rw [← hyc, ← heq] at hns
      refine hns (Summable.of_nonneg_of_le (fun n ↦ (chR6aC_aux_moment_mem y hy0 hy1 _).1)
        (fun n ↦ hma (n + 1)) ?_)
      simp_rw [pow_succ']
      exact (summable_geometric_of_lt_one ha0 ha1).mul_left a


/-- **C101 (Theorem `thm:critical-row`, the critical temperature from single rows; 08:128-146).**
For `n ≥ 1` the bracket of (eq:critical-row) is positive, and (proof, 08:157-161, the beta
integral) `∫_0^1 y^n m_{n²}(y) dy = ŷ_n^{n+2}/(4(n² + 1)(n + 1)(n + 2))`. Then
(eq:critical-row-limit): `y_c ≤ ŷ_n` for every `n ≥ 1`, `y_c = inf_{n ≥ 1} ŷ_n = lim ŷ_n`,
`K_c = sup_{n ≥ 1} ¼ log(1/ŷ_n)` and `k_B T_c/J = 4/sup_{n ≥ 1} log(1/ŷ_n)`. -/
theorem critical_row :
    (∀ n : ℕ, 1 ≤ n → 0 < critRowBracket n) ∧
    (∀ n : ℕ, 1 ≤ n → ∫ y in (0 : ℝ)..1, y ^ n * moment (n ^ 2) y =
      critRowY n ^ (n + 2) / (4 * (((n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 2)))) ∧
    (∀ n : ℕ, 1 ≤ n → Real.exp (-4 * critCoupling) ≤ critRowY n) ∧
    Real.exp (-4 * critCoupling) = ⨅ n : {n : ℕ // 1 ≤ n}, critRowY n ∧
    Tendsto critRowY atTop (𝓝 (Real.exp (-4 * critCoupling))) ∧
    BddAbove (Set.range fun n : {n : ℕ // 1 ≤ n} ↦ Real.log (1 / critRowY n)) ∧
    critCoupling = ⨆ n : {n : ℕ // 1 ≤ n}, Real.log (1 / critRowY n) / 4 ∧
    1 / critCoupling = 4 / ⨆ n : {n : ℕ // 1 ≤ n}, Real.log (1 / critRowY n) := by
  set yc := Real.exp (-4 * critCoupling) with hyc
  have hc := chR84B_aux_critCoupling_pos
  have hyc0 : 0 < yc := Real.exp_pos _
  have hlow : ∀ n : ℕ, 1 ≤ n → yc ≤ critRowY n := fun n hn ↦ (chR6aC_aux_row_facts n hn).2.2
  have htend := chR6aC_aux_tendsto
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (1 / critRowY n)) atTop (𝓝 (4 * critCoupling)) := by
    have h := ((Real.continuousAt_log hyc0.ne').tendsto.comp htend).neg
    rw [hyc, Real.log_exp, neg_mul, neg_neg] at h
    refine h.congr fun n ↦ ?_
    simp [one_div, Real.log_inv]
  have hlogle : ∀ n : ℕ, 1 ≤ n → Real.log (1 / critRowY n) ≤ 4 * critCoupling := by
    intro n hn
    have h := Real.log_le_log hyc0 (hlow n hn)
    rw [hyc, Real.log_exp] at h
    rw [one_div, Real.log_inv]
    linarith
  have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
  have hsup : ⨆ n : {n : ℕ // 1 ≤ n}, Real.log (1 / critRowY n) = 4 * critCoupling := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun n ↦ hlogle n n.2) fun w hw ↦ ?_
    obtain ⟨n, hn1, hn⟩ := (((tendsto_order.1 hlog).1 w hw).and (eventually_ge_atTop 1)).exists
    exact ⟨⟨n, hn⟩, hn1⟩
  refine ⟨fun n hn ↦ (chR6aC_aux_row_facts n hn).1, fun n hn ↦ ?_, hlow, ?_, htend, ?_, ?_, ?_⟩
  · rw [chR6aC_aux_integral_eq n hn, (chR6aC_aux_row_facts n hn).2.1]
  · symm
    refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun n ↦ hlow n n.2) fun w hw ↦ ?_
    obtain ⟨n, hn1, hn⟩ := (((tendsto_order.1 htend).2 w hw).and (eventually_ge_atTop 1)).exists
    exact ⟨⟨n, hn⟩, hn1⟩
  · exact ⟨4 * critCoupling, by rintro _ ⟨n, rfl⟩; exact hlogle n n.2⟩
  · symm
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt
      (fun n ↦ by linarith [hlogle n n.2]) fun w hw ↦ ?_
    have h4 := hlog.div_const 4
    rw [show 4 * critCoupling / 4 = critCoupling by ring] at h4
    obtain ⟨n, hn1, hn⟩ := (((tendsto_order.1 h4).1 w hw).and (eventually_ge_atTop 1)).exists
    exact ⟨⟨n, hn⟩, hn1⟩
  · rw [hsup]
    field_simp

/-- **C102 (eq:critical-moment-edge, boxed; 08:109-123, and 09:51-54).** For `0 < y ≤ 1` the
values `B_n(y)` are nonnegative; for `0 < y < 1` the limit `lim_n B_n(y)^{1/n}` exists, and
`((1 - y)/4) lim_n B_n(y)^{1/n} = 1` exactly when `y ≤ y_c`; hence
`y_c = sup{y ∈ (0, 1) : ((1 - y)/4) lim_n B_n(y)^{1/n} = 1}`. Equivalently (09:52-54), the
limiting distribution of the folded Lee–Yang zeros (the probability measure on `[0, 1]` with the
moments `m_n(y)`, C11) charges every neighbourhood of `λ = 1` (`t = 1`) exactly when `T ≤ T_c`. -/
theorem critical_moment_edge :
    (∀ y : ℝ, 0 < y → y ≤ 1 → ∀ n : ℕ, 0 ≤ Bval n y) ∧
    (∀ y : ℝ, 0 < y → y < 1 →
      ∃ ℓ : ℝ, Tendsto (fun n : ℕ ↦ Bval n y ^ (1 / (n : ℝ))) atTop (𝓝 ℓ)) ∧
    (∀ y : ℝ, 0 < y → y < 1 →
      (Tendsto (fun n : ℕ ↦ (1 - y) / 4 * Bval n y ^ (1 / (n : ℝ))) atTop (𝓝 1) ↔
        y ≤ Real.exp (-4 * critCoupling))) ∧
    Real.exp (-4 * critCoupling) = sSup {y : ℝ | y ∈ Set.Ioo 0 1 ∧
      Tendsto (fun n : ℕ ↦ (1 - y) / 4 * Bval n y ^ (1 / (n : ℝ))) atTop (𝓝 1)} ∧
    ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      ν (Set.Icc 0 1)ᶜ = 0 → (∀ n : ℕ, 1 ≤ n → ∫ x, x ^ n ∂ν = moment n y) →
      ((1 : ℝ) ∈ ν.support ↔ y ≤ Real.exp (-4 * critCoupling)) := by
  set yc := Real.exp (-4 * critCoupling) with hyc
  have hc := chR84B_aux_critCoupling_pos
  have hyc0 : 0 < yc := Real.exp_pos _
  have hyc1 : yc < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hB : ∀ y : ℝ, 0 < y → y < 1 → ∀ n : ℕ, 0 ≤ Bval n y := by
    intro y hy0 hy1 n
    have hm := (chR6aC_aux_moment_mem y hy0 hy1.le n).1
    rw [moment] at hm
    have hξ : 0 < 2 * ((1 - y) / 4) ^ n := by
      have : 0 < 1 - y := by linarith
      positivity
    exact nonneg_of_mul_nonneg_right hm hξ
  have hB1 : ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ n : ℕ, 0 ≤ Bval n y := by
    intro y hy0 hy1 n
    rcases hy1.lt_or_eq with hlt | heq
    · exact hB y hy0 hlt n
    · subst heq
      have hcont : Tendsto (Bval n) (𝓝[<] 1) (𝓝 (Bval n 1)) :=
        ((Polynomial.continuous_aeval (Bpoly n)).tendsto 1).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hcont ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
      exact hB x hx.1 hx.2 n
  have hkey : ∀ y : ℝ, 0 < y → y < 1 → ∀ n : ℕ, 1 ≤ n →
      (1 - y) / 4 * Bval n y ^ (1 / (n : ℝ)) =
        moment n y ^ (1 / (n : ℝ)) / 2 ^ (1 / (n : ℝ)) := by
    intro y hy0 hy1 n hn
    have hξ : 0 ≤ (1 - y) / 4 := by linarith
    have h2 : (0 : ℝ) < 2 ^ (1 / (n : ℝ)) := by positivity
    rw [moment, mul_assoc,
      Real.mul_rpow (by norm_num) (mul_nonneg (pow_nonneg hξ n) (hB y hy0 hy1 n)),
      Real.mul_rpow (pow_nonneg hξ n) (hB y hy0 hy1 n), one_div (n : ℝ),
      Real.pow_rpow_inv_natCast hξ (by omega), mul_div_cancel_left₀ _ (by positivity)]
  have hlimL : ∀ y : ℝ, 0 < y → y < 1 →
      Tendsto (fun n : ℕ ↦ (1 - y) / 4 * Bval n y ^ (1 / (n : ℝ))) atTop
        (𝓝 (chR6aC_aux_edge (Ising3D.exAG_nu (Ising3D.p2F_K y)))) := by
    intro y hy0 hy1
    have h := (chR6aC_aux_moment_root y hy0 hy1.le).div
      (chR6aC_aux_const_rpow_tendsto 2 two_pos) one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hkey y hy0 hy1 n hn).symm
  have h3 : ∀ y : ℝ, 0 < y → y < 1 →
      (Tendsto (fun n : ℕ ↦ (1 - y) / 4 * Bval n y ^ (1 / (n : ℝ))) atTop (𝓝 1) ↔ y ≤ yc) := by
    intro y hy0 hy1
    have hl := hlimL y hy0 hy1
    have he := chR6aC_aux_edge_eq_one_iff y hy0 hy1.le
    constructor
    · intro h
      exact he.1 (tendsto_nhds_unique hl h)
    · intro h
      rw [he.2 h] at hl
      exact hl
  refine ⟨hB1, fun y hy0 hy1 ↦ ?_, h3, ?_, ?_⟩
  · refine ⟨((1 - y) / 4)⁻¹ * chR6aC_aux_edge (Ising3D.exAG_nu (Ising3D.p2F_K y)), ?_⟩
    refine ((hlimL y hy0 hy1).const_mul ((1 - y) / 4)⁻¹).congr fun n ↦ ?_
    exact inv_mul_cancel_left₀ (by linarith) _
  · have hset : {y : ℝ | y ∈ Set.Ioo 0 1 ∧
        Tendsto (fun n : ℕ ↦ (1 - y) / 4 * Bval n y ^ (1 / (n : ℝ))) atTop (𝓝 1)} =
        Set.Ioc 0 yc := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨h0, h1⟩, ht⟩
        exact ⟨h0, (h3 y h0 h1).1 ht⟩
      · rintro ⟨h0, h1⟩
        exact ⟨⟨h0, h1.trans_lt hyc1⟩, (h3 y h0 (h1.trans_lt hyc1)).2 h1⟩
    rw [hset, csSup_Ioc hyc0]
  · intro y hy0 hy1 ν hP hν hmom
    rw [chR6aC_aux_one_mem_support_iff ν hν, ← chR6aC_aux_edge_eq_one_iff y hy0 hy1]
    have heq : chR6aC_aux_edge ν = chR6aC_aux_edge (Ising3D.exAG_nu (Ising3D.p2F_K y)) := by
      refine tendsto_nhds_unique ((chR6aC_aux_tendsto_root ν hν).congr' ?_)
        (chR6aC_aux_moment_root y hy0 hy1)
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hmom n hn]
    rw [heq]

/-- **C105 (08:204-208: the temperature scale from the row `N²`).** `-¼ log ŷ_N → K_c`; for all
large `N`, `0 < ŷ_N < 1` and, with `p̂_N(τ) = ψ^{[N]}(ŷ_N^{1 - τ}, 0)` and `Ĥ_N` its second
difference, `|d² Ĥ_N(d) - D(d)| ≤ 2/√N + 12 |-¼ log ŷ_N - K_c|` for `0 < d < 1/3` (the bound of C67
with `ŷ_N`, `-¼ log ŷ_N` in place of `y_N`, `K_N`). -/
theorem heat_difference_error_row :
    Tendsto (fun N : ℕ ↦ couplingOf (critRowY N)) atTop (𝓝 critCoupling) ∧
    ∀ᶠ N : ℕ in atTop, 0 < critRowY N ∧ critRowY N < 1 ∧
      ∀ d : ℝ, 0 < d → d < 1 / 3 →
        |d ^ 2 * secondDiff (heatPNrow N) d - heatD d| ≤
          2 / Real.sqrt N + 12 * |couplingOf (critRowY N) - critCoupling| := by
  set yc := Real.exp (-4 * critCoupling) with hyc
  have hc := chR84B_aux_critCoupling_pos
  have hyc0 : 0 < yc := Real.exp_pos _
  have hyc1 : yc < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have htend := chR6aC_aux_tendsto
  have hK : Tendsto (fun N : ℕ ↦ couplingOf (critRowY N)) atTop (𝓝 critCoupling) := by
    have h := ((Real.continuousAt_log hyc0.ne').tendsto.comp htend).const_mul (-(1 / 4))
    rw [hyc, Real.log_exp, show -(1 / 4) * (-4 * critCoupling) = critCoupling by ring] at h
    exact h
  refine ⟨hK, ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.1 htend).2 1 hyc1] with N hN hN1
  have hpos : 0 < critRowY N := hyc0.trans_le (chR6aC_aux_row_facts N hN).2.2
  refine ⟨hpos, hN1, fun d hd0 hd ↦ ?_⟩
  have hsplit : ∀ τ : ℝ, 0 < τ → τ < 1 →
      0 ≤ heatPNrow N τ - pressure3D (critRowY N ^ (1 - τ)) 0 ∧
      heatPNrow N τ - pressure3D (critRowY N ^ (1 - τ)) 0 ≤ 1 / Real.sqrt N ∧
      |pressure3D (critRowY N ^ (1 - τ)) 0 - heatP τ| ≤
        3 * |couplingOf (critRowY N) - critCoupling| := by
    intro τ hτ0 hτ1
    have hy'0 : 0 < critRowY N ^ (1 - τ) := Real.rpow_pos_of_pos hpos _
    have hy'1 : critRowY N ^ (1 - τ) ≤ 1 := Real.rpow_le_one hpos.le hN1.le (by linarith)
    obtain ⟨e1, e2⟩ := zero_field_pressure.2.2.2.2 N hN _ ⟨hy'0, hy'1⟩
    refine ⟨e1, e2, ?_⟩
    have hy''1 : Real.exp (-4 * critCoupling * (1 - τ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    have h := chCr_aux_pressure3D_abs _ _ ⟨hy'0, hy'1⟩ ⟨Real.exp_pos _, hy''1⟩
    have hc1 : couplingOf (critRowY N ^ (1 - τ)) = (1 - τ) * couplingOf (critRowY N) := by
      rw [couplingOf, Real.log_rpow hpos, couplingOf]
      ring
    have hc2 : couplingOf (Real.exp (-4 * critCoupling * (1 - τ))) = critCoupling * (1 - τ) := by
      rw [couplingOf, Real.log_exp]
      ring
    rw [hc1, hc2, show (1 - τ) * couplingOf (critRowY N) - critCoupling * (1 - τ) =
      (1 - τ) * (couplingOf (critRowY N) - critCoupling) by ring, abs_mul,
      abs_of_pos (show (0 : ℝ) < 1 - τ by linarith)] at h
    rw [heatP]
    refine h.trans ?_
    have := abs_nonneg (couplingOf (critRowY N) - critCoupling)
    nlinarith
  obtain ⟨a1, b1, c1⟩ := hsplit d hd0 (by linarith)
  obtain ⟨a2, b2, c2⟩ := hsplit (2 * d) (by linarith) (by linarith)
  obtain ⟨a3, b3, c3⟩ := hsplit (3 * d) (by linarith) (by linarith)
  rw [abs_le] at c1 c2 c3
  have hsd : d ^ 2 * secondDiff (heatPNrow N) d =
      heatPNrow N d - 2 * heatPNrow N (2 * d) + heatPNrow N (3 * d) := by
    rw [secondDiff]
    field_simp
  rw [hsd, heatD, abs_le, show 2 / Real.sqrt N = 2 * (1 / Real.sqrt N) by ring]
  constructor <;> linarith

end IsingGalois
