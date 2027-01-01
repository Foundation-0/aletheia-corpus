import Ising.Shared.Pressure.Selection.Envelope
import Ising.Shared.Pressure.Selection.Witness

/-!
# The finite structural selector, stage F7: width and uniform convergence

* `fss_width_pointwise`: for `0 < δ ≤ K`,
  `U_R(K) - L_R(K) ≤ U(K + δ) - U(K - δ) + 36K/(ℓδ)`, `ℓ = 2R - 1`, from the per-witness
  comparison `fss_witness_bound` applied to the two optimisers (`fss_attained`) and the library's
  `(b - a) U(a) ≤ ψ(b) - ψ(a) ≤ (b - a) U(b)`.
* `fss_width_tail`, `fss_width_head`, `fss_width_delta`: integrating,
  `∫_δ^T (U_R - L_R) ≤ 6δ + 18T²/(ℓδ)` (the shifted integrals of `U` are increments of `ψ`, which
  is nondecreasing and `3`-Lipschitz), `∫_0^δ (U_R - L_R) ≤ 6δ`, hence
  `B_R(T) - A_R(T) ≤ 12δ + 18T²/(ℓδ)` for `0 < δ ≤ T`.
* `fss_width` (claim (C)): `0 ≤ B_R(T) - A_R(T) ≤ 30T/√(2R - 1)` (take `δ = T/√ℓ`).
* `fss_uniform` (claim (C)): both envelopes converge to `ψ` uniformly on `[0, T]`.
-/

open Filter Topology MeasureTheory

namespace Ising3D

/-- Pointwise width bound: for `0 < δ ≤ K`,
`U_R(K) - L_R(K) ≤ U(K + δ) - U(K - δ) + 36K/((2R - 1)δ)`. -/
theorem fss_width_pointwise {R : ℕ} (hR : 1 ≤ R) {K δ : ℝ} (hδ : 0 < δ) (hδK : δ ≤ K) :
    fss_U R K - fss_L R K ≤
      zeroField_U (K + δ) - zeroField_U (K - δ) + 36 * K / ((2 * R - 1) * δ) := by
  have hK : 0 ≤ K := hδ.le.trans hδK
  obtain ⟨⟨Pm, hPm, hm⟩, ⟨PM, hPM, hM⟩⟩ := fss_attained hR hK
  have hℓ0 : (0 : ℝ) < 2 * R - 1 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have h1 := (fss_witness_bound hR hδ hδK hPM).1
  have h2 := (fss_witness_bound hR hδ hδK hPm).2
  rw [hM] at h1
  rw [hm] at h2
  have h3 := (zeroField_isoPressure_sub_bounds hK (by linarith : K ≤ K + δ)).2
  have h4 := (zeroField_isoPressure_sub_bounds (by linarith : 0 ≤ K - δ)
    (by linarith : K - δ ≤ K)).1
  have h3' : (isoPressure (K + δ) - isoPressure K) / δ ≤ zeroField_U (K + δ) := by
    rw [div_le_iff₀ hδ]
    linarith
  have h4' : zeroField_U (K - δ) ≤ (isoPressure K - isoPressure (K - δ)) / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hc : fss_U R K - fss_L R K ≤
      (1 + 1 / (2 * R - 1 : ℝ)) * fss_U R K - (1 + 1 / (2 * R - 1 : ℝ)) * fss_L R K := by
    have hw := sub_nonneg.2 (fss_env_L_le_U hR hK)
    have hinv : 0 ≤ 1 / (2 * R - 1 : ℝ) := one_div_nonneg.2 hℓ0.le
    nlinarith [mul_nonneg hinv hw]
  have e : 9 * (2 * K + δ) / ((2 * R - 1) * δ) + 9 * (2 * K - δ) / ((2 * R - 1) * δ) =
      36 * K / ((2 * R - 1) * δ) := by
    ring
  linarith

/-- The tail of the width integral: `∫_δ^T (U_R - L_R) ≤ 6δ + 18T²/((2R - 1)δ)` for
`0 < δ ≤ T`. -/
theorem fss_width_tail {R : ℕ} (hR : 1 ≤ R) {T δ : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T) :
    ∫ K in δ..T, (fss_U R K - fss_L R K) ≤ 6 * δ + 18 * T ^ 2 / ((2 * R - 1) * δ) := by
  have hT : 0 ≤ T := hδ.le.trans hδT
  have hℓ0 : (0 : ℝ) < 2 * R - 1 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hUmono := zeroField_U_bounds_mono.2
  have huIcc : Set.uIcc δ T = Set.Icc δ T := Set.uIcc_of_le hδT
  have iW : IntervalIntegrable (fun K ↦ fss_U R K - fss_L R K) volume δ T :=
    (fss_env_intervalIntegrable_U hR hδ.le hT).sub (fss_env_intervalIntegrable_L hR hδ.le hT)
  have iUp : IntervalIntegrable (fun K ↦ zeroField_U (K + δ)) volume δ T := by
    refine MonotoneOn.intervalIntegrable fun x hx y hy hxy ↦ ?_
    rw [huIcc] at hx hy
    exact hUmono (Set.mem_Ici.2 (by linarith [hx.1])) (Set.mem_Ici.2 (by linarith [hy.1]))
      (by linarith)
  have iUm : IntervalIntegrable (fun K ↦ zeroField_U (K - δ)) volume δ T := by
    refine MonotoneOn.intervalIntegrable fun x hx y hy hxy ↦ ?_
    rw [huIcc] at hx hy
    exact hUmono (Set.mem_Ici.2 (by linarith [hx.1])) (Set.mem_Ici.2 (by linarith [hy.1]))
      (by linarith)
  have iId : IntervalIntegrable (fun K : ℝ ↦ 36 / ((2 * R - 1) * δ) * K) volume δ T :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hδT iW ((iUp.sub iUm).add iId)
    (fun K hK ↦ by
      have h := fss_width_pointwise hR hδ hK.1
      have e : 36 * K / ((2 * R - 1) * δ) = 36 / ((2 * R - 1) * δ) * K := by ring
      linarith)
  have e1 : ∫ K in δ..T, zeroField_U (K + δ) = isoPressure (T + δ) - isoPressure (δ + δ) := by
    rw [intervalIntegral.integral_comp_add_right,
      zeroField_isoPressure_sub (by linarith) (by linarith)]
  have e2 : ∫ K in δ..T, zeroField_U (K - δ) = isoPressure (T - δ) - isoPressure 0 := by
    rw [intervalIntegral.integral_comp_sub_right, sub_self,
      zeroField_isoPressure_sub le_rfl (by linarith)]
  have e3 : ∫ K in δ..T, 36 / ((2 * R - 1) * δ) * K =
      36 / ((2 * R - 1) * δ) * ((T ^ 2 - δ ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
  have hsplit : ∫ K in δ..T, (zeroField_U (K + δ) - zeroField_U (K - δ) +
      36 / ((2 * R - 1) * δ) * K) =
      (isoPressure (T + δ) - isoPressure (δ + δ)) - (isoPressure (T - δ) - isoPressure 0) +
        36 / ((2 * R - 1) * δ) * ((T ^ 2 - δ ^ 2) / 2) := by
    rw [intervalIntegral.integral_add (iUp.sub iUm) iId, intervalIntegral.integral_sub iUp iUm,
      e1, e2, e3]
  have b1 : isoPressure (T + δ) - isoPressure (T - δ) ≤ 3 * ((T + δ) - (T - δ)) :=
    fss_thermo_sub_le (by linarith) (by linarith)
  have b2 : 0 ≤ isoPressure (δ + δ) - isoPressure 0 :=
    fss_thermo_sub_nonneg le_rfl (by linarith)
  have b3 : 36 / ((2 * R - 1) * δ) * ((T ^ 2 - δ ^ 2) / 2) ≤
      18 * T ^ 2 / ((2 * R - 1) * δ) := by
    have hpos : (0 : ℝ) < (2 * R - 1) * δ := mul_pos hℓ0 hδ
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
    nlinarith [sq_nonneg δ]
  rw [hsplit] at hmono
  linarith

/-- The head of the width integral: `∫_0^δ (U_R - L_R) ≤ 6δ`. -/
theorem fss_width_head {R : ℕ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ K in (0 : ℝ)..δ, (fss_U R K - fss_L R K) ≤ 6 * δ := by
  have iW : IntervalIntegrable (fun K ↦ fss_U R K - fss_L R K) volume 0 δ :=
    (fss_env_intervalIntegrable_U hR le_rfl hδ).sub (fss_env_intervalIntegrable_L hR le_rfl hδ)
  have h := intervalIntegral.integral_mono_on hδ iW (intervalIntegrable_const (c := (6 : ℝ)))
    (fun K hK ↦ by
      linarith [(fss_env_U_bounds hR hK.1).2, (fss_env_L_bounds hR hK.1).1])
  simpa [mul_comm] using h

/-- The width as an integral: `B_R(T) - A_R(T) = ∫_0^T (U_R - L_R)` for `T ≥ 0`. -/
theorem fss_width_eq_integral {R : ℕ} (hR : 1 ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    fss_B R T - fss_A R T = ∫ K in (0 : ℝ)..T, (fss_U R K - fss_L R K) := by
  unfold fss_A fss_B
  rw [intervalIntegral.integral_sub (fss_env_intervalIntegrable_U hR le_rfl hT)
    (fss_env_intervalIntegrable_L hR le_rfl hT)]
  ring

/-- The width with a free parameter: `B_R(T) - A_R(T) ≤ 12δ + 18T²/((2R - 1)δ)` for
`0 < δ ≤ T`. -/
theorem fss_width_delta {R : ℕ} (hR : 1 ≤ R) {T δ : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T) :
    fss_B R T - fss_A R T ≤ 12 * δ + 18 * T ^ 2 / ((2 * R - 1) * δ) := by
  have hT : 0 ≤ T := hδ.le.trans hδT
  have i1 : IntervalIntegrable (fun K ↦ fss_U R K - fss_L R K) volume 0 δ :=
    (fss_env_intervalIntegrable_U hR le_rfl hδ.le).sub
      (fss_env_intervalIntegrable_L hR le_rfl hδ.le)
  have i2 : IntervalIntegrable (fun K ↦ fss_U R K - fss_L R K) volume δ T :=
    (fss_env_intervalIntegrable_U hR hδ.le hT).sub (fss_env_intervalIntegrable_L hR hδ.le hT)
  rw [fss_width_eq_integral hR hT, ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  linarith [fss_width_head hR hδ.le, fss_width_tail hR hδ hδT]

/-- **(C) The width bound.** `0 ≤ B_R(T) - A_R(T) ≤ 30T/√(2R-1)` for `R ≥ 1`, `T ≥ 0`. -/
theorem fss_width {R : ℕ} (hR : 1 ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ fss_B R T - fss_A R T ∧
      fss_B R T - fss_A R T ≤ 30 * T / Real.sqrt (2 * R - 1) := by
  have hℓ1 : (1 : ℝ) ≤ 2 * R - 1 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hs1 : 1 ≤ Real.sqrt (2 * R - 1) := by
    rw [Real.one_le_sqrt]
    exact hℓ1
  have hs0 : 0 < Real.sqrt (2 * R - 1) := lt_of_lt_of_le one_pos hs1
  constructor
  · rw [fss_width_eq_integral hR hT]
    exact intervalIntegral.integral_nonneg hT fun K hK ↦ sub_nonneg.2 (fss_env_L_le_U hR hK.1)
  · rcases hT.eq_or_lt with rfl | hT'
    · rw [fss_width_eq_integral hR le_rfl]
      simp
    · have hδ : 0 < T / Real.sqrt (2 * R - 1) := div_pos hT' hs0
      have hδT : T / Real.sqrt (2 * R - 1) ≤ T := div_le_self hT hs1
      have h := fss_width_delta hR hδ hδT
      have hsq : (2 * R - 1 : ℝ) = Real.sqrt (2 * R - 1) ^ 2 :=
        (Real.sq_sqrt (by linarith)).symm
      have e : 12 * (T / Real.sqrt (2 * R - 1)) +
          18 * T ^ 2 / ((2 * R - 1) * (T / Real.sqrt (2 * R - 1))) =
          30 * T / Real.sqrt (2 * R - 1) := by
        generalize Real.sqrt (2 * R - 1) = s at hs0 hsq
        rw [hsq]
        field_simp
        ring
      rw [e] at h
      exact h

/-- The width bounds `30T/√(2(n+1) - 1)` tend to `0`. -/
theorem fss_width_tendsto (T : ℝ) :
    Tendsto (fun n : ℕ ↦ 30 * T / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) - 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (2 * ((n + 1 : ℕ) : ℝ) - 1)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h1)

/-- The pressure lies between the envelopes of every level `R ≥ 1`. -/
theorem fss_width_mem {R : ℕ} (hR : 1 ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    fss_A R T ≤ isoPressure T ∧ isoPressure T ≤ fss_B R T := by
  obtain ⟨h1, h2, h3, h4⟩ := fss_envelope hR hT
  exact ⟨h1.trans h2, h3.trans h4⟩

/-- **(C) Uniform convergence.** Both envelopes converge to `ψ` uniformly on `[0, T]`. -/
theorem fss_uniform (T : ℝ) :
    TendstoUniformlyOn (fun R : ℕ ↦ fss_A (R + 1)) isoPressure atTop (Set.Icc 0 T) ∧
      TendstoUniformlyOn (fun R : ℕ ↦ fss_B (R + 1)) isoPressure atTop (Set.Icc 0 T) := by
  have key : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
      fss_B (n + 1) t - fss_A (n + 1) t < ε := by
    intro ε hε
    filter_upwards [(tendsto_order.1 (fss_width_tendsto T)).2 ε hε] with n hn t ht
    have hw := (fss_width (R := n + 1) (by omega) ht.1).2
    have hs0 : 0 ≤ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) - 1) := Real.sqrt_nonneg _
    have hle : 30 * t / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) - 1) ≤
        30 * T / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith [ht.2]) hs0
    linarith
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [key ε hε] with n hn t ht
    obtain ⟨h1, h2⟩ := fss_width_mem (R := n + 1) (by omega) ht.1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hn t ht]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [key ε hε] with n hn t ht
    obtain ⟨h1, h2⟩ := fss_width_mem (R := n + 1) (by omega) ht.1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hn t ht]

end Ising3D
