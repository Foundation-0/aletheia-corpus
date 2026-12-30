import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

namespace PCurvatureTheory.Diag.Rational
open PowerSeries Filter Topology IsUltrametricDist
variable {K : Type*} [NormedField K] {f g : K⟦X⟧} {z a c : K} {R b : ℝ}

def Bound (R b : ℝ) (f : K⟦X⟧) : Prop := ∀ m, ‖coeff m f‖ ≤ b / R ^ m

def Entire (f : K⟦X⟧) : Prop := ∀ᶠ R in atTop, ∃ b, Bound R b f

theorem Bound.nonneg (h : Bound R b f) : 0 ≤ b := by simpa using (norm_nonneg _).trans (h 0)

theorem Entire.summable (h : Entire f) {r : ℝ} (hr : 0 ≤ r) : Summable fun m => ‖coeff m f‖ * r ^ m := by
  obtain ⟨R, ⟨b, hb⟩, hR⟩ := (h.and (eventually_gt_atTop r)).exists
  have h0 := hr.trans_lt hR
  refine .of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one h0).2 hR)).mul_left b)
  grw [hb m]
  apply le_of_eq; ring

theorem Entire.eventually (h : Entire f) {r : ℝ} (hr : 0 < r) : ∀ᶠ m in atTop, ‖coeff m f‖ ≤ r ^ m := by
  filter_upwards [(h.summable (inv_pos.2 hr).le).tendsto_atTop_zero.eventually_le_const one_pos] with m hm
  rwa [inv_pow, mul_inv_le_iff₀ (by positivity), one_mul] at hm

structure Value (z a : K) (f : K⟦X⟧) : Prop where
  entire : Entire f
  sum : HasSum (fun m => coeff m f * z ^ m) a

theorem Value.add (hf : Value z a f) (hg : Value z c g) : Value z (a + c) (f + g) := by
  refine ⟨?_, by simpa [add_mul] using hf.sum.add hg.sum⟩
  filter_upwards [hf.entire, hg.entire] with R ⟨b, hb⟩ ⟨d, hd⟩
  exact ⟨b + d, fun m => by rw [map_add, add_div]; exact norm_add_le_of_le (hb m) (hd m)⟩

theorem value_coe (z : K) (P : Polynomial K) : Value z (P.eval z) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial n a =>
    constructor
    · filter_upwards [eventually_gt_atTop 0] with R hR
      refine ⟨‖a‖ * R ^ n, fun m => ?_⟩
      rw [Polynomial.coe_monomial, coeff_monomial]
      split_ifs with h
      · simp [h, hR.ne']
      · rw [norm_zero]; positivity
    · simpa using hasSum_single (f := fun m => coeff m (monomial n a) * z ^ m) n fun m h => by simp [coeff_monomial, h]

theorem value_C (z a : K) : Value z a (C a) := by simpa using value_coe z (.C a)

theorem value_X (z : K) : Value z z X := by simpa using value_coe z .X

theorem Entire.rescale (h : Entire f) (hc : c ≠ 0) : Entire (rescale c f) := by
  filter_upwards [(tendsto_id.atTop_mul_const (norm_pos_iff.2 hc)).eventually h] with R ⟨b, hb⟩
  refine ⟨b, fun m => ?_⟩
  rw [coeff_rescale, norm_mul, norm_pow, ← le_div_iff₀' (by positivity), div_div, ← mul_pow]
  exact hb m

def Reg (z : K) (f : K⟦X⟧) : Prop := ∃ g a, a ≠ 0 ∧ Value z a g ∧ Entire (g * f)

theorem Reg.rescale (h : Reg (c * z) f) (hc : c ≠ 0) : Reg z (rescale c f) := by
  obtain ⟨g, a, ha, hg, h⟩ := h
  refine ⟨_, a, ha, ⟨hg.entire.rescale hc, hg.sum.congr_fun fun m => ?_⟩, by simpa using h.rescale hc⟩
  rw [coeff_rescale]; ring

variable [IsUltrametricDist K]

theorem Entire.mul (hf : Entire f) (hg : Entire g) : Entire (f * g) := by
  filter_upwards [hf, hg, eventually_gt_atTop 0] with R ⟨b, hb⟩ ⟨d, hd⟩ hR
  have := hb.nonneg; have := hd.nonneg
  refine ⟨b * d, fun m => ?_⟩
  rw [coeff_mul]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  grw [norm_mul, hb i.1, hd i.2, div_mul_div_comm, ← pow_add, Finset.mem_antidiagonal.1 hi]

theorem Entire.derivative (h : Entire f) : Entire (derivative f) := by
  filter_upwards [h] with R ⟨b, hb⟩
  refine ⟨b / R, fun m => ?_⟩
  grw [coeff_derivative, norm_mul, ← Nat.cast_succ, norm_natCast_le_one, mul_one, hb (m + 1), div_div, pow_succ']

variable [CompleteSpace K]

theorem Entire.value (h : Entire f) (z : K) : ∃ a, Value z a f :=
  ⟨_, h, (Summable.of_norm (by simpa using h.summable (norm_nonneg z))).hasSum⟩

theorem Value.mul (hf : Value z a f) (hg : Value z c g) : Value z (a * c) (f * g) := by
  obtain ⟨d, h⟩ := (hf.entire.mul hg.entire).value z
  convert h
  rw [← hf.sum.tsum_eq, ← hg.sum.tsum_eq, ← h.sum.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (by simpa using hf.entire.summable (norm_nonneg z)) (by simpa using hg.entire.summable (norm_nonneg z))]
  simp only [coeff_mul, Finset.sum_mul]
  refine tsum_congr fun m => Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mem_antidiagonal.1 hi]; ring

theorem Entire.sub (hf : Entire f) (hg : Entire g) : Entire (f - g) := by
  simpa [sub_eq_add_neg] using ((hf.value 0).choose_spec.add ((value_C 0 (-1)).mul (hg.value 0).choose_spec)).entire

theorem Reg.sub (hf : Reg z f) (hg : Reg z g) : Reg z (f - g) := by
  obtain ⟨u, a, ha, hu, hf⟩ := hf
  obtain ⟨v, c, hc, hv, hg⟩ := hg
  refine ⟨_, _, mul_ne_zero ha hc, hu.mul hv, ?_⟩
  convert (hv.entire.mul hf).sub (hu.entire.mul hg) using 1
  ring

theorem Reg.eventually (h : Reg 0 f) : ∀ᶠ z in 𝓝 0, Reg z f := by
  obtain ⟨g, a, ha, hg, h⟩ := h
  have : Tendsto (fun z => ∑' m, coeff m g * z ^ m) (𝓝 0) (𝓝 a) := by
    rw [← hg.sum.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence (hg.entire.summable zero_le_one) (fun m => (tendsto_id.pow m).const_mul _) ?_
    filter_upwards [tendsto_norm_zero.eventually_le_const one_pos] with z hz m
    grw [norm_mul, norm_pow, hz]
  filter_upwards [this.eventually_ne ha] with z hz
  obtain ⟨c, hc⟩ := hg.entire.value z
  exact ⟨g, c, hc.sum.tsum_eq ▸ hz, hc, h⟩

theorem Value.constantCoeff (h : Value 0 a f) : constantCoeff f = a := by
  simpa using (hasSum_single 0 fun m h => by simp [h]).unique h.sum

theorem Value.divide (h : Value z 0 f) : ∃ g, f = (X - C z) * g ∧ ∀ R > ‖z‖, ∀ b, Bound R b f → Bound R (b / R) g := by
  set t := fun m => ∑' i, coeff (i + m) f * z ^ i
  have shift (m) : Entire (.mk fun i => coeff (i + m) f) :=
    h.entire.mono fun R ⟨b, hb⟩ => ⟨b / R ^ m, fun i => by grw [coeff_mk, hb (i + m), div_div, ← pow_add, add_comm]⟩
  have step (m) : t m = coeff m f + z * t (m + 1) := by
    have := ((shift m).value z).choose_spec.sum.summable.tsum_eq_zero_add
    simp only [coeff_mk] at this
    simp only [t, this, ← tsum_mul_left, zero_add, pow_zero, mul_one]
    congr 2 with i; ring_nf
  refine ⟨.mk fun m => t (m + 1), ?_, fun R hR b hb m => ?_⟩
  · ext (_ | m)
    · have h0 : t 0 = 0 := h.sum.tsum_eq
      simp only [sub_mul, map_sub, coeff_zero_X_mul, coeff_C_mul, coeff_mk]
      linear_combination h0 - step 0
    · simp only [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_mk]
      linear_combination -step (m + 1)
  · have := hb.nonneg; have := (norm_nonneg z).trans_lt hR
    rw [coeff_mk]
    refine norm_tsum_le_of_forall_le fun i => ?_
    grw [norm_mul, norm_pow, hb (i + (m + 1)), hR.le]
    apply le_of_eq; field_simp; ring

theorem Entire.order (h : Entire f) (h0 : constantCoeff f = 1) (z : K) : ∃ (e : ℕ) (g a : _), Value z a g ∧ f = (X - C z) ^ e * g ∧ a ≠ 0 := by
  by_contra! H
  obtain ⟨R, ⟨b, hb⟩, hR⟩ := (h.and (eventually_gt_atTop ‖z‖)).exists
  have pos := (norm_nonneg z).trans_lt hR
  have (e : ℕ) : ∃ g, Entire g ∧ f = (X - C z) ^ e * g ∧ Bound R (b / R ^ e) g := by
    induction e with
    | zero => exact ⟨f, h, by simpa⟩
    | succ e ih =>
      obtain ⟨g, hg, eq, hb⟩ := ih
      obtain ⟨a, ha⟩ := hg.value z
      obtain ⟨u, rfl, hu⟩ := (H e g a ha eq ▸ ha).divide
      refine ⟨u, ?_, by rw [eq]; ring, by simpa only [div_div, pow_succ] using hu R hR _ hb⟩
      filter_upwards [hg, eventually_gt_atTop ‖z‖] with R ⟨b, hb⟩ hR using ⟨_, hu R hR b hb⟩
  obtain ⟨e, he⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one pos).2 hR)).const_mul b).eventually_lt_const
    (u := 1) (by simp)).exists
  obtain ⟨g, -, rfl, hg⟩ := this e
  refine he.not_ge ?_
  calc 1 = ‖z‖ ^ e * ‖coeff 0 g‖ := by simpa using congr(‖$h0‖).symm
    _ ≤ _ := by grw [hg 0]; apply le_of_eq; ring

theorem Value.not_reg [CharZero K] {S : K⟦X⟧} (h : Value z 0 f) (h0 : PowerSeries.constantCoeff f = 1) (hS : f * S = -(X * derivative f)) :
    ¬Reg z S := by
  rintro ⟨G, c, hc, hG, hF⟩
  have hz : z ≠ 0 := by rintro rfl; simp [h.constantCoeff] at h0
  obtain ⟨_ | e, g, a, hg, rfl, ha⟩ := h.entire.order h0 z
  · exact ha (hg.sum.unique (by simpa using h.sum))
  have lin : Value z 0 (X - C z) := by simpa using value_coe z (.X - .C z)
  have eq : (X - C z) * (G * S * g + X * G * derivative g) + C (e + 1 : K) * X * G * g = 0 := by
    refine mul_left_cancel₀ (pow_ne_zero e fun h : X - C z = 0 => by simpa using congr(coeff 1 $h)) ?_
    simp only [Derivation.leibniz, derivative_pow, map_sub, derivative_X, derivative_C, smul_eq_mul, Nat.add_sub_cancel, Nat.cast_succ] at hS
    simp only [map_add, map_natCast, map_one]
    linear_combination G * hS
  have := (lin.mul (((hF.mul hg.entire).value z).choose_spec.add
    ((((value_X z).mul hG).entire.mul hg.entire.derivative).value z).choose_spec)).add ((((value_C z (e + 1)).mul (value_X z)).mul hG).mul hg)
  rw [eq] at this
  simpa [hz, hc, ha, Nat.cast_add_one_ne_zero] using this.sum.tsum_eq

end PCurvatureTheory.Diag.Rational
