import Ising.PaperII.Results.Definitions.ExactSolution
import Ising.PaperII.Results.Definitions.Anisotropy
import Ising.PaperII.Results.Pressure.FieldSeriesAndRemainder
import Ising.PaperII.Results.Pressure.AdditionalIdentities
import Ising.PaperII.Results.CriticalPhenomena.OneSidedDerivatives

/-!
# Paper II, revision 7431775a: new results, part A

Theorems: pressure_field_bounds, critical_susceptibility, partial_sums_from_below,
pressure_comparison.

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- `sech² h = 1/cosh² h ≤ 1`. -/
theorem chR74A_aux_sech_sq_le_one (h : ℝ) : 1 / Real.cosh h ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (Real.one_le_cosh h)

/-- The pressure is even in the field: `ψ_3D(y, |h|) = ψ_3D(y, h)` for `0 < y ≤ 1`. -/
theorem chR74A_aux_pressure3D_abs (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) (h : ℝ) :
    pressure3D y |h| = pressure3D y h := by
  have hf := pressure_in_magnetic_field.2.1 y hy
  rcases abs_choice h with e | e <;> rw [e]
  rw [hf, hf, xiOf, xiOf, Real.cosh_neg]

/-- The thermodynamic limit of the finite-volume strong-field bounds:
`0 ≤ ψ_3D(y, h) - 3K - h ≤ log(1 + e^{-2h})` for `0 < y ≤ 1` and every real `h`. -/
theorem chR74A_aux_field_bounds (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) (h : ℝ) :
    0 ≤ pressure3D y h - 3 * couplingOf y - h ∧
      pressure3D y h - 3 * couplingOf y - h ≤ Real.log (1 + Real.exp (-2 * h)) := by
  have hK := Ising3D.p2F_K_nonneg y hy
  have ht := Ising3D.p2F_pressureintro.1 y hy h
  rw [ch_pressure3D_eq y hy.1 hy.2 h, ch_couplingOf_eq]
  have hb := fun L : ℕ ↦ Ising3D.p2E_strong_field_bounds (L + 1) (Ising3D.p2F_K y) hK h
  constructor
  · have := ge_of_tendsto' ht fun L ↦
      (by linarith [(hb L).1] : 3 * Ising3D.p2F_K y + h ≤ Ising3D.p2E_psi (L + 1) _ h)
    linarith
  · have := le_of_tendsto' ht fun L ↦
      (by linarith [(hb L).2] : Ising3D.p2E_psi (L + 1) (Ising3D.p2F_K y) h ≤
        Real.log (1 + Real.exp (-2 * h)) + h + 3 * Ising3D.p2F_K y)
    linarith

/-- The bounds in the thermodynamic limit with `|h|`:
`0 ≤ ψ_3D(y, h) - 3K - |h| ≤ log(1 + e^{-2|h|}) ≤ log 2`. -/
theorem chR74A_aux_abs_bounds (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) (h : ℝ) :
    0 ≤ pressure3D y h - 3 * couplingOf y - |h| ∧
      pressure3D y h - 3 * couplingOf y - |h| ≤ Real.log (1 + Real.exp (-2 * |h|)) ∧
      Real.log (1 + Real.exp (-2 * |h|)) ≤ Real.log 2 := by
  have hb := chR74A_aux_field_bounds y hy |h|
  rw [chR74A_aux_pressure3D_abs y hy h] at hb
  refine ⟨hb.1, hb.2, Real.log_le_log (by positivity) ?_⟩
  have : Real.exp (-2 * |h|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg h])
  linarith

/-- At `y = e^{-4J/T}`, `h = H/T`, `T > 0`, `J > 0`: the remainder
`ψ_3D - (3J + |H|)/T` lies in `[0, log 2]`. -/
theorem chR74A_aux_remainder (J : ℝ) (hJ : 0 < J) (H T : ℝ) (hT : 0 < T) :
    0 ≤ pressure3D (Real.exp (-4 * J / T)) (H / T) - (3 * J + |H|) / T ∧
      pressure3D (Real.exp (-4 * J / T)) (H / T) - (3 * J + |H|) / T ≤ Real.log 2 := by
  have hy : Real.exp (-4 * J / T) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le)⟩
  obtain ⟨h1, h2, h3⟩ := chR74A_aux_abs_bounds _ hy (H / T)
  have hc : couplingOf (Real.exp (-4 * J / T)) = J / T := by
    rw [couplingOf, Real.log_exp]
    ring
  have he : (3 * J + |H|) / T = 3 * couplingOf (Real.exp (-4 * J / T)) + |H / T| := by
    rw [hc, abs_div, abs_of_pos hT]
    ring
  rw [he]
  constructor <;> linarith

/-- If `ENNReal.ofReal (f x) → ∞` along `l`, then `f x → ∞` along `l`. -/
theorem chR74A_aux_atTop_of_ofReal {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto (fun x ↦ ENNReal.ofReal (f x)) l (𝓝 ⊤)) : Tendsto f l atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [(ENNReal.tendsto_nhds_top_iff_nnreal.1 hf) b.toNNReal] with x hx
  have hx' : ENNReal.ofReal b < ENNReal.ofReal (f x) := hx
  exact ((ENNReal.ofReal_lt_ofReal_iff').1 hx').1.le

/-- For `0 < y ≤ 1` and `n ≥ 1` the terms `B_n(y) ξ^n/n` of the pressure series are
nonnegative. -/
theorem chR74A_aux_term_nonneg (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (h : ℝ) (n : ℕ)
    (hn : 1 ≤ n) : 0 ≤ Bval n y / n * xiOf y h ^ n := by
  have h1 := (uniform_moment_bound y hy0 hy1 n hn).2.1
  have e : Bval n y / n * xiOf y h ^ n =
      ((1 - y) / 4) ^ n * Bval n y * (1 / Real.cosh h ^ 2) ^ n / n := by
    rw [chP_aux_xiOf_eq, mul_pow]
    ring
  rw [e]
  exact div_nonneg (mul_nonneg h1 (by positivity)) (Nat.cast_nonneg n)

/-- **C94 (section 2: the pressure bounds and the ground state, 7431775a).** (02:118-127) "Reversing
all the spins changes `h` to `-h`. Thus in the thermodynamic limit `0 ≤ ψ_3D(y, h) - 3K - |h| ≤
log(1 + e^{-2|h|}) ≤ log 2`. The pressure is finite at every positive temperature and finite field,
including the critical point. As `T ↓ 0` at fixed `J` and `H`, it diverges as `(3J + |H|)/(k_B T)`,
while the free energy per spin tends to its ground-state value `-3J - |H|`." Units `k_B = 1`; `K =
J/T`, `h = H/T`, `y = e^{-4J/T}`. (Finiteness, i.e. existence of the limit, is the first conjunct of
C13.) -/
theorem pressure_field_bounds :
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      0 ≤ pressure3D y h - 3 * couplingOf y - |h| ∧
      pressure3D y h - 3 * couplingOf y - |h| ≤ Real.log (1 + Real.exp (-2 * |h|)) ∧
      Real.log (1 + Real.exp (-2 * |h|)) ≤ Real.log 2) ∧
    ∀ J : ℝ, 0 < J → ∀ H : ℝ,
      Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
        (fun T : ℝ ↦ pressure3D (Real.exp (-4 * J / T)) (H / T))
        (fun T : ℝ ↦ (3 * J + |H|) / T) ∧
      Tendsto (fun T : ℝ ↦ -T * pressure3D (Real.exp (-4 * J / T)) (H / T)) (𝓝[>] 0)
        (𝓝 (-3 * J - |H|)) := by
  refine ⟨chR74A_aux_abs_bounds, fun J hJ H ↦ ⟨?_, ?_⟩⟩
  · have hc : 0 < 3 * J + |H| := by positivity
    refine Asymptotics.IsLittleO.of_bound fun c hc0 ↦ ?_
    have hδ : 0 < c * (3 * J + |H|) / (Real.log 2 + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδ] with T hT
    obtain ⟨r0, r1⟩ := chR74A_aux_remainder J hJ H T hT.1
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg r0,
      abs_of_pos (div_pos hc hT.1)]
    have h2 := hT.2
    rw [lt_div_iff₀ (by positivity)] at h2
    rw [mul_div_assoc', le_div_iff₀ hT.1]
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have := mul_le_mul_of_nonneg_left r1 hT.1.le
    have e : (pressure3D (Real.exp (-4 * J / T)) (H / T) - (3 * J + |H|) / T) * T =
        T * (pressure3D (Real.exp (-4 * J / T)) (H / T) - (3 * J + |H|) / T) := mul_comm _ _
    nlinarith
  · have hr : Tendsto (fun T : ℝ ↦
        T * (pressure3D (Real.exp (-4 * J / T)) (H / T) - (3 * J + |H|) / T)) (𝓝[>] 0)
        (𝓝 0) := by
      have hlin : Tendsto (fun T : ℝ ↦ T * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun T : ℝ ↦ T * Real.log 2) (𝓝 0) (𝓝 (0 * Real.log 2)) :=
          tendsto_id.mul_const _
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' ?_ ?_ hlin
      · filter_upwards [self_mem_nhdsWithin] with T hT
        exact mul_nonneg (le_of_lt hT) (chR74A_aux_remainder J hJ H T hT).1
      · filter_upwards [self_mem_nhdsWithin] with T hT
        exact mul_le_mul_of_nonneg_left (chR74A_aux_remainder J hJ H T hT).2 (le_of_lt hT)
    have := hr.const_sub (-3 * J - |H|)
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hT0 : T ≠ 0 := ne_of_gt hT
    field_simp
    ring

/-- **C95 (section 8.1: the critical point, 7431775a).** (08:119-135; 01:279-280) Put `y_c =
e^{-4K_c}`. "Thus `m(y_c, h)/h` tends to infinity. By (eq:zero) and the same monotone convergence
argument as above, `log 2 + 3K_c - ψ_3D(y_c, 0) = ½ Σ_{n ≥ 1} m_n(y_c)/n < ∞` and `lim_{h ↓ 0}
m(y_c, h)/h = 1 + Σ_{n ≥ 1} m_n(y_c) = ∞`. The pressure is finite at `T_c` even though the reduced
zero-field susceptibility diverges." The limit identity is stated in `[0, ∞]`; the last conjunct is
the other reading of "At `T_c` the susceptibility diverges" (01:279): `1 + Σ m_n(y)`, finite for `K
< K_c` (C87), tends to infinity as `K ↑ K_c`. In 6a8987da the display is replaced by "the reduced
zero-field susceptibility `F_{y_c}(1)` diverges, while the pressure remains finite" (08:109-114);
C102 adds the edge of the moments. -/
theorem critical_susceptibility :
    Tendsto (fun h : ℝ ↦ magnetization (Real.exp (-4 * critCoupling)) h / h) (𝓝[>] 0) atTop ∧
    Tendsto (fun h : ℝ ↦ ENNReal.ofReal (magnetization (Real.exp (-4 * critCoupling)) h / h))
      (𝓝[>] 0)
      (𝓝 (1 + ∑' n : ℕ, ENNReal.ofReal (moment (n + 1) (Real.exp (-4 * critCoupling))))) ∧
    1 + ∑' n : ℕ, ENNReal.ofReal (moment (n + 1) (Real.exp (-4 * critCoupling))) = ⊤ ∧
    ¬ Summable (fun n : ℕ ↦ moment (n + 1) (Real.exp (-4 * critCoupling))) ∧
    Summable (fun n : ℕ ↦ moment (n + 1) (Real.exp (-4 * critCoupling)) / ((n : ℝ) + 1)) ∧
    Real.log 2 + 3 * critCoupling - pressure3D (Real.exp (-4 * critCoupling)) 0 =
      1 / 2 * ∑' n : ℕ, moment (n + 1) (Real.exp (-4 * critCoupling)) / ((n : ℝ) + 1) ∧
    Tendsto (fun K : ℝ ↦ 1 + ∑' n : ℕ, moment (n + 1) (Real.exp (-4 * K)))
      (𝓝[<] critCoupling) atTop := by
  have hc : 0 < critCoupling := chR84B_aux_critCoupling_pos
  have hy0 : 0 < Real.exp (-4 * critCoupling) := Real.exp_pos _
  have hy1 : Real.exp (-4 * critCoupling) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hK : Ising3D.p2F_K (Real.exp (-4 * critCoupling)) = Ising3D.criticalCoupling := by
    rw [← ch_couplingOf_eq, chCr_aux_couplingOf_exp, chCr_aux_critCoupling_eq]
  have hmom : ∀ n : ℕ, moment (n + 1) (Real.exp (-4 * critCoupling)) =
      Ising3D.exAE_M (n + 1) Ising3D.criticalCoupling := fun n ↦ by
    rw [chP_aux_moment_eq (n + 1) (by omega) _ hy0, hK]
  have hmag : magnetization (Real.exp (-4 * critCoupling)) =
      Ising3D.exAG_mag Ising3D.criticalCoupling := by
    rw [chP_aux_magnetization_eq _ hy0 hy1, hK]
  have hKc := Ising3D.criticalCoupling_pos.le
  have hchi : 1 + ∑' n : ℕ, ENNReal.ofReal (moment (n + 1) (Real.exp (-4 * critCoupling))) =
      Ising3D.exAP_chiE Ising3D.criticalCoupling := by
    simp only [hmom]
    rfl
  have hlim := Ising3D.exAP_susceptibility_tendsto _ hKc
  rw [← hchi, ← hmag] at hlim
  have htop : 1 + ∑' n : ℕ, ENNReal.ofReal (moment (n + 1) (Real.exp (-4 * critCoupling))) =
      ⊤ := hchi ▸ Ising3D.exAP_chiE_criticalCoupling
  obtain ⟨-, h12b, h12c, -, -⟩ := zero_field_pressure
  have hyc : Real.exp (-4 * critCoupling) ∈ Set.Ioc (0 : ℝ) 1 := ⟨hy0, hy1⟩
  have ha : ∀ n : ℕ, moment (n + 1) (Real.exp (-4 * critCoupling)) / ((n : ℝ) + 1) =
      2 * ((1 - Real.exp (-4 * critCoupling)) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) *
        Bval (n + 1) (Real.exp (-4 * critCoupling))) := fun n ↦ by
    rw [moment, div_pow]
    field_simp
  have hsum : Summable fun n : ℕ ↦
      moment (n + 1) (Real.exp (-4 * critCoupling)) / ((n : ℝ) + 1) := by
    simp only [ha]
    exact ((h12c _ hyc).of_abs).mul_left 2
  refine ⟨?_, hlim, htop, ?_, hsum, ?_, ?_⟩
  · rw [htop] at hlim
    exact chR74A_aux_atTop_of_ofReal hlim
  · intro hs
    rw [hchi] at htop
    refine (Ising3D.exAP_chiE_ne_top_iff _ hKc).2 ?_ htop
    simpa only [hmom] using hs
  · rw [h12b _ hyc, tsum_congr ha, tsum_mul_left, Real.log_exp]
    ring
  · have h1 := Ising3D.exAP_chiE_tendsto_top
    rw [← chCr_aux_critCoupling_eq] at h1
    refine chR74A_aux_atTop_of_ofReal (h1.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hc] with K hK'
    have hy0' : 0 < Real.exp (-4 * K) := Real.exp_pos _
    have hy1' : Real.exp (-4 * K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hK'.1])
    have hcK : couplingOf (Real.exp (-4 * K)) = K := chCr_aux_couplingOf_exp K
    obtain ⟨hs, -⟩ := susceptibility_disordered _ hy0' hy1' (by rw [hcK]; exact hK'.2)
    have hm : ∀ n : ℕ, moment (n + 1) (Real.exp (-4 * K)) = Ising3D.exAE_M (n + 1) K :=
      fun n ↦ by rw [chP_aux_moment_eq _ (by omega) _ hy0', ← ch_couplingOf_eq, hcK]
    simp only [hm] at hs ⊢
    rw [Ising3D.exAP_chiE_eq_ofReal K hK'.1.le hs]
    rfl

/-- **C97 (the partial sums approach from below, 7431775a).** (01:124-126) "Thus the partial sums
for the free energy per spin approach the answer from below. The error in the pressure is at most
`1/√N` even at zero field, uniformly in the temperature." Monotone reading: `ψ^{[N]}` decreases to
`ψ_3D` (so `-k_B T ψ^{[N]}` increases to the free energy per spin). The paper derives the sentence
from (eq:intro-error) by "Thus", so the monotonicity is a reading, not a forced one; the bound alone
is C82 (third conjunct) and C13. -/
theorem partial_sums_from_below (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (h : ℝ) :
    Antitone (fun N : ℕ ↦ truncatedPressure N y h) ∧
    Tendsto (fun N : ℕ ↦ truncatedPressure N y h) atTop (𝓝 (pressure3D y h)) ∧
    ∀ N : ℕ, 1 ≤ N → 0 ≤ truncatedPressure N y h - pressure3D y h ∧
      truncatedPressure N y h - pressure3D y h ≤ 1 / Real.sqrt N := by
  have hy : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨hy0, hy1⟩
  have hb : ∀ N : ℕ, 1 ≤ N → 0 ≤ truncatedPressure N y h - pressure3D y h ∧
      truncatedPressure N y h - pressure3D y h ≤ 1 / Real.sqrt N := fun N hN ↦ by
    obtain ⟨h1, h2⟩ := pressure_in_magnetic_field.2.2.2.2 N hN y hy h
    refine ⟨h1, h2.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
    exact pow_le_one₀ (by positivity) (chR74A_aux_sech_sq_le_one h)
  refine ⟨antitone_nat_of_succ_le fun N ↦ ?_, ?_, hb⟩
  · rw [truncatedPressure, truncatedPressure, Finset.sum_Icc_succ_top (by omega)]
    have := chR74A_aux_term_nonneg y hy0 hy1 h (N + 1) (by omega)
    linarith
  · have hs : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt N) atTop (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hd : Tendsto (fun N ↦ truncatedPressure N y h - pressure3D y h) atTop (𝓝 0) :=
      squeeze_zero' (eventually_atTop.2 ⟨1, fun N hN ↦ (hb N hN).1⟩)
        (eventually_atTop.2 ⟨1, fun N hN ↦ (hb N hN).2⟩) hs
    simpa using hd.add_const (pressure3D y h)

/-- **C99 (appendix G, the comparison with the external series, 7431775a).** (G:509-516) "put `z =
tanh K`, so `y = ((1 - z)/(1 + z))²`. The full pressure `P(z)` and the reduced pressure `F(z) = P(z)
- log 2 - 3 log cosh K` of that reference satisfy `P(z) = ψ_3D(y, 0)`, `F(z) = 3 log(1 + z) -
S(y)`", `S(y) = 𝓕(ξ₀(y), y) = Σ_{n ≥ 1} B_n(y) ξ₀^n/n`. -/
theorem pressure_comparison (K : ℝ) (hK : 0 ≤ K) :
    Real.exp (-4 * K) = ((1 - Real.tanh K) / (1 + Real.tanh K)) ^ 2 ∧
    pressure3D (Real.exp (-4 * K)) 0 - Real.log 2 - 3 * Real.log (Real.cosh K) =
      3 * Real.log (1 + Real.tanh K) -
        ∑' n : ℕ, Bval (n + 1) (Real.exp (-4 * K)) / ((n : ℝ) + 1) *
          ((1 - Real.exp (-4 * K)) / 4) ^ (n + 1) := by
  have hc := Real.cosh_pos K
  have ht1 : 1 + Real.tanh K = Real.exp K / Real.cosh K := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
    field_simp
  have ht2 : 1 - Real.tanh K = Real.exp (-K) / Real.cosh K := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [ht1, ht2, div_div_div_cancel_right₀ hc.ne', ← Real.exp_sub, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  · have hy : Real.exp (-4 * K) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
    rw [pressure_in_magnetic_field.2.1 _ hy 0, ht1, Real.log_div (Real.exp_pos K).ne' hc.ne',
      Real.log_exp, Real.log_exp, Real.cosh_zero, mul_one]
    simp only [xiOf, Real.cosh_zero, one_pow, mul_one]
    ring

end IsingGalois
