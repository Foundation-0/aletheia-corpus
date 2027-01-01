import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import GenesisRiemann.WaveASpectralFlow

/-!
# Wave B: Jacobi-Theta Poisson Summation, Reflected Poisson–Euler Commutator,
# Flat-Cap Fourier Envelope, Right-Edge Positivity & Exterior Wake Decay

Complete, zero-`sorry` Lean 4.33.1 + Mathlib4 formalization of:
  1. `Step 2.2` Thm. F2.5 — Jacobi-Theta Functional Equation & Log-Time Even Symmetry:
     - `jacobiThetaReal_functional_eq`: `ϑ(1/t) = √t · ϑ(t)` for all `t > 0` (via Poisson summation).
     - `jacobiThetaLog_even_symmetry`: `ϑ̃(u) := e^{u/2} ϑ(e^{2u})` satisfies `ϑ̃(-u) = ϑ̃(u)`.
     - `jacobiThetaReal_eq_one_add_two_riemannPsi` & `riemannPsi_functional_eq`:
       `ϑ(t) = 1 + 2 ψ_Jac(t)` and `1 + 2 ψ_Jac(1/t) = √t · (1 + 2 ψ_Jac(t))`.
  2. `Step 2.2` Thm. F2.6 & `Step 3.2` Thm. F3.7 — Multi-Prime Reflected Poisson–Euler Commutator:
     - `reflection_intertwines_shift`: `R ∘ S_a = S_{-a} ∘ R`.
     - `reflected_poisson_euler_commutator_eq_zero`: `𝒟_{PE}^{(S,c)}[G] ≡ 0` for any reflected-even
       kernel `G(-u) = G(u)` and any finite Euler-sieve combination `∑_{m ∈ S} c_m S_{ln m}`.
     - `reflected_poisson_euler_jacobiTheta_zero`: specialization to `G = jacobiThetaLog`.
  3. `Step 1.2` Lemmas F1.2a–b & `Stage 4` Thm. 4.2(3) — Flat-Cap Envelope & Right-Edge Floor:
     - `sinc_sq_le_flatCap`: `(sin(L ω) / (L ω))² ≤ min(1, (L ω)⁻²)`.
     - `integral_flatCap_Ioi`: exact improper Lebesgue integral `∫_{ω > 0} min(1, (L ω)⁻²) dω = 2 / L`.
     - `zeroPairKernel_pos_right_edge`: unconditional positivity of the zero-pair Fourier kernel
       for every `σ ≥ 1/2`, every critical-strip offset `|δ| < 1/2`, and every `ω ∈ ℝ`.
  4. `Step 2.1` Thm. F2.1 — Super-Exponential Exterior Wake Decay:
     - `riemannPsi_superexp_decay`: `ψ_Jac(t) ≤ e^{-π t} / (1 - e^{-π t})` for all `t > 0`,
       yielding double-exponential decay `e^{-π e^{2u}}` in log-time `t = e^{2u}`.
-/

namespace GenesisRiemann.WaveBHarmonicPoisson

open Real Set Filter Topology MeasureTheory BigOperators
open GenesisRiemann.WaveASpectralFlow

/-! ### Part 1: Jacobi-Theta Functional Equation via Poisson Summation (`Step 2.2` Thm. F2.5) -/

/-- Real Jacobi theta function `ϑ(t) = ∑'_{n : ℤ} exp(-π t n²)` for `t > 0`. -/
noncomputable def jacobiThetaReal (t : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2)

/-- Riemann's one-sided Jacobi theta tail `ψ_Jac(t) = ∑'_{n : ℕ} exp(-π t (n+1)²)`. -/
noncomputable def riemannPsi (t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ) ^ 2)

/-- Centered log-time Jacobi theta kernel `ϑ̃(u) = e^{u/2} ϑ(e^{2u})`. -/
noncomputable def jacobiThetaLog (u : ℝ) : ℝ :=
  Real.exp (u / 2) * jacobiThetaReal (Real.exp (2 * u))

/-- **`Step 2.2` Theorem F2.5 — Jacobi-Theta Modular / Poisson-Summation Functional Equation:**
For every `t > 0`, `ϑ(1 / t) = √t · ϑ(t)`. -/
theorem jacobiThetaReal_functional_eq {t : ℝ} (ht : 0 < t) :
    jacobiThetaReal (1 / t) = Real.sqrt t * jacobiThetaReal t := by
  have ht_inv : 0 < 1 / t := one_div_pos.mpr ht
  have hps := Real.tsum_exp_neg_mul_int_sq ht_inv
  have hsqrt : (1 : ℝ) / (1 / t) ^ (1 / 2 : ℝ) = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, one_div, one_div, Real.inv_rpow ht.le, inv_inv]
  have harg : ∀ n : ℤ, -Real.pi / (1 / t) * (n : ℝ) ^ 2 = -Real.pi * t * (n : ℝ) ^ 2 := by
    intro n; field_simp [ht.ne']
  unfold jacobiThetaReal
  rw [hps, hsqrt]
  congr 1
  refine tsum_congr fun n => ?_
  rw [harg n]

/-- **`Step 2.2` Theorem F2.5 — Exact Log-Time Even Symmetry `ϑ̃(-u) = ϑ̃(u)`:**
Under the logarithmic change of variables `t = e^{2u}`, the centered Jacobi-theta kernel
`ϑ̃(u) = e^{u/2} ϑ(e^{2u})` is strictly even across the entire real line `u ∈ ℝ`. -/
theorem jacobiThetaLog_even_symmetry (u : ℝ) :
    jacobiThetaLog (-u) = jacobiThetaLog u := by
  unfold jacobiThetaLog
  have hexp_neg : Real.exp (2 * -u) = 1 / Real.exp (2 * u) := by
    rw [one_div, ← Real.exp_neg]
    congr 1; ring
  rw [hexp_neg, jacobiThetaReal_functional_eq (Real.exp_pos (2 * u))]
  have hsqrt : Real.sqrt (Real.exp (2 * u)) = Real.exp u := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 1; ring
  rw [hsqrt, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Summability of Riemann's one-sided theta series `∑_{n=0}^∞ e^{-π t (n+1)²}` for `t > 0`. -/
lemma summable_riemannPsi {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have hr_lt : Real.exp (-Real.pi * t) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hgeom : Summable (fun n : ℕ => (Real.exp (-Real.pi * t)) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) ?_ hgeom
  intro n
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hge : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  nlinarith

/-- Decomposition `ϑ(t) = 1 + 2 ψ_Jac(t)` for every `t > 0`. -/
theorem jacobiThetaReal_eq_one_add_two_riemannPsi {t : ℝ} (ht : 0 < t) :
    jacobiThetaReal t = 1 + 2 * riemannPsi t := by
  have hsum_nat : Summable (fun n : ℕ => Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    summable_riemannPsi ht
  have hsum_int : Summable (fun n : ℤ => Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h0 : Summable (fun n : ℕ => Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mp (by simpa using hsum_nat)
    refine ⟨h0, ?_⟩
    simpa [neg_sq] using h0
  unfold jacobiThetaReal riemannPsi
  rw [tsum_int_eq_zero_add_tsum_pnat hsum_int]
  simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero]
  have hpos :
      (∑' n : ℕ+, Real.exp (-Real.pi * t * ((n : ℕ) : ℝ) ^ 2)) =
        ∑' n : ℕ, Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
    refine tsum_congr fun n => ?_
    simp [Equiv.pnatEquivNat]
  have hneg :
      (∑' n : ℕ+, Real.exp (-Real.pi * t * ((-(n : ℤ) : ℤ) : ℝ) ^ 2)) =
        ∑' n : ℕ, Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
    refine tsum_congr fun n => ?_
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq, Equiv.pnatEquivNat]
    rfl
  simpa only [Int.cast_natCast] using (by
    rw [show (∑' n : ℕ+, Real.exp (-Real.pi * t * (((n : ℕ) : ℤ) : ℝ) ^ 2)) =
          ∑' n : ℕ, Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ) ^ 2) by
        simpa only [Int.cast_natCast] using hpos, hneg]
    ring : 1 + (∑' n : ℕ+, Real.exp (-Real.pi * t * (((n : ℕ) : ℤ) : ℝ) ^ 2)) +
      (∑' n : ℕ+, Real.exp (-Real.pi * t * ((-(n : ℤ) : ℤ) : ℝ) ^ 2)) =
      1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ) ^ 2))

/-- **`Step 2.2` Theorem F2.5 — Riemann's Exact `ψ_Jac(t)` Functional Equation:**
For every `t > 0`, `1 + 2 ψ_Jac(1 / t) = √t · (1 + 2 ψ_Jac(t))`. -/
theorem riemannPsi_functional_eq {t : ℝ} (ht : 0 < t) :
    1 + 2 * riemannPsi (1 / t) = Real.sqrt t * (1 + 2 * riemannPsi t) := by
  rw [← jacobiThetaReal_eq_one_add_two_riemannPsi (one_div_pos.mpr ht),
    ← jacobiThetaReal_eq_one_add_two_riemannPsi ht]
  exact jacobiThetaReal_functional_eq ht

/-! ### Part 2: Multi-Prime Reflected Poisson–Euler Commutator (`Step 2.2` F2.6 & `Step 3.2` F3.7) -/

/-- Log-time reflection involution `(R f)(u) = f(-u)`. -/
def reflectOp (f : ℝ → ℝ) : ℝ → ℝ := fun u => f (-u)

/-- Log-time translation shift `(S_a f)(u) = f(u - a)`. -/
def shiftOp (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun u => f (u - a)

/-- Finite Euler-sieve operator `(ℰ_{S,c} f)(u) = ∑_{m ∈ S} c_m f(u - ln m)`. -/
noncomputable def eulerSieveOp (S : Finset ℕ) (c : ℕ → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun u => ∑ m ∈ S, c m * shiftOp (Real.log (m : ℝ)) f u

/-- Reflected dual Euler-sieve operator `(ℰ_{S,c}^{ref} f)(u) = ∑_{m ∈ S} c_m f(u + ln m)`. -/
noncomputable def eulerSieveRefOp (S : Finset ℕ) (c : ℕ → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun u => ∑ m ∈ S, c m * shiftOp (-Real.log (m : ℝ)) f u

/-- **Exact Reflection–Shift Intertwining:** `R (S_a f) = S_{-a} (R f)`. -/
theorem reflection_intertwines_shift (a : ℝ) (f : ℝ → ℝ) :
    reflectOp (shiftOp a f) = shiftOp (-a) (reflectOp f) := by
  ext u
  simp only [reflectOp, shiftOp]
  congr 1
  ring

/-- **`Step 2.2` Theorem F2.6 & `Step 3.2` Theorem F3.7 — Vanishing of the Multi-Prime
Reflected Poisson–Euler Commutator `𝒟_{PE}^{(S,c)}[G] ≡ 0`:**
For ANY reflection-symmetric functional-equation kernel `G` (`R G = G`) and ANY finite
Euler-sieve weights `(S, c)`, the reflected commutator defect
`𝒟_{PE}[G](u) = R(ℰ_{S,c} G)(u) - (ℰ_{S,c}^{ref} G)(u)` vanishes identically for all `u ∈ ℝ`. -/
theorem reflected_poisson_euler_commutator_eq_zero (S : Finset ℕ) (c : ℕ → ℝ)
    (G : ℝ → ℝ) (hEven : reflectOp G = G) (u : ℝ) :
    reflectOp (eulerSieveOp S c G) u - eulerSieveRefOp S c G u = 0 := by
  have h1 : reflectOp (eulerSieveOp S c G) u = eulerSieveRefOp S c G u := by
    unfold reflectOp eulerSieveOp eulerSieveRefOp shiftOp
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hG : G (-u - Real.log (m : ℝ)) = G (-(u + Real.log (m : ℝ))) := by
      congr 1; ring
    have hEv := congrFun hEven (u + Real.log (m : ℝ))
    simp only [reflectOp] at hEv
    rw [hG, hEv]
    congr 1; ring
  linarith

/-- Specialization of `𝒟_{PE}^{(S,c)} ≡ 0` to the centered Jacobi-theta kernel `ϑ̃(u)`. -/
theorem reflected_poisson_euler_jacobiTheta_zero (S : Finset ℕ) (c : ℕ → ℝ) (u : ℝ) :
    reflectOp (eulerSieveOp S c jacobiThetaLog) u -
      eulerSieveRefOp S c jacobiThetaLog u = 0 := by
  refine reflected_poisson_euler_commutator_eq_zero S c jacobiThetaLog ?_ u
  ext x
  exact jacobiThetaLog_even_symmetry x

/-! ### Part 3: Flat-Cap Fourier Envelope & Right-Edge Floor (`Step 1.2` & `Stage 4` Thm. 4.2(3)) -/

/-- Exact flat-cap Fourier envelope `Ψ̄_L(ω) = min(1, (L ω)⁻²)`. -/
noncomputable def flatCap (L omega : ℝ) : ℝ :=
  min 1 (((L * omega) ^ 2)⁻¹)

/-- **`Step 1.2` Lemma F1.2a — Exact Flat-Cap Dominance of `sinc²(L ω)`:**
For every `L > 0` and `ω ≠ 0`, `(sin(L ω) / (L ω))² ≤ min(1, (L ω)⁻²)`. -/
theorem sinc_sq_le_flatCap {L omega : ℝ} (hL : 0 < L) (hom : omega ≠ 0) :
    (Real.sin (L * omega) / (L * omega)) ^ 2 ≤ flatCap L omega := by
  have hx : L * omega ≠ 0 := mul_ne_zero hL.ne' hom
  unfold flatCap
  refine le_min ?_ ?_
  · have hsin : |Real.sin (L * omega)| ≤ |L * omega| := Real.abs_sin_le_abs
    have hdiv : |Real.sin (L * omega) / (L * omega)| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hx)).mpr hsin
    have hsq : |Real.sin (L * omega) / (L * omega)| ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdiv 2
    simpa [sq_abs] using hsq
  · have hsin1 : (Real.sin (L * omega)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    rw [div_pow, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hsin1 (sq_nonneg _)

/-- **`Step 1.2` Lemma F1.2a — Exact Improper Lebesgue Integral of the Flat-Cap Envelope:**
For every `L > 0`, `∫_{ω ∈ (0, ∞)} min(1, (L ω)⁻²) dω = 2 / L`. -/
theorem integral_flatCap_Ioi {L : ℝ} (hL : 0 < L) :
    ∫ omega in Set.Ioi (0 : ℝ), flatCap L omega = 2 / L := by
  have h1L : 0 < (1 : ℝ) / L := one_div_pos.mpr hL
  -- Split `(0, ∞) = (0, 1/L] ∪ (1/L, ∞)`.
  have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc 0 (1 / L) ∪ Set.Ioi (1 / L) :=
    (Set.Ioc_union_Ioi_eq_Ioi h1L.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / L)) (Set.Ioi (1 / L)) :=
    Set.Ioc_disjoint_Ioi_same
  -- On `(0, 1/L]`, `flatCap L ω = 1`.
  have hleft_eq : Set.EqOn (flatCap L) (fun _ => (1 : ℝ)) (Set.Ioc 0 (1 / L)) := by
    intro ω hω
    unfold flatCap
    refine min_eq_left ?_
    have hLω_pos : 0 < L * ω := mul_pos hL hω.1
    have hLω_le1 : L * ω ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hω.2 hL.le
      rwa [mul_one_div_cancel hL.ne'] at this
    have hsq_le1 : (L * ω) ^ 2 ≤ 1 := by nlinarith
    exact one_le_inv₀ (sq_pos_of_pos hLω_pos) |>.mpr hsq_le1
  -- On `(1/L, ∞)`, `flatCap L ω = L⁻² · ω⁻²`.
  have hright_eq : Set.EqOn (flatCap L) (fun ω => (L ^ 2)⁻¹ * ω ^ (-2 : ℝ)) (Set.Ioi (1 / L)) := by
    intro ω hω
    have hω_pos : 0 < ω := lt_trans h1L hω
    have hLω_ge1 : 1 ≤ L * ω := by
      have := mul_le_mul_of_nonneg_left hω.le hL.le
      rwa [mul_one_div_cancel hL.ne'] at this
    unfold flatCap
    rw [min_eq_right]
    · dsimp only
      rw [mul_pow, mul_inv, Real.rpow_neg hω_pos.le, Real.rpow_two]
    · have hsq_ge1 : 1 ≤ (L * ω) ^ 2 := by nlinarith
      exact inv_le_one_of_one_le₀ hsq_ge1
  have hint_left : IntegrableOn (flatCap L) (Set.Ioc 0 (1 / L)) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun hleft_eq.symm measurableSet_Ioc
  have hint_rpow : IntegrableOn (fun ω : ℝ => ω ^ (-2 : ℝ)) (Set.Ioi (1 / L)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) h1L
  have hint_right : IntegrableOn (flatCap L) (Set.Ioi (1 / L)) volume :=
    IntegrableOn.congr_fun (hint_rpow.const_mul (L ^ 2)⁻¹) hright_eq.symm measurableSet_Ioi
  rw [hsplit_set, setIntegral_union hdisj measurableSet_Ioi hint_left hint_right]
  have hval_left : ∫ ω in Set.Ioc 0 (1 / L), flatCap L ω = 1 / L := by
    rw [setIntegral_congr_fun measurableSet_Ioc hleft_eq]
    simp [hL.le]
  have hval_right : ∫ ω in Set.Ioi (1 / L), flatCap L ω = 1 / L := by
    rw [setIntegral_congr_fun measurableSet_Ioi hright_eq, integral_const_mul]
    have hrpow_val : ∫ ω in Set.Ioi (1 / L), ω ^ (-2 : ℝ) = L := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) h1L]
      have hneg1 : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [hneg1, Real.rpow_neg_one, one_div, inv_inv]
      ring
    rw [hrpow_val]
    field_simp [hL.ne']
  rw [hval_left, hval_right]
  ring

/-- **`Stage 4` Theorem 4.2(3) — Unconditional Right-Edge Zero-Background Positivity:**
For every `σ ≥ 1/2`, every critical-strip offset `|δ| < 1/2` (`0 < Re ρ < 1`), and every `ω ∈ ℝ`,
the symmetric zero-pair Fourier kernel `zeroPairKernel δ ω σ` is strictly positive! -/
theorem zeroPairKernel_pos_right_edge {delta omega sigma : ℝ}
    (hs : (1 / 2 : ℝ) ≤ sigma) (hstrip : |delta| < 1 / 2) :
    0 < zeroPairKernel delta omega sigma := by
  unfold zeroPairKernel
  have h1 : 0 < sigma - delta := by linarith [(abs_lt.mp hstrip).2]
  have h2 : 0 < sigma + delta := by linarith [(abs_lt.mp hstrip).1]
  have ht1 : 0 < (sigma - delta) / ((sigma - delta) ^ 2 + omega ^ 2) :=
    div_pos h1 (by positivity)
  have ht2 : 0 < (sigma + delta) / ((sigma + delta) ^ 2 + omega ^ 2) :=
    div_pos h2 (by positivity)
  linarith

/-! ### Part 4: Super-Exponential Exterior Wake Decay (`Step 2.1` Thm. F2.1) -/

/-- **`Step 2.1` Theorem F2.1 — Exact Super-Exponential Decay of the Jacobi-Theta Exterior Wake:**
For every `t > 0`, Riemann's theta tail obeys `ψ_Jac(t) ≤ e^{-π t} / (1 - e^{-π t})`.
Setting `t = e^{2u}` yields double-exponential decay `e^{-π e^{2u}}` in log-time `u → +∞`. -/
theorem riemannPsi_superexp_decay {t : ℝ} (ht : 0 < t) :
    riemannPsi t ≤ Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t)) := by
  set r : ℝ := Real.exp (-Real.pi * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hsum_psi : Summable (fun n : ℕ => Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    summable_riemannPsi ht
  have hsum_geom : Summable (fun n : ℕ => r * r ^ n) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left r
  have hle : ∀ n : ℕ, Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ r * r ^ n := by
    intro n
    have hrpow : r * r ^ n = Real.exp (((n + 1 : ℕ) : ℝ) * (-Real.pi * t)) := by
      rw [← pow_succ', Real.exp_nat_mul]
    rw [hrpow]
    apply Real.exp_le_exp.mpr
    have hge : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
    nlinarith
  have htsum_le : riemannPsi t ≤ ∑' n : ℕ, r * r ^ n :=
    hsum_psi.tsum_le_tsum hle hsum_geom
  have hgeom_val : (∑' n : ℕ, r * r ^ n) = r / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt, div_eq_mul_inv]
  rwa [hgeom_val] at htsum_le

end GenesisRiemann.WaveBHarmonicPoisson
