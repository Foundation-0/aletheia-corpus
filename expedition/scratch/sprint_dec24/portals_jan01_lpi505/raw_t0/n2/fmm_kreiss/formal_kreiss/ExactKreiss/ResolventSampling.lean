import ExactKreiss.Base
import ExactKreiss.Circle
import ExactKreiss.Perturbation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Compactness.Compact

/-!
# Section 3: Reflected Resolvent Bound (6) and Resolvent `ℓ^q` Sampling Bound (Proposition 3)

Proves:
1. `reflected_resolvent_bound` (equation (6)):
   for `HasKreissBound A K` (`K > 1`), `‖ζ‖ = 1`, `U = conj ζ • A`, `t > 0`,
   `P = t • resolvent U (1 + t)`:
   `‖2 • P - 1‖ ≤ DVal K` and `‖(2 + t) • P - (1 + t) • 1‖ ≤ DVal K + (1 + K) * t`.
2. `resolvent_sampling_arc`: local `ℓ^q` resolvent sampling bound on an arc of angular diameter
   `≤ Δ / (12 * (1 + K))`.
3. `resolvent_sampling_bound` (Proposition 3, equation (5)):
   for every `K > 1`, `bVal K < γ < 1`, `Δ = γ - bVal K`, `q = 2 / (1 - γ)`, `0 < s ≤ 1`,
   any finite `s`-separated family of angles `θ : ι → Real.Angle`, any `A : H →L[ℂ] H` with
   `HasKreissBound A K`, and any `x : H`:
   `(∑ j, ‖(s : ℂ) • resolvent A ((1 + s) * unitVec (θ j)) x‖ ^ q) ^ (1 / q)
     ≤ C_K * Δ ^ (-1 - 1 / q) * ‖x‖`.
-/

noncomputable section

namespace ExactKreiss

open Real Complex Finset Filter Topology
open scoped InnerProductSpace

section ReflectedResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Equation (6): reflected resolvent estimate on a complex Hilbert space. -/
theorem reflected_resolvent_bound {A : H →L[ℂ] H} {K : ℝ} (hK1 : 1 < K)
    (hA : HasKreissBound A K) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) :
    let U : H →L[ℂ] H := starRingEnd ℂ ζ • A
    let P : H →L[ℂ] H := (t : ℂ) • resolvent U ((1 + t : ℝ) : ℂ)
    let Q_op : H →L[ℂ] H := ((2 + t : ℝ) : ℂ) • P - ((1 + t : ℝ) : ℂ) • 1
    ‖P‖ ≤ K ∧ ‖(2 : ℂ) • P - 1‖ ≤ DVal K ∧ ‖Q_op‖ ≤ DVal K + (1 + K) * t := by
  intro U P Q_op
  have hU : HasKreissBound U K := hA.smul_unit (by simpa using hζ)
  have hK0 : 0 < K := by linarith
  have hd_pos : 0 < dVal K := dVal_pos hK1
  have hd_lt1 : dVal K < 1 := dVal_lt_one hK1.le
  have h1md : 0 < 1 - dVal K := by linarith
  have hd_sq : 1 - dVal K ^ 2 = (K ^ 2)⁻¹ := one_sub_dVal_sq hK1.le
  -- Bound `‖P‖ ≤ K`
  have hP_norm : ‖P‖ ≤ K := by
    have hnorm : 1 < ‖((1 + t : ℝ) : ℂ)‖ := by rw [Complex.norm_of_nonneg (by linarith)]; linarith
    have hres := hU.norm_resolvent_le hnorm
    rw [Complex.norm_of_nonneg (by linarith), show 1 + t - 1 = t by ring] at hres
    dsimp [P]
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  -- Core accretivity inequality for `F = 1 - U`: `-d ‖F x‖ ‖x‖ ≤ Re⟪F x, x⟫`
  let F : H →L[ℂ] H := 1 - U
  have hF_acc : ∀ x : H, -(dVal K * ‖F x‖ * ‖x‖) ≤ (⟪F x, x⟫_ℂ).re := by
    intro x
    have hquad : ∀ r : ℝ, 0 < r →
        0 ≤ ‖F x‖ ^ 2 + 2 * r * (⟪F x, x⟫_ℂ).re + dVal K ^ 2 * r ^ 2 * ‖x‖ ^ 2 := by
      intro r hr
      have hnorm : 1 < ‖((1 + r : ℝ) : ℂ)‖ := by rw [Complex.norm_of_nonneg (by linarith)]; linarith
      have hmem : ((1 + r : ℝ) : ℂ) ∈ resolventSet ℂ U := hU.mem_resolventSet hnorm
      have hres := hU.norm_resolvent_le hnorm
      rw [Complex.norm_of_nonneg (by linarith), show 1 + r - 1 = r by ring] at hres
      have hx_eq : x = resolvent U ((1 + r : ℝ) : ℂ) (F x + (r : ℂ) • x) := by
        have hinv : resolvent U ((1 + r : ℝ) : ℂ) * (algebraMap ℂ (H →L[ℂ] H) ((1 + r : ℝ) : ℂ) - U) = 1 :=
          Ring.inverse_mul_cancel _ hmem
        have happ : resolvent U ((1 + r : ℝ) : ℂ) (((algebraMap ℂ (H →L[ℂ] H) ((1 + r : ℝ) : ℂ) - U)) x) = x :=
          congrArg (fun T : H →L[ℂ] H => T x) hinv
        have harg : (algebraMap ℂ (H →L[ℂ] H) ((1 + r : ℝ) : ℂ) - U) x = F x + (r : ℂ) • x := by
          rw [Algebra.algebraMap_eq_smul_one]
          change ((1 + r : ℝ) : ℂ) • x - U x = (x - U x) + (r : ℂ) • x
          rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
          abel
        rw [harg] at happ
        exact happ.symm
      have hlower : (r / K) * ‖x‖ ≤ ‖F x + (r : ℂ) • x‖ := by
        have h1 : ‖x‖ ≤ ‖resolvent U ((1 + r : ℝ) : ℂ)‖ * ‖F x + (r : ℂ) • x‖ := by
          conv_lhs => rw [hx_eq]
          exact ContinuousLinearMap.le_opNorm _ _
        have h2 : r * ‖x‖ ≤ K * ‖F x + (r : ℂ) • x‖ := by
          calc
            r * ‖x‖ ≤ r * (‖resolvent U ((1 + r : ℝ) : ℂ)‖ * ‖F x + (r : ℂ) • x‖) :=
              mul_le_mul_of_nonneg_left h1 hr.le
            _ = (r * ‖resolvent U ((1 + r : ℝ) : ℂ)‖) * ‖F x + (r : ℂ) • x‖ := by ring
            _ ≤ K * ‖F x + (r : ℂ) • x‖ := mul_le_mul_of_nonneg_right hres (norm_nonneg _)
        rw [div_mul_eq_mul_div, div_le_iff₀ hK0]; linarith
      have hsq : ((r / K) * ‖x‖) ^ 2 ≤ ‖F x + (r : ℂ) • x‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlower 2
      have hexp : ‖F x + (r : ℂ) • x‖ ^ 2 =
          ‖F x‖ ^ 2 + 2 * r * (⟪F x, x⟫_ℂ).re + r ^ 2 * ‖x‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_of_nonneg hr.le, mul_pow,
          inner_smul_right]
        have hre : RCLike.re ((r : ℂ) * ⟪F x, x⟫_ℂ) = r * (⟪F x, x⟫_ℂ).re := by
          change ((r : ℂ) * ⟪F x, x⟫_ℂ).re = _
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hre]; ring
      rw [hexp] at hsq
      have hrk : ((r / K) * ‖x‖) ^ 2 = (1 - dVal K ^ 2) * r ^ 2 * ‖x‖ ^ 2 := by
        rw [hd_sq]; field_simp [hK0.ne']
      linarith
    by_cases hx : ‖x‖ = 0
    · have hx0 : x = 0 := norm_eq_zero.mp hx
      simp [hx0]
    · by_cases hFx : ‖F x‖ = 0
      · have hFx0 : F x = 0 := norm_eq_zero.mp hFx
        simp [hFx0]
      · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
        have hFx_pos : 0 < ‖F x‖ := lt_of_le_of_ne (norm_nonneg (F x)) (Ne.symm hFx)
        set r := ‖F x‖ / (dVal K * ‖x‖)
        have hr_pos : 0 < r := by positivity
        have hq := hquad r hr_pos
        have hr_sq : dVal K ^ 2 * r ^ 2 * ‖x‖ ^ 2 = ‖F x‖ ^ 2 := by
          dsimp [r]; field_simp [hd_pos.ne', hx_pos.ne']
        rw [hr_sq] at hq
        have hdiv : ‖F x‖ ^ 2 / r = dVal K * ‖F x‖ * ‖x‖ := by
          dsimp [r]; field_simp [hd_pos.ne', hx_pos.ne', hFx_pos.ne']
        have hmul_le : -(‖F x‖ ^ 2) ≤ r * (⟪F x, x⟫_ℂ).re := by linarith
        have hq'' : -(‖F x‖ ^ 2 / r) ≤ (⟪F x, x⟫_ℂ).re := by
          have : -(‖F x‖ ^ 2) / r ≤ (⟪F x, x⟫_ℂ).re := (div_le_iff₀' hr_pos).mpr hmul_le
          rwa [neg_div] at this
        linarith
  -- Bound `‖2 P - 1‖ ≤ DVal K`
  have h2P_norm : ‖(2 : ℂ) • P - 1‖ ≤ DVal K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (DVal_pos hK1.le).le fun y => ?_
    have hnorm : 1 < ‖((1 + t : ℝ) : ℂ)‖ := by rw [Complex.norm_of_nonneg (by linarith)]; linarith
    have hmem : ((1 + t : ℝ) : ℂ) ∈ resolventSet ℂ U := hU.mem_resolventSet hnorm
    set x : H := resolvent U ((1 + t : ℝ) : ℂ) y
    have hy_eq : y = (t : ℂ) • x + F x := by
      have hmul : (algebraMap ℂ (H →L[ℂ] H) ((1 + t : ℝ) : ℂ) - U) * resolvent U ((1 + t : ℝ) : ℂ) = 1 :=
        Ring.mul_inverse_cancel _ hmem
      have happ : (algebraMap ℂ (H →L[ℂ] H) ((1 + t : ℝ) : ℂ) - U) x = y :=
        congrArg (fun T : H →L[ℂ] H => T y) hmul
      rw [Algebra.algebraMap_eq_smul_one] at happ
      change ((1 + t : ℝ) : ℂ) • x - U x = y at happ
      rw [← happ]
      change ((1 + t : ℝ) : ℂ) • x - U x = (t : ℂ) • x + (x - U x)
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
      abel
    have h2Py : ((2 : ℂ) • P - 1) y = (t : ℂ) • x - F x := by
      change (2 : ℂ) • ((t : ℂ) • x) - y = (t : ℂ) • x - F x
      conv_lhs => rw [hy_eq]
      rw [smul_smul, two_mul, add_smul]
      abel
    rw [h2Py, hy_eq]
    have hsq_plus : ‖(t : ℂ) • x + F x‖ ^ 2 =
        t ^ 2 * ‖x‖ ^ 2 + 2 * t * (⟪F x, x⟫_ℂ).re + ‖F x‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_of_nonneg ht.le, mul_pow,
        inner_smul_left, Complex.conj_ofReal]
      have hre : RCLike.re ((t : ℂ) * ⟪x, F x⟫_ℂ) = t * (⟪F x, x⟫_ℂ).re := by
        change ((t : ℂ) * ⟪x, F x⟫_ℂ).re = _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          ← inner_conj_symm (F x) x, Complex.conj_re]
      rw [hre]; ring
    have hsq_minus : ‖(t : ℂ) • x - F x‖ ^ 2 =
        t ^ 2 * ‖x‖ ^ 2 - 2 * t * (⟪F x, x⟫_ℂ).re + ‖F x‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_of_nonneg ht.le, mul_pow,
        inner_smul_left, Complex.conj_ofReal]
      have hre : RCLike.re ((t : ℂ) * ⟪x, F x⟫_ℂ) = t * (⟪F x, x⟫_ℂ).re := by
        change ((t : ℂ) * ⟪x, F x⟫_ℂ).re = _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          ← inner_conj_symm (F x) x, Complex.conj_re]
      rw [hre]; ring
    have hmain_sq : (1 - dVal K) * ‖(t : ℂ) • x - F x‖ ^ 2 ≤
        (1 + dVal K) * ‖(t : ℂ) • x + F x‖ ^ 2 := by
      rw [hsq_plus, hsq_minus]
      have hacc := hF_acc x
      have hsq_nn : 0 ≤ (t * ‖x‖ - ‖F x‖) ^ 2 := sq_nonneg _
      nlinarith
    have hD_sq : ‖(t : ℂ) • x - F x‖ ^ 2 ≤ (DVal K * ‖(t : ℂ) • x + F x‖) ^ 2 := by
      rw [mul_pow, DVal_sq_eq hK1.le, div_mul_eq_mul_div, le_div_iff₀ h1md]
      linarith
    have hD_nn : 0 ≤ DVal K * ‖(t : ℂ) • x + F x‖ :=
      mul_nonneg (DVal_pos hK1.le).le (norm_nonneg _)
    nlinarith [norm_nonneg ((t : ℂ) • x - F x), hD_nn]
  -- Bound `‖Q_op‖ ≤ DVal K + (1 + K) * t`
  have hQ_norm : ‖Q_op‖ ≤ DVal K + (1 + K) * t := by
    have hdecomp : Q_op = ((2 : ℂ) • P - 1) + (t : ℂ) • (P - 1) := by
      apply ContinuousLinearMap.ext; intro x
      change ((2 + t : ℝ) : ℂ) • P x - ((1 + t : ℝ) : ℂ) • x =
        ((2 : ℂ) • P x - x) + (t : ℂ) • (P x - x)
      rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
      module
    rw [hdecomp]
    have hP1 : ‖P - (1 : H →L[ℂ] H)‖ ≤ K + 1 :=
      (norm_sub_le P 1).trans (add_le_add hP_norm ContinuousLinearMap.norm_id_le)
    calc
      ‖((2 : ℂ) • P - 1) + (t : ℂ) • (P - 1)‖
          ≤ ‖(2 : ℂ) • P - 1‖ + ‖(t : ℂ) • (P - 1)‖ := norm_add_le _ _
      _ = ‖(2 : ℂ) • P - 1‖ + t * ‖P - (1 : H →L[ℂ] H)‖ := by
            rw [norm_smul, Complex.norm_of_nonneg ht.le]
      _ ≤ DVal K + t * (K + 1) := add_le_add h2P_norm (mul_le_mul_of_nonneg_left hP1 ht.le)
      _ = DVal K + (1 + K) * t := by ring
  exact ⟨hP_norm, h2P_norm, hQ_norm⟩

/-- Algebraic commutator identity for `Q_op` and `v = s R_A((1 + s) ζ w) y`:
`(Q_op - mobius t w • 1) v = ((2 + t) / (1 + t - w)) • P (s • (w • v - conj ζ • y))`. -/
theorem mobius_resolvent_error_identity {A : H →L[ℂ] H} {K : ℝ} (hA : HasKreissBound A K)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {w : ℂ} (hw : ‖w‖ = 1) (y : H) :
    let U : H →L[ℂ] H := starRingEnd ℂ ζ • A
    let P : H →L[ℂ] H := (t : ℂ) • resolvent U ((1 + t : ℝ) : ℂ)
    let Q_op : H →L[ℂ] H := ((2 + t : ℝ) : ℂ) • P - ((1 + t : ℝ) : ℂ) • 1
    let v : H := (s : ℂ) • resolvent A (((1 + s : ℝ) : ℂ) * (ζ * w)) y
    Q_op v - mobius t w • v =
      ((((2 + t : ℝ) : ℂ) / (((1 + t : ℝ) : ℂ) - w)) * (s : ℂ)) •
        P (w • v - starRingEnd ℂ ζ • y) := by
  intro U P Q_op v
  have hζ_mul : starRingEnd ℂ ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
  have hU : HasKreissBound U K := hA.smul_unit (by simpa using hζ)
  have ht_mem : ((1 + t : ℝ) : ℂ) ∈ resolventSet ℂ U :=
    hU.mem_resolventSet (by rw [Complex.norm_of_nonneg (by linarith)]; linarith)
  have hs_mem : ((1 + s : ℝ) : ℂ) * (ζ * w) ∈ resolventSet ℂ A :=
    hA.mem_resolventSet (by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith), hζ, hw, mul_one, mul_one]
      linarith)
  -- Step 1: `(U - w • 1) v = s • (w • v - conj ζ • y)`
  have hUv : U v - w • v = (s : ℂ) • (w • v - starRingEnd ℂ ζ • y) := by
    have hmul : (algebraMap ℂ (H →L[ℂ] H) (((1 + s : ℝ) : ℂ) * (ζ * w)) - A) *
        resolvent A (((1 + s : ℝ) : ℂ) * (ζ * w)) = 1 :=
      Ring.mul_inverse_cancel _ hs_mem
    have happ : (s : ℂ) • ((algebraMap ℂ (H →L[ℂ] H) (((1 + s : ℝ) : ℂ) * (ζ * w)) - A)
        (resolvent A (((1 + s : ℝ) : ℂ) * (ζ * w)) y)) = (s : ℂ) • y :=
      congrArg (fun T : H →L[ℂ] H => (s : ℂ) • T y) hmul
    rw [Algebra.algebraMap_eq_smul_one] at happ
    have hAv : (((1 + s : ℝ) : ℂ) * (ζ * w)) • v - A v = (s : ℂ) • y := by
      change (s : ℂ) • ((((1 + s : ℝ) : ℂ) * (ζ * w)) • resolvent A (((1 + s : ℝ) : ℂ) * (ζ * w)) y -
        A (resolvent A (((1 + s : ℝ) : ℂ) * (ζ * w)) y)) = (s : ℂ) • y at happ
      have hv_def : v = (s : ℂ) • resolvent A (((1 + s : ℝ) : ℂ) * (ζ * w)) y := rfl
      rw [hv_def, A.map_smul (s : ℂ), smul_comm (((1 + s : ℝ) : ℂ) * (ζ * w)) (s : ℂ), ← smul_sub]
      exact happ
    have hrot := congrArg (fun z : H => starRingEnd ℂ ζ • z) hAv
    rw [smul_sub] at hrot
    have hcoeff : starRingEnd ℂ ζ * (((1 + s : ℝ) : ℂ) * (ζ * w)) = ((1 + s : ℝ) : ℂ) * w := by
      calc
        starRingEnd ℂ ζ * (((1 + s : ℝ) : ℂ) * (ζ * w))
            = (starRingEnd ℂ ζ * ζ) * (((1 + s : ℝ) : ℂ) * w) := by ring
        _ = ((1 + s : ℝ) : ℂ) * w := by rw [hζ_mul, one_mul]
    have hrot_lhs : starRingEnd ℂ ζ • ((((1 + s : ℝ) : ℂ) * (ζ * w)) • v) =
        (((1 + s : ℝ) : ℂ) * w) • v := by
      rw [smul_smul, hcoeff]
    rw [hrot_lhs, smul_smul (starRingEnd ℂ ζ) (s : ℂ) y] at hrot
    have hUv_eq : U v = starRingEnd ℂ ζ • A v := rfl
    rw [hUv_eq]
    have h1 : (((1 + s : ℝ) : ℂ) * w) • v = w • v + ((s : ℂ) * w) • v := by
      push_cast; rw [add_mul, one_mul, add_smul]
    rw [h1] at hrot
    rw [smul_sub, smul_smul (s : ℂ) w v, smul_smul (s : ℂ) (starRingEnd ℂ ζ) y,
      mul_comm (s : ℂ) (starRingEnd ℂ ζ)]
    have h2 : starRingEnd ℂ ζ • A v = w • v + ((s : ℂ) * w) • v - (starRingEnd ℂ ζ * (s : ℂ)) • y := by
      rw [← hrot]; abel
    rw [h2]; abel
  -- Step 2: `P (((1 + t) • 1 - U) v) = t • v`
  have hP_inv : P (((1 + t : ℝ) : ℂ) • v - U v) = (t : ℂ) • v := by
    have hmul : resolvent U ((1 + t : ℝ) : ℂ) *
        (algebraMap ℂ (H →L[ℂ] H) ((1 + t : ℝ) : ℂ) - U) = 1 :=
      Ring.inverse_mul_cancel _ ht_mem
    have happ : (t : ℂ) • (resolvent U ((1 + t : ℝ) : ℂ)
        ((algebraMap ℂ (H →L[ℂ] H) ((1 + t : ℝ) : ℂ) - U) v)) = (t : ℂ) • v :=
      congrArg (fun T : H →L[ℂ] H => (t : ℂ) • T v) hmul
    rw [Algebra.algebraMap_eq_smul_one] at happ
    exact happ
  -- Step 3: Multiply by `(1 + t - w) ≠ 0`
  have hden_ne : ((1 + t : ℝ) : ℂ) - w ≠ 0 := mobius_denom_ne_zero ht hw
  have hscaled : (((1 + t : ℝ) : ℂ) - w) • (Q_op v - mobius t w • v) =
      ((2 + t : ℝ) : ℂ) • P (U v - w • v) := by
    have hmob : (((1 + t : ℝ) : ℂ) - w) * mobius t w = ((1 + t : ℝ) : ℂ) * w - 1 := by
      unfold mobius; exact mul_div_cancel₀ _ hden_ne
    have hPU : P (U v - w • v) = (((1 + t : ℝ) : ℂ) - w) • P v - (t : ℂ) • v := by
      have harg : U v - w • v = (((1 + t : ℝ) : ℂ) - w) • v - (((1 + t : ℝ) : ℂ) • v - U v) := by
        rw [sub_smul]; abel
      rw [harg, map_sub, map_smul, hP_inv]
    rw [hPU]
    have hQv : Q_op v = ((2 + t : ℝ) : ℂ) • P v - ((1 + t : ℝ) : ℂ) • v := rfl
    rw [hQv, smul_sub, smul_sub, smul_sub]
    have hP1 : (((1 + t : ℝ) : ℂ) - w) • (((2 + t : ℝ) : ℂ) • P v) =
        ((2 + t : ℝ) : ℂ) • ((((1 + t : ℝ) : ℂ) - w) • P v) := by
      rw [smul_smul, smul_smul, mul_comm]
    have hV1 : (((1 + t : ℝ) : ℂ) - w) • (((1 + t : ℝ) : ℂ) • v) =
        ((((1 + t : ℝ) : ℂ) - w) * ((1 + t : ℝ) : ℂ)) • v := smul_smul _ _ v
    have hV2 : (((1 + t : ℝ) : ℂ) - w) • (mobius t w • v) =
        (((1 + t : ℝ) : ℂ) * w - 1) • v := by rw [smul_smul, hmob]
    have hV3 : ((2 + t : ℝ) : ℂ) • ((t : ℂ) • v) = (((2 + t : ℝ) : ℂ) * (t : ℂ)) • v :=
      smul_smul _ _ v
    rw [hP1, hV1, hV2, hV3]
    have h2 : (((1 + t : ℝ) : ℂ) - w) * ((1 + t : ℝ) : ℂ) + (((1 + t : ℝ) : ℂ) * w - 1) =
        ((2 + t : ℝ) : ℂ) * (t : ℂ) := by push_cast; ring
    have h3 : ((((1 + t : ℝ) : ℂ) - w) * ((1 + t : ℝ) : ℂ)) • v +
        (((1 + t : ℝ) : ℂ) * w - 1) • v = (((2 + t : ℝ) : ℂ) * (t : ℂ)) • v := by
      rw [← add_smul, h2]
    rw [← h3]
    abel
  have hfinal : Q_op v - mobius t w • v =
      ((((1 + t : ℝ) : ℂ) - w)⁻¹ * ((2 + t : ℝ) : ℂ) * (s : ℂ)) •
        P (w • v - starRingEnd ℂ ζ • y) := by
    calc
      Q_op v - mobius t w • v
          = (((1 + t : ℝ) : ℂ) - w)⁻¹ • ((((1 + t : ℝ) : ℂ) - w) • (Q_op v - mobius t w • v)) := by
              rw [smul_smul (((1 + t : ℝ) : ℂ) - w)⁻¹ (((1 + t : ℝ) : ℂ) - w),
                inv_mul_cancel₀ hden_ne, one_smul]
      _ = (((1 + t : ℝ) : ℂ) - w)⁻¹ • (((2 + t : ℝ) : ℂ) • P (U v - w • v)) := by rw [hscaled]
      _ = ((((1 + t : ℝ) : ℂ) - w)⁻¹ * ((2 + t : ℝ) : ℂ) * (s : ℂ)) •
            P (w • v - starRingEnd ℂ ζ • y) := by
              rw [hUv, P.map_smul, smul_smul, smul_smul, mul_assoc]
  rw [hfinal]
  congr 1
  field_simp [hden_ne]

end ReflectedResolvent

section LpNormHelpers

/-- `ℓ^q` norm is bounded by `ℓ^2` norm for `2 ≤ q`. -/
private theorem lp_sum_rpow_le_l2 {ι : Type*} [Fintype ι] {q : ℝ} (hq : 2 ≤ q)
    (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (∑ j : ι, a j ^ q) ^ (1 / q) ≤ (∑ j : ι, a j ^ 2) ^ (1 / 2 : ℝ) := by
  have hq0 : 0 < q := by linarith
  set S : ℝ := (∑ j : ι, a j ^ 2) ^ (1 / 2 : ℝ)
  have hS_nn : 0 ≤ S := Real.rpow_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (a j)) _
  by_cases hS0 : S = 0
  · have ha0 : ∀ j : ι, a j = 0 := by
      intro j
      have hsum0 : ∑ k : ι, a k ^ 2 = 0 := by
        by_contra hne
        have hpos : 0 < ∑ k : ι, a k ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg (a k)) (Ne.symm hne)
        have : 0 < S := Real.rpow_pos_of_pos hpos _
        linarith
      have hsq0 : a j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (a k))).mp hsum0 j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hsq0
    have hq_zero : ∑ j : ι, a j ^ q = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [ha0 j, Real.zero_rpow hq0.ne']
    rw [hq_zero, Real.zero_rpow (by positivity), hS0]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hS_sq : S ^ 2 = ∑ j : ι, a j ^ 2 := by
      dsimp [S]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun j _ => sq_nonneg (a j))]
      norm_num
    have hdiv_le1 : ∀ j : ι, a j / S ≤ 1 := by
      intro j
      rw [div_le_one hS_pos]
      have hsq : a j ^ 2 ≤ S ^ 2 := by
        rw [hS_sq]
        exact Finset.single_le_sum (fun k _ => sq_nonneg (a k)) (Finset.mem_univ j)
      nlinarith [ha j]
    have hsum_le1 : ∑ j : ι, (a j / S) ^ q ≤ 1 := by
      calc
        ∑ j : ι, (a j / S) ^ q ≤ ∑ j : ι, (a j / S) ^ (2 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (ha j) hS_pos.le) (hdiv_le1 j) (by norm_num) hq
        _ = (∑ j : ι, a j ^ 2) / S ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
        _ = 1 := by rw [← hS_sq]; exact div_self (pow_ne_zero 2 hS_pos.ne')
    have hmul : ∑ j : ι, a j ^ q ≤ S ^ q := by
      have hrew : ∑ j : ι, (a j / S) ^ q = (∑ j : ι, a j ^ q) / S ^ q := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => Real.div_rpow (ha j) hS_pos.le q
      rw [hrew, div_le_one (Real.rpow_pos_of_pos hS_pos q)] at hsum_le1
      exact hsum_le1
    calc
      (∑ j : ι, a j ^ q) ^ (1 / q) ≤ (S ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (ha j) q) hmul (by positivity)
      _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]

/-- Finite-dimensional compactness: for a linear map `V : (ι → ℂ) →ₗ[ℂ] H` on a nonempty finite
type `ι` and `1 < p`, there exists an `ℓ^p`-unit maximizer `c` attaining `M` with
`∀ w, ‖V w‖ ≤ M * (∑ j, ‖w j‖^p)^(1/p)`. -/
private theorem exists_lp_extremizer {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : ℝ} (hp : 1 < p) (V : (ι → ℂ) →ₗ[ℂ] H) :
    ∃ (c : ι → ℂ), ∑ j : ι, ‖c j‖ ^ p = 1 ∧
      ∀ w : ι → ℂ, ‖V w‖ ≤ ‖V c‖ * (∑ j : ι, ‖w j‖ ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  let S : Set (ι → ℂ) := {w : ι → ℂ | ∑ j : ι, ‖w j‖ ^ p = 1}
  have hS_ne : S.Nonempty := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    refine ⟨fun j => if j = j₀ then (1 : ℂ) else 0, ?_⟩
    change ∑ j : ι, ‖if j = j₀ then (1 : ℂ) else 0‖ ^ p = 1
    have hterm : ∀ j : ι, ‖if j = j₀ then (1 : ℂ) else 0‖ ^ p = if j = j₀ then 1 else 0 := by
      intro j; split_ifs <;> simp [Real.zero_rpow hp0.ne']
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ j₀]
    simp
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun w : ι → ℂ => ∑ j : ι, ‖w j‖ ^ p) := by
      have hind : ∀ F : Finset ι, Continuous (fun w : ι → ℂ => ∑ j ∈ F, ‖w j‖ ^ p) := by
        intro F
        induction F using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | insert j F hj ih =>
          have heq : (fun w : ι → ℂ => ∑ k ∈ insert j F, ‖w k‖ ^ p) =
              (fun w : ι → ℂ => ‖w j‖ ^ p + ∑ k ∈ F, ‖w k‖ ^ p) := by
            ext w; exact Finset.sum_insert hj
          rw [heq]
          exact (((continuous_apply j).norm).rpow_const fun _ => Or.inr hp0.le).add ih
      exact hind Finset.univ
    exact isClosed_eq hcont continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℂ)]
    refine ⟨1, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hj_le : ‖w j‖ ^ p ≤ 1 := by
      have h1 := Finset.single_le_sum (fun k _ => Real.rpow_nonneg (norm_nonneg (w k)) p) (Finset.mem_univ j)
      exact h1.trans_eq hw
    by_contra hgt
    push Not at hgt
    have : (1 : ℝ) < ‖w j‖ ^ p := Real.one_lt_rpow hgt hp0
    linarith
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hV_cont : Continuous (fun w : ι → ℂ => ‖V w‖) :=
    (V.continuous_of_finiteDimensional).norm
  obtain ⟨c, hc_mem, hc_max⟩ := hS_compact.exists_isMaxOn hS_ne hV_cont.continuousOn
  refine ⟨c, hc_mem, fun w => ?_⟩
  by_cases hw0 : w = 0
  · subst hw0; simp [map_zero, norm_zero]; positivity
  · have hpos : 0 < ∑ j : ι, ‖w j‖ ^ p := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
      have hterm : 0 < ‖w j‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hj) p
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (fun k _ => Real.rpow_nonneg (norm_nonneg (w k)) p) (Finset.mem_univ j))
    set r : ℝ := (∑ j : ι, ‖w j‖ ^ p) ^ (1 / p)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hpos _
    let u : ι → ℂ := ((r⁻¹ : ℝ) : ℂ) • w
    have hu_mem : u ∈ S := by
      change ∑ j : ι, ‖((r⁻¹ : ℝ) : ℂ) * w j‖ ^ p = 1
      have hterm : ∀ j : ι, ‖((r⁻¹ : ℝ) : ℂ) * w j‖ ^ p = (r ^ p)⁻¹ * ‖w j‖ ^ p := by
        intro j
        rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          Real.mul_rpow (inv_nonneg.mpr hr_pos.le) (norm_nonneg _), Real.inv_rpow hr_pos.le]
      simp_rw [hterm, ← Finset.mul_sum]
      have hrp : r ^ p = ∑ j : ι, ‖w j‖ ^ p := by
        dsimp [r]; rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [hrp, inv_mul_cancel₀ hpos.ne']
    have hle : ‖V u‖ ≤ ‖V c‖ := hc_max hu_mem
    have hVu : ‖V u‖ = r⁻¹ * ‖V w‖ := by
      have hu_def : u = ((r⁻¹ : ℝ) : ℂ) • w := rfl
      rw [hu_def, V.map_smul ((r⁻¹ : ℝ) : ℂ) w, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    rw [hVu, inv_mul_le_iff₀ hr_pos] at hle
    linarith

end LpNormHelpers

section LocalAndGlobalSampling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

set_option maxHeartbeats 800000 in
/-- Section 3 local primal bound on a short arc of angular diameter `ℓ = Δ / (12 * (1 + K))`. -/
theorem resolvent_sampling_arc_primal {ι : Type*} [Fintype ι]
    {A : H →L[ℂ] H} {K γ s : ℝ} (hK1 : 1 < K) (hA : HasKreissBound A K)
    (hγ_lo : bVal K < γ) (hγ_hi : γ < 1) (hs : 0 < s)
    {θ : ι → Real.Angle} (hinj : Function.Injective θ)
    (hsep : ∀ i j : ι, i ≠ j → s ≤ angDist (θ i) (θ j))
    (harc : ∀ i j : ι, angDist (θ i) (θ j) ≤ (γ - bVal K) / (12 * (1 + K)))
    (y : ι → H) (hy : ∀ j, ‖y j‖ ≤ 1) (c : ι → ℂ) :
    let Δ := γ - bVal K
    let p := 2 / (1 + γ)
    ‖∑ j : ι, c j • ((s : ℂ) • resolvent A (((1 + s : ℝ) : ℂ) * unitVec (θ j)) (y j))‖ ≤
      (72 * π * K * (K + 1) / Δ) * (∑ j : ι, ‖c j‖ ^ p) ^ (1 / p) := by
  classical
  intro Δ p
  have hΔ_pos : 0 < Δ := sub_pos.mpr hγ_lo
  have hΔ_lt1 : Δ < 1 := by
    have hb0 := bVal_pos hK1; dsimp [Δ]; linarith
  have hγ_pos : 0 < γ := (bVal_pos hK1).trans hγ_lo
  have hp1 : 1 < p := by
    dsimp [p]; rw [one_lt_div (by linarith)]; linarith
  have hp2 : p < 2 := by
    dsimp [p]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hp0 : 0 < p := by linarith
  have hK0 : 0 < K := by linarith
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp [Finset.univ_eq_empty]; positivity
  -- Define `v_j` and linear map `V`
  let v : ι → H := fun j => (s : ℂ) • resolvent A (((1 + s : ℝ) : ℂ) * unitVec (θ j)) (y j)
  have hv_norm : ∀ j : ι, ‖v j‖ ≤ K := by
    intro j
    set z := ((1 + s : ℝ) : ℂ) * unitVec (θ j)
    have hz_norm : ‖z‖ = 1 + s := by
      dsimp [z]; rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_unitVec, mul_one]
    have hres := hA.norm_resolvent_le (by rw [hz_norm]; linarith)
    rw [hz_norm, show 1 + s - 1 = s by ring] at hres
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    calc
      s * ‖resolvent A z (y j)‖ ≤ s * (‖resolvent A z‖ * ‖y j‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hs.le
      _ ≤ s * (‖resolvent A z‖ * 1) := by gcongr; exact hy j
      _ = s * ‖resolvent A z‖ := by ring
      _ ≤ K := hres
  let V : (ι → ℂ) →ₗ[ℂ] H :=
    { toFun := fun w => ∑ j : ι, w j • v j
      map_add' := fun w₁ w₂ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  obtain ⟨c₀, hc₀_norm, hc₀_max⟩ := exists_lp_extremizer hp1 V
  set M : ℝ := ‖V c₀‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  suffices hM_bound : M ≤ 72 * π * K * (K + 1) / Δ by
    exact (hc₀_max c).trans (mul_le_mul_of_nonneg_right hM_bound
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _))
  -- Case split on `∃ j₀, 1 / 4 < ‖c₀ j₀‖ ^ p`
  let μ : ι → ℝ := fun j => ‖c₀ j‖ ^ p
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j => Real.rpow_nonneg (norm_nonneg _) p
  by_cases hheavy : ∃ j₀ : ι, 1 / 4 < μ j₀
  · obtain ⟨j₀, hj₀⟩ := hheavy
    -- Split `V c₀ = c₀ j₀ • v j₀ + V c_rest`
    let c_rest : ι → ℂ := fun j => if j = j₀ then 0 else c₀ j
    have hsplit : V c₀ = c₀ j₀ • v j₀ + V c_rest := by
      dsimp [V, c_rest]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      simp only [↓reduceIte, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    have hc0_le1 : ‖c₀ j₀‖ ≤ 1 := by
      have h1 : ‖c₀ j₀‖ ^ p ≤ 1 :=
        (Finset.single_le_sum (fun j _ => hμ_nn j) (Finset.mem_univ j₀)).trans_eq hc₀_norm
      by_contra hgt; push Not at hgt
      have : (1 : ℝ) < ‖c₀ j₀‖ ^ p := Real.one_lt_rpow hgt hp0
      linarith
    have hrest_sum : ∑ j : ι, ‖c_rest j‖ ^ p ≤ 3 / 4 := by
      have h1 : ∑ j : ι, ‖c_rest j‖ ^ p = ∑ j ∈ Finset.univ.erase j₀, μ j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have h0 : ‖c_rest j₀‖ ^ p = 0 := by simp [c_rest, Real.zero_rpow hp0.ne']
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun j hj => by simp [c_rest, μ, (Finset.mem_erase.mp hj).1]
      have h2 := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ j₀)
      linarith
    have hrest_pow : (∑ j : ι, ‖c_rest j‖ ^ p) ^ (1 / p) ≤ 7 / 8 := by
      have h1 : (∑ j : ι, ‖c_rest j‖ ^ p) ^ (1 / p) ≤ (3 / 4 : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          hrest_sum (by positivity)
      have h2 : (3 / 4 : ℝ) ^ (1 / p) ≤ (3 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (one_div_le_one_div_of_le hp0 hp2.le)
      have h3 : (3 / 4 : ℝ) ^ (1 / 2 : ℝ) ≤ 7 / 8 := by
        rw [← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt (3 / 4) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (3 / 4)]
      exact h1.trans (h2.trans h3)
    have hM_le : M ≤ K + (7 / 8 : ℝ) * M := by
      calc
        M = ‖c₀ j₀ • v j₀ + V c_rest‖ := by rw [← hsplit]
        _ ≤ ‖c₀ j₀ • v j₀‖ + ‖V c_rest‖ := norm_add_le _ _
        _ ≤ 1 * K + M * (7 / 8 : ℝ) := by
            refine add_le_add ?_ ?_
            · rw [norm_smul]
              exact mul_le_mul hc0_le1 (hv_norm j₀) (norm_nonneg _) zero_le_one
            · exact (hc₀_max c_rest).trans (mul_le_mul_of_nonneg_left hrest_pow hM_nn)
        _ = K + (7 / 8 : ℝ) * M := by ring
    have hM_8K : M ≤ 8 * K := by linarith
    have h8_le : 8 * K ≤ 72 * π * K * (K + 1) / Δ := by
      rw [le_div_iff₀ hΔ_pos]
      have hpi : 2 ≤ π := Real.two_le_pi
      have h1 : 8 * K * Δ ≤ 8 * K * 1 := mul_le_mul_of_nonneg_left hΔ_lt1.le (by positivity)
      have h2 : 8 * K ≤ 72 * π * K * (K + 1) := by
        have hpi1 : 1 ≤ π * (K + 1) := by nlinarith
        nlinarith
      linarith
    exact hM_8K.trans h8_le
  · -- Main case: `∀ j, μ j ≤ 1 / 4`. Apply Lemma 2 + Lemma 1 + reflected resolvent (6)!
    have hheavy' : ∀ j₀ : ι, μ j₀ ≤ 1 / 4 := fun j₀ => le_of_not_gt fun hlt => hheavy ⟨j₀, hlt⟩
    set ℓ : ℝ := Δ / (12 * (1 + K))
    have hℓ_lt : ℓ < 1 / 4 := by
      dsimp [ℓ]; rw [div_lt_iff₀ (by linarith)]; linarith
    obtain ⟨ζ, t, ht_ge, ht_le, hbal⟩ :=
      mobius_circle_balancing hinj hs hℓ_lt harc hsep hμ_nn hc₀_norm hheavy'
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht_le (by linarith)
    set ζc : ℂ := unitVec ζ
    have hζc_norm : ‖ζc‖ = 1 := norm_unitVec ζ
    let w : ι → ℂ := fun j => unitVec (θ j - ζ)
    have hw_norm : ∀ j, ‖w j‖ = 1 := fun j => norm_unitVec _
    have hζw : ∀ j, ζc * w j = unitVec (θ j) := fun j => by
      dsimp [ζc, w]; rw [← unitVec_add, add_sub_cancel]
    let lam : ι → ℂ := fun j => starRingEnd ℂ (mobius t (w j))
    have hlam_unit : ∀ j, ‖lam j‖ = 1 := fun j => by
      dsimp [lam]; rw [RCLike.norm_conj]; exact norm_mobius_eq_one ht_pos (hw_norm j)
    have hlam_bal : ∑ j : ι, ((‖c₀ j‖ ^ p : ℝ) : ℂ) * lam j = 0 := by
      have h := congrArg (starRingEnd ℂ) hbal
      simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero] at h
      exact h
    have hqlam : ∀ j, mobius t (w j) * lam j = 1 := fun j => by
      dsimp [lam]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mobius_eq_one ht_pos (hw_norm j)]
      norm_num
    -- Apply Lemma 1 (`balanced_perturbation_ineq`) to get `‖V (c₀ * lam)‖ ≤ √(1 - γ) * M`
    have hlem1 := balanced_perturbation_ineq hp1 hp2 hM_nn V hc₀_max hc₀_norm rfl hlam_unit hlam_bal
    have hγ_eq : 2 / p - 1 = γ := by dsimp [p]; field_simp; ring
    rw [hγ_eq] at hlem1
    have hVlam_sq : ‖V (fun j => c₀ j * lam j)‖ ^ 2 ≤ (1 - γ) * M ^ 2 := by
      nlinarith [sq_nonneg (γ * ‖V (fun j => c₀ j * starRingEnd ℂ (lam j))‖)]
    have hVlam : ‖V (fun j => c₀ j * lam j)‖ ≤ Real.sqrt (1 - γ) * M := by
      have hsq : ‖V (fun j => c₀ j * lam j)‖ ^ 2 ≤ (Real.sqrt (1 - γ) * M) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; exact hVlam_sq
      nlinarith [norm_nonneg (V (fun j => c₀ j * lam j)),
        mul_nonneg (Real.sqrt_nonneg (1 - γ)) hM_nn]
    -- Reflected resolvent bound (6)
    let U : H →L[ℂ] H := starRingEnd ℂ ζc • A
    let P : H →L[ℂ] H := (t : ℂ) • resolvent U ((1 + t : ℝ) : ℂ)
    let Q_op : H →L[ℂ] H := ((2 + t : ℝ) : ℂ) • P - ((1 + t : ℝ) : ℂ) • 1
    obtain ⟨hP_norm, _, hQ_norm⟩ := reflected_resolvent_bound hK1 hA hζc_norm ht_pos
    -- Error vector `E = Q_op (V (c₀ * lam)) - V c₀ = ∑ j, (c₀ j * lam j) • (Q_op (v j) - mobius t (w j) • v j)`
    have hE_eq : Q_op (V (fun j => c₀ j * lam j)) - V c₀ =
        ∑ j : ι, (c₀ j * lam j) • (Q_op (v j) - mobius t (w j) • v j) := by
      dsimp [V]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm_eq : (c₀ j * lam j) • (mobius t (w j) • v j) = c₀ j • v j := by
        rw [smul_smul, mul_assoc, mul_comm (lam j), hqlam j, mul_one]
      rw [map_smul, smul_sub, hterm_eq]
    -- Bound each error term using `mobius_resolvent_error_identity`
    have hE_norm : ‖Q_op (V (fun j => c₀ j * lam j)) - V c₀‖ ≤ 18 * π * K * (K + 1) := by
      rw [hE_eq]
      have hterm : ∀ j : ι,
          ‖(c₀ j * lam j) • (Q_op (v j) - mobius t (w j) • v j)‖ ≤
            3 * K * (K + 1) * (‖c₀ j‖ * (s / ‖((1 + t : ℝ) : ℂ) - w j‖)) := by
        intro j
        have hid := mobius_resolvent_error_identity hA hζc_norm hs ht_pos (hw_norm j) (y j)
        dsimp only at hid
        have hvj_eq : v j = (s : ℂ) • resolvent A (((1 + s : ℝ) : ℂ) * (ζc * w j)) (y j) := by
          dsimp [v]; rw [hζw j]
        rw [hvj_eq]
        change ‖(c₀ j * lam j) • (Q_op _ - mobius t (w j) • _)‖ ≤ _
        rw [hid, ← hvj_eq, norm_smul, norm_mul, hlam_unit j, mul_one, norm_smul, norm_mul,
          norm_div, Complex.norm_of_nonneg (by linarith : 0 ≤ 2 + t),
          Complex.norm_of_nonneg hs.le]
        have hP_app : ‖P (w j • v j - starRingEnd ℂ ζc • y j)‖ ≤ K * (K + 1) := by
          have hvec : ‖w j • v j - starRingEnd ℂ ζc • y j‖ ≤ K + 1 := by
            calc
              ‖w j • v j - starRingEnd ℂ ζc • y j‖
                  ≤ ‖w j • v j‖ + ‖starRingEnd ℂ ζc • y j‖ := norm_sub_le _ _
              _ = ‖v j‖ + ‖y j‖ := by
                  rw [norm_smul (w j) (v j), norm_smul (starRingEnd ℂ ζc) (y j),
                    hw_norm j, RCLike.norm_conj, hζc_norm, one_mul, one_mul]
              _ ≤ K + 1 := add_le_add (hv_norm j) (hy j)
          exact (P.le_opNorm _).trans (mul_le_mul hP_norm hvec (norm_nonneg _) hK0.le)
        have h2pt : 2 + t ≤ 3 := by linarith
        calc
          ‖c₀ j‖ * ((2 + t) / ‖((1 + t : ℝ) : ℂ) - w j‖ * s *
              ‖P (w j • v j - starRingEnd ℂ ζc • y j)‖)
              ≤ ‖c₀ j‖ * (3 / ‖((1 + t : ℝ) : ℂ) - w j‖ * s * (K * (K + 1))) := by
                gcongr
          _ = 3 * K * (K + 1) * (‖c₀ j‖ * (s / ‖((1 + t : ℝ) : ℂ) - w j‖)) := by ring
      -- Apply Hölder with `p` and `q = 2 / (1 - γ)`
      set q : ℝ := 2 / (1 - γ)
      have hq_ge2 : 2 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by linarith)]; linarith
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hp1, ?_⟩
        dsimp [p, q]
        field_simp [show 1 + γ ≠ 0 by linarith, show 1 - γ ≠ 0 by linarith]
        ring
      have hholder := Real.inner_le_Lp_mul_Lq Finset.univ (fun j => ‖c₀ j‖)
        (fun j => s / ‖((1 + t : ℝ) : ℂ) - w j‖) hpq
      have hc0_lp : (∑ j : ι, |‖c₀ j‖| ^ p) ^ (1 / p) = 1 := by
        simp_rw [abs_of_nonneg (norm_nonneg _), hc₀_norm, Real.one_rpow]
      have hlq_le : (∑ j : ι, |s / ‖((1 + t : ℝ) : ℂ) - w j‖| ^ q) ^ (1 / q) ≤ 6 * π := by
        simp_rw [abs_of_nonneg (div_nonneg hs.le (norm_nonneg _))]
        have h1 := lp_sum_rpow_le_l2 hq_ge2 (fun j => s / ‖((1 + t : ℝ) : ℂ) - w j‖)
          (fun j => div_nonneg hs.le (norm_nonneg _))
        have h2 := separated_l2_cauchy_sum hs ht_ge ζ hinj hsep
        have h3 : (∑ j : ι, (s / ‖((1 + t : ℝ) : ℂ) - w j‖) ^ 2) ^ (1 / 2 : ℝ) ≤
            (33 * π ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) h2 (by norm_num)
        have h4 : (33 * π ^ 2) ^ (1 / 2 : ℝ) ≤ 6 * π := by
          rw [← Real.sqrt_eq_rpow]
          have hsq : Real.sqrt (33 * π ^ 2) ^ 2 ≤ (6 * π) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg π]
          nlinarith [Real.sqrt_nonneg (33 * π ^ 2), pi_pos]
        exact h1.trans (h3.trans h4)
      calc
        ‖∑ j : ι, (c₀ j * lam j) • (Q_op (v j) - mobius t (w j) • v j)‖
            ≤ ∑ j : ι, ‖(c₀ j * lam j) • (Q_op (v j) - mobius t (w j) • v j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : ι, 3 * K * (K + 1) * (‖c₀ j‖ * (s / ‖((1 + t : ℝ) : ℂ) - w j‖)) :=
              Finset.sum_le_sum fun j _ => hterm j
        _ = 3 * K * (K + 1) * ∑ j : ι, ‖c₀ j‖ * (s / ‖((1 + t : ℝ) : ℂ) - w j‖) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * K * (K + 1) * (1 * (6 * π)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc
                ∑ j : ι, ‖c₀ j‖ * (s / ‖((1 + t : ℝ) : ℂ) - w j‖)
                    ≤ (∑ j : ι, |‖c₀ j‖| ^ p) ^ (1 / p) *
                        (∑ j : ι, |s / ‖((1 + t : ℝ) : ℂ) - w j‖| ^ q) ^ (1 / q) := hholder
                _ = 1 * (∑ j : ι, |s / ‖((1 + t : ℝ) : ℂ) - w j‖| ^ q) ^ (1 / q) := by rw [hc0_lp]
                _ ≤ 1 * (6 * π) := mul_le_mul_of_nonneg_left hlq_le zero_le_one
        _ = 18 * π * K * (K + 1) := by ring
    -- Multiplier check: `(DVal K + (1 + K) * t) * √(1 - γ) ≤ 1 - Δ / 4`
    have hmult : (DVal K + (1 + K) * t) * Real.sqrt (1 - γ) ≤ 1 - Δ / 4 := by
      have hD_gt1 : 1 < DVal K := DVal_gt_one hK1
      have hD_sq : DVal K ^ 2 * (1 - γ) = 1 - DVal K ^ 2 * Δ := by
        have h1 : 1 - γ = (1 - bVal K) - Δ := by dsimp [Δ]; ring
        rw [h1, one_sub_bVal K]
        have hD_ne : DVal K ≠ 0 := (DVal_pos hK1.le).ne'
        field_simp [hD_ne]
      have hD_sqrt : DVal K * Real.sqrt (1 - γ) ≤ 1 - Δ / 2 := by
        have h1 : (DVal K * Real.sqrt (1 - γ)) ^ 2 = 1 - DVal K ^ 2 * Δ := by
          rw [mul_pow, Real.sq_sqrt (by linarith), hD_sq]
        have h2 : 1 - DVal K ^ 2 * Δ ≤ (1 - Δ / 2) ^ 2 := by
          have hD2_ge1 : 1 ≤ DVal K ^ 2 := by nlinarith
          nlinarith [sq_nonneg Δ]
        have h1m : 0 ≤ 1 - Δ / 2 := by linarith
        nlinarith [mul_nonneg (DVal_pos hK1.le).le (Real.sqrt_nonneg (1 - γ))]
      have ht_term : (1 + K) * t * Real.sqrt (1 - γ) ≤ Δ / 4 := by
        have hsqrt_le1 : Real.sqrt (1 - γ) ≤ 1 := by
          rw [Real.sqrt_le_one]; linarith
        have h1 : (1 + K) * t ≤ Δ / 4 := by
          calc
            (1 + K) * t ≤ (1 + K) * (3 * ℓ) := mul_le_mul_of_nonneg_left ht_le (by linarith)
            _ = Δ / 4 := by dsimp [ℓ]; field_simp [show 1 + K ≠ 0 by linarith]; ring
        calc
          (1 + K) * t * Real.sqrt (1 - γ) ≤ (1 + K) * t * 1 :=
            mul_le_mul_of_nonneg_left hsqrt_le1 (by positivity)
          _ = (1 + K) * t := mul_one _
          _ ≤ Δ / 4 := h1
      linarith
    -- Triangle inequality: `M = ‖V c₀‖ ≤ ‖Q_op (V (c₀ * lam))‖ + ‖E‖`
    have hM_tri : M ≤ (1 - Δ / 4) * M + 18 * π * K * (K + 1) := by
      have hsub : V c₀ = Q_op (V (fun j => c₀ j * lam j)) -
          (Q_op (V (fun j => c₀ j * lam j)) - V c₀) := by abel
      have h1 : M ≤ ‖Q_op (V (fun j => c₀ j * lam j))‖ +
          ‖Q_op (V (fun j => c₀ j * lam j)) - V c₀‖ := by
        calc
          M = ‖Q_op (V (fun j => c₀ j * lam j)) - (Q_op (V (fun j => c₀ j * lam j)) - V c₀)‖ := by
                dsimp [M]; rw [← hsub]
          _ ≤ ‖Q_op (V (fun j => c₀ j * lam j))‖ +
              ‖Q_op (V (fun j => c₀ j * lam j)) - V c₀‖ := norm_sub_le _ _
      have h2 : ‖Q_op (V (fun j => c₀ j * lam j))‖ ≤ (1 - Δ / 4) * M := by
        calc
          ‖Q_op (V (fun j => c₀ j * lam j))‖
              ≤ ‖Q_op‖ * ‖V (fun j => c₀ j * lam j)‖ := Q_op.le_opNorm _
          _ ≤ (DVal K + (1 + K) * t) * (Real.sqrt (1 - γ) * M) :=
                mul_le_mul hQ_norm hVlam (norm_nonneg _)
                  (add_nonneg (DVal_pos hK1.le).le (by positivity))
          _ = ((DVal K + (1 + K) * t) * Real.sqrt (1 - γ)) * M := by ring
          _ ≤ (1 - Δ / 4) * M := mul_le_mul_of_nonneg_right hmult hM_nn
      linarith
    rw [le_div_iff₀ hΔ_pos]
    have hMΔ : (Δ / 4) * M ≤ 18 * π * K * (K + 1) := by
      have h1 : (1 - Δ / 4) * M = M - (Δ / 4) * M := by ring
      linarith [hM_tri, h1]
    linarith [hMΔ]

/-- Dualized local arc bound: for `A : H →L[ℂ] H` on a complete Hilbert space `H` with
`HasKreissBound A K`, on an arc of angular diameter `≤ Δ / (12 * (1 + K))`,
`(∑ j, ‖s R_A((1 + s) u_j) x‖ ^ q) ^ (1 / q) ≤ (72 * π * K * (K + 1) / Δ) * ‖x‖`. -/
theorem resolvent_sampling_arc [CompleteSpace H] {ι : Type*} [Fintype ι]
    {A : H →L[ℂ] H} {K γ s : ℝ} (hK1 : 1 < K) (hA : HasKreissBound A K)
    (hγ_lo : bVal K < γ) (hγ_hi : γ < 1) (hs : 0 < s)
    {θ : ι → Real.Angle} (hinj : Function.Injective θ)
    (hsep : ∀ i j : ι, i ≠ j → s ≤ angDist (θ i) (θ j))
    (harc : ∀ i j : ι, angDist (θ i) (θ j) ≤ (γ - bVal K) / (12 * (1 + K)))
    (x : H) :
    let Δ := γ - bVal K
    let q := 2 / (1 - γ)
    (∑ j : ι, ‖(s : ℂ) • resolvent A (((1 + s : ℝ) : ℂ) * unitVec (θ j)) x‖ ^ q) ^ (1 / q) ≤
      (72 * π * K * (K + 1) / Δ) * ‖x‖ := by
  classical
  intro Δ q
  have hΔ_pos : 0 < Δ := sub_pos.mpr hγ_lo
  have hγ_pos : 0 < γ := (bVal_pos hK1).trans hγ_lo
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_gt2 : 2 < q := by dsimp [q]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hp_def : 2 / (1 + γ) = q / (q - 1) := by
    have hq1 : q - 1 = (1 + γ) / (1 - γ) := by
      dsimp [q]; field_simp [show 1 - γ ≠ 0 by linarith]; ring
    rw [hq1]; dsimp [q]
    field_simp [show 1 - γ ≠ 0 by linarith, show 1 + γ ≠ 0 by linarith]
  set p := 2 / (1 + γ)
  have hp0 : 0 < p := by dsimp [p]; positivity
  let B : ι → (H →L[ℂ] H) := fun j => (s : ℂ) • resolvent A (((1 + s : ℝ) : ℂ) * unitVec (θ j))
  set S : ℝ := ∑ j : ι, ‖B j x‖ ^ q
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) q
  change S ^ (1 / q) ≤ (72 * π * K * (K + 1) / Δ) * ‖x‖
  by_cases hS0 : S = 0
  · rw [hS0, Real.zero_rpow (by positivity)]; positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    -- Apply `resolvent_sampling_arc_primal` to `adjoint A` and negated angles `fun j => -θ j`
    have hAadj : HasKreissBound (ContinuousLinearMap.adjoint A) K := hA.adjoint
    have hneg_inj : Function.Injective (fun j => -θ j) := fun i j h => hinj (neg_inj.mp h)
    have hneg_sep : ∀ i j : ι, i ≠ j → s ≤ angDist (-θ i) (-θ j) := by
      intro i j hij
      have : angDist (-θ i) (-θ j) = angDist (θ i) (θ j) := by
        unfold angDist; rw [show -θ i - -θ j = -(θ i - θ j) by abel, Real.Angle.abs_toReal_neg]
      rw [this]; exact hsep i j hij
    have hneg_arc : ∀ i j : ι, angDist (-θ i) (-θ j) ≤ Δ / (12 * (1 + K)) := by
      intro i j
      have : angDist (-θ i) (-θ j) = angDist (θ i) (θ j) := by
        unfold angDist; rw [show -θ i - -θ j = -(θ i - θ j) by abel, Real.Angle.abs_toReal_neg]
      rw [this]; exact harc i j
    -- Explicit maximizing `y_j = B_j x / ‖B_j x‖` and `c_j = ‖B_j x‖^(q - 1)`
    let y : ι → H := fun j => if ‖B j x‖ = 0 then 0 else ((‖B j x‖⁻¹ : ℝ) : ℂ) • B j x
    have hy_norm : ∀ j, ‖y j‖ ≤ 1 := by
      intro j; dsimp [y]; split_ifs with h0
      · simp
      · have hpos : 0 < ‖B j x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    let c : ι → ℂ := fun j => ((‖B j x‖ ^ (q - 1) : ℝ) : ℂ)
    -- Check `B_j† = s • resolvent (adjoint A) ((1 + s) * unitVec (-θ j))`
    have hBadj : ∀ j : ι, ContinuousLinearMap.adjoint (B j) =
        (s : ℂ) • resolvent (ContinuousLinearMap.adjoint A) (((1 + s : ℝ) : ℂ) * unitVec (-θ j)) := by
      intro j
      set z : ℂ := ((1 + s : ℝ) : ℂ) * unitVec (-θ j)
      have hzc : starRingEnd ℂ z = ((1 + s : ℝ) : ℂ) * unitVec (θ j) := by
        dsimp [z]; rw [map_mul, Complex.conj_ofReal, unitVec_conj, neg_neg]
      have hmem : starRingEnd ℂ z ∈ resolventSet ℂ A := by
        rw [hzc]
        exact hA.mem_resolventSet (by
          rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_unitVec, mul_one]; linarith)
      have hradj := (resolvent_adjoint hmem).2
      have hB_def : B j = (s : ℂ) • resolvent A (((1 + s : ℝ) : ℂ) * unitVec (θ j)) := rfl
      rw [hB_def, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal, ← hzc, ← hradj]
    -- Inner product identity: `S = Re ⟪∑ c_j B_j† y_j, x⟫`
    have hS_inner : (S : ℂ) = ⟪∑ j : ι, c j • ContinuousLinearMap.adjoint (B j) (y j), x⟫_ℂ := by
      rw [sum_inner]
      dsimp [S]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
      have hcj : starRingEnd ℂ (c j) = ((‖B j x‖ ^ (q - 1) : ℝ) : ℂ) := by
        dsimp [c]; exact Complex.conj_ofReal _
      rw [hcj]
      by_cases h0 : ‖B j x‖ = 0
      · have hy0 : y j = 0 := by dsimp [y]; rw [ite_eq_left h0]
        rw [hy0, inner_zero_left, mul_zero, h0, Real.zero_rpow hq_pos.ne', Complex.ofReal_zero]
      · have hpos : 0 < ‖B j x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hyj : y j = ((‖B j x‖⁻¹ : ℝ) : ℂ) • B j x := by
          change (if ‖B j x‖ = 0 then (0 : H) else ((‖B j x‖⁻¹ : ℝ) : ℂ) • B j x) = _
          rw [ite_eq_right h0]
        rw [hyj, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
        have h1 : ‖B j x‖ ^ (q - 1) * (‖B j x‖⁻¹ * ‖B j x‖ ^ 2) = ‖B j x‖ ^ q := by
          have h2 : ‖B j x‖⁻¹ * ‖B j x‖ ^ 2 = ‖B j x‖ ^ (1 : ℝ) := by
            rw [Real.rpow_one, sq]; field_simp [hpos.ne']
          rw [h2, ← Real.rpow_add hpos, sub_add_cancel]
        rw [← h1]; push_cast; rfl
    have hprimal := resolvent_sampling_arc_primal hK1 hAadj hγ_lo hγ_hi hs hneg_inj hneg_sep
      hneg_arc y hy_norm c
    have hsum_eq : ∑ j : ι, c j • ContinuousLinearMap.adjoint (B j) (y j) =
        ∑ j : ι, c j • ((s : ℂ) • resolvent (ContinuousLinearMap.adjoint A)
          (((1 + s : ℝ) : ℂ) * unitVec (-θ j)) (y j)) := by
      refine Finset.sum_congr rfl fun j _ => by rw [hBadj j]; rfl
    have hc_lp : (∑ j : ι, ‖c j‖ ^ p) ^ (1 / p) = S ^ (1 / p) := by
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [c]
      rw [Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      rw [hp_def]; field_simp [show q - 1 ≠ 0 by linarith]
    have hS_le : S ≤ (72 * π * K * (K + 1) / Δ) * S ^ (1 / p) * ‖x‖ := by
      calc
        S = ‖(S : ℂ)‖ := (Complex.norm_of_nonneg hS_nn).symm
        _ = ‖⟪∑ j : ι, c j • ContinuousLinearMap.adjoint (B j) (y j), x⟫_ℂ‖ := by rw [hS_inner]
        _ ≤ ‖∑ j : ι, c j • ContinuousLinearMap.adjoint (B j) (y j)‖ * ‖x‖ :=
              norm_inner_le_norm _ _
        _ ≤ ((72 * π * K * (K + 1) / Δ) * (∑ j : ι, ‖c j‖ ^ p) ^ (1 / p)) * ‖x‖ := by
              rw [hsum_eq]
              exact mul_le_mul_of_nonneg_right hprimal (norm_nonneg x)
        _ = (72 * π * K * (K + 1) / Δ) * S ^ (1 / p) * ‖x‖ := by rw [hc_lp]
    have h1q : S ^ (1 / q) * S ^ (1 / p) = S := by
      rw [← Real.rpow_add hS_pos]
      have hexp : 1 / q + 1 / p = 1 := by
        dsimp [q, p]; field_simp; ring
      rw [hexp, Real.rpow_one]
    have hSp_pos : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hS_pos _
    conv_lhs at hS_le => rw [← h1q]
    nlinarith

/-- Explicit constant for Proposition 3 (independent of `γ`, `s`, `A`, `H`, `x`). -/
def C_prop3 (K : ℝ) : ℝ := 1800 * π ^ 2 * K * (K + 1) ^ 2

theorem C_prop3_pos {K : ℝ} (hK : 1 < K) : 0 < C_prop3 K := by
  unfold C_prop3; positivity

/-- **Proposition 3 (Section 3, equation (5)) — Global Resolvent `ℓ^q` Sampling Bound:**
For every `K > 1`, `bVal K < γ < 1`, `Δ = γ - bVal K`, `q = 2 / (1 - γ)`, `0 < s ≤ 1`,
any finite `s`-separated family `θ : ι → Real.Angle` (injective), any Hilbert space operator
`A : H →L[ℂ] H` with `HasKreissBound A K`, and any `x : H`:
`(∑ j, ‖s • R_A((1 + s) u_j) x‖ ^ q) ^ (1 / q) ≤ C_prop3 K * Δ ^ (-1 - 1 / q) * ‖x‖`. -/
theorem resolvent_sampling_bound [CompleteSpace H] {ι : Type*} [Fintype ι]
    {A : H →L[ℂ] H} {K γ s : ℝ} (hK1 : 1 < K) (hA : HasKreissBound A K)
    (hγ_lo : bVal K < γ) (hγ_hi : γ < 1) (hs : 0 < s)
    {θ : ι → Real.Angle} (hinj : Function.Injective θ)
    (hsep : ∀ i j : ι, i ≠ j → s ≤ angDist (θ i) (θ j)) (x : H) :
    let Δ := γ - bVal K
    let q := 2 / (1 - γ)
    (∑ j : ι, ‖(s : ℂ) • resolvent A (((1 + s : ℝ) : ℂ) * unitVec (θ j)) x‖ ^ q) ^ (1 / q) ≤
      C_prop3 K * Δ ^ (-1 - 1 / q) * ‖x‖ := by
  classical
  intro Δ q
  have hΔ_pos : 0 < Δ := sub_pos.mpr hγ_lo
  have hΔ_lt1 : Δ < 1 := by have := bVal_pos hK1; dsimp [Δ]; linarith
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_gt2 : 2 < q := by dsimp [q]; rw [lt_div_iff₀ (by linarith)]; linarith [bVal_pos hK1]
  set ℓ : ℝ := Δ / (12 * (1 + K))
  have hℓ_pos : 0 < ℓ := by dsimp [ℓ]; positivity
  set M_arcs : ℕ := Nat.floor (2 * π / ℓ) + 1
  have hM_pos : 0 < M_arcs := Nat.succ_pos _
  have hM_r_pos : (0 : ℝ) < M_arcs := by exact_mod_cast hM_pos
  have hstep_le : 2 * π / (M_arcs : ℝ) ≤ ℓ := by
    rw [div_le_iff₀ hM_r_pos]
    have hlt : 2 * π / ℓ < (M_arcs : ℝ) := by
      dsimp [M_arcs]; push_cast; exact Nat.lt_floor_add_one (2 * π / ℓ)
    rw [div_lt_iff₀ hℓ_pos] at hlt
    linarith
  -- Partition `ι` into `M_arcs` buckets according to `⌊toIco (θ j) / (2π / M_arcs)⌋`
  set L_arc : ℝ := 2 * π / (M_arcs : ℝ)
  have hL_pos : 0 < L_arc := div_pos (mul_pos two_pos pi_pos) hM_r_pos
  have hML : (M_arcs : ℝ) * L_arc = 2 * π := mul_div_cancel₀ (2 * π) hM_r_pos.ne'
  let bucket : ι → Fin M_arcs := fun j =>
    ⟨Nat.floor (toIco (θ j) / L_arc),
      (Nat.floor_lt (div_nonneg (toIco_nonneg _) hL_pos.le)).mpr
        (by rw [div_lt_iff₀ hL_pos, hML]; exact toIco_lt_two_pi (θ j))⟩
  let f : ι → ℝ := fun j =>
    ‖(s : ℂ) • resolvent A (((1 + s : ℝ) : ℂ) * unitVec (θ j)) x‖ ^ q
  -- On each bucket `m : Fin M_arcs`, `∑_{bucket j = m} f j ≤ ((72 π K (K+1) / Δ) ‖x‖) ^ q`
  have hbucket_bound : ∀ m : Fin M_arcs,
      ∑ j ∈ Finset.univ.filter (fun j : ι => bucket j = m), f j ≤
        ((72 * π * K * (K + 1) / Δ) * ‖x‖) ^ q := by
    intro m
    let Sm := Finset.univ.filter (fun j : ι => bucket j = m)
    have hSm_eq : ∑ j ∈ Sm, f j = ∑ j : {j // j ∈ Sm}, f j.val :=
      (Finset.sum_coe_sort Sm f).symm
    rw [hSm_eq]
    have hsub_inj : Function.Injective (fun j : {j // j ∈ Sm} => θ j.val) :=
      fun a b h => Subtype.ext (hinj h)
    have hsub_sep : ∀ a b : {j // j ∈ Sm}, a ≠ b → s ≤ angDist (θ a.val) (θ b.val) :=
      fun a b h => hsep a.val b.val (fun heq => h (Subtype.ext heq))
    have hsub_arc : ∀ a b : {j // j ∈ Sm}, angDist (θ a.val) (θ b.val) ≤ ℓ := by
      intro a b
      have ha_b : bucket a.val = m := (Finset.mem_filter.mp a.property).2
      have hb_b : bucket b.val = m := (Finset.mem_filter.mp b.property).2
      have ha_lo : (m.val : ℝ) * L_arc ≤ toIco (θ a.val) := by
        have := (le_div_iff₀ hL_pos).mp (Nat.floor_le (div_nonneg (toIco_nonneg (θ a.val)) hL_pos.le))
        have heq : Nat.floor (toIco (θ a.val) / L_arc) = m.val := congrArg Fin.val ha_b
        rwa [heq] at this
      have ha_hi : toIco (θ a.val) < ((m.val : ℝ) + 1) * L_arc := by
        have := (div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one (toIco (θ a.val) / L_arc))
        have heq : Nat.floor (toIco (θ a.val) / L_arc) = m.val := congrArg Fin.val ha_b
        rwa [heq] at this
      have hb_lo : (m.val : ℝ) * L_arc ≤ toIco (θ b.val) := by
        have := (le_div_iff₀ hL_pos).mp (Nat.floor_le (div_nonneg (toIco_nonneg (θ b.val)) hL_pos.le))
        have heq : Nat.floor (toIco (θ b.val) / L_arc) = m.val := congrArg Fin.val hb_b
        rwa [heq] at this
      have hb_hi : toIco (θ b.val) < ((m.val : ℝ) + 1) * L_arc := by
        have := (div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one (toIco (θ b.val) / L_arc))
        have heq : Nat.floor (toIco (θ b.val) / L_arc) = m.val := congrArg Fin.val hb_b
        rwa [heq] at this
      have hdiff : |toIco (θ a.val) - toIco (θ b.val)| ≤ L_arc :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc
        angDist (θ a.val) (θ b.val)
            = angDist (toIco (θ a.val) : Real.Angle) (toIco (θ b.val) : Real.Angle) := by
              rw [coe_toIco, coe_toIco]
        _ ≤ |toIco (θ a.val) - toIco (θ b.val)| := angDist_coe_le_abs _ _
        _ ≤ L_arc := hdiff
        _ ≤ ℓ := hstep_le
    have harc_res := resolvent_sampling_arc hK1 hA hγ_lo hγ_hi hs hsub_inj hsub_sep hsub_arc x
    dsimp only at harc_res
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) q) _)
      harc_res hq_pos.le
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) q),
      one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow
    exact hpow
  -- Sum over all `M_arcs` buckets
  have hsum_total : ∑ j : ι, f j ≤ (M_arcs : ℝ) * ((72 * π * K * (K + 1) / Δ) * ‖x‖) ^ q := by
    have hpart : ∑ j : ι, f j =
        ∑ m : Fin M_arcs, ∑ j ∈ Finset.univ.filter (fun j : ι => bucket j = m), f j := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := bucket) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    calc
      ∑ m : Fin M_arcs, ∑ j ∈ Finset.univ.filter (fun j : ι => bucket j = m), f j
          ≤ ∑ _m : Fin M_arcs, ((72 * π * K * (K + 1) / Δ) * ‖x‖) ^ q :=
            Finset.sum_le_sum fun m _ => hbucket_bound m
      _ = (M_arcs : ℝ) * ((72 * π * K * (K + 1) / Δ) * ‖x‖) ^ q := by simp
  -- Bound `M_arcs ≤ 25 * π * (1 + K) / Δ`
  have hM_le : (M_arcs : ℝ) ≤ 25 * π * (1 + K) / Δ := by
    have hfl : (Nat.floor (2 * π / ℓ) : ℝ) ≤ 2 * π / ℓ := Nat.floor_le (by positivity)
    have h2pi : 2 * π / ℓ = 24 * π * (1 + K) / Δ := by
      dsimp [ℓ]; field_simp [hΔ_pos.ne', show 1 + K ≠ 0 by linarith]; ring
    dsimp [M_arcs]
    push_cast
    rw [h2pi] at hfl ⊢
    have h1 : 1 ≤ π * (1 + K) / Δ := by
      rw [one_le_div hΔ_pos]
      have := Real.two_le_pi
      nlinarith
    have hsplit25 : 25 * π * (1 + K) / Δ = 24 * π * (1 + K) / Δ + π * (1 + K) / Δ := by ring
    linarith
  have hM_rpow : (M_arcs : ℝ) ^ (1 / q) ≤ 25 * π * (1 + K) * Δ ^ (-(1 / q)) := by
    have h1 : (M_arcs : ℝ) ^ (1 / q) ≤ (25 * π * (1 + K) / Δ) ^ (1 / q) :=
      Real.rpow_le_rpow hM_r_pos.le hM_le (by positivity)
    rw [Real.div_rpow (by positivity) hΔ_pos.le] at h1
    have hbase_ge1 : 1 ≤ 25 * π * (1 + K) := by nlinarith [Real.two_le_pi]
    have h1q_le1 : 1 / q ≤ 1 := by rw [div_le_one hq_pos]; linarith
    have h2 : (25 * π * (1 + K)) ^ (1 / q) ≤ 25 * π * (1 + K) :=
      (Real.rpow_le_rpow_of_exponent_le hbase_ge1 h1q_le1).trans_eq (Real.rpow_one _)
    have h3 : (Δ ^ (1 / q))⁻¹ = Δ ^ (-(1 / q)) := (Real.rpow_neg hΔ_pos.le (1 / q)).symm
    calc
      (M_arcs : ℝ) ^ (1 / q) ≤ (25 * π * (1 + K)) ^ (1 / q) / Δ ^ (1 / q) := h1
      _ = (25 * π * (1 + K)) ^ (1 / q) * Δ ^ (-(1 / q)) := by rw [div_eq_mul_inv, h3]
      _ ≤ 25 * π * (1 + K) * Δ ^ (-(1 / q)) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hΔ_pos.le _)
  -- Take `1 / q` root of `hsum_total`
  have hroot := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)
    hsum_total (by positivity : 0 ≤ 1 / q)
  rw [Real.mul_rpow hM_r_pos.le (Real.rpow_nonneg (by positivity) q),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hroot
  have hΔ_exp : Δ ^ (-(1 / q)) * Δ⁻¹ = Δ ^ (-1 - 1 / q) := by
    rw [← Real.rpow_neg_one Δ, ← Real.rpow_add hΔ_pos]
    congr 1; ring
  calc
    (∑ j : ι, f j) ^ (1 / q)
        ≤ (M_arcs : ℝ) ^ (1 / q) * ((72 * π * K * (K + 1) / Δ) * ‖x‖) := hroot
    _ ≤ (25 * π * (1 + K) * Δ ^ (-(1 / q))) * ((72 * π * K * (K + 1) / Δ) * ‖x‖) :=
          mul_le_mul_of_nonneg_right hM_rpow (by positivity)
    _ = C_prop3 K * (Δ ^ (-(1 / q)) * Δ⁻¹) * ‖x‖ := by
          unfold C_prop3; rw [div_eq_mul_inv]; ring
    _ = C_prop3 K * Δ ^ (-1 - 1 / q) * ‖x‖ := by rw [hΔ_exp]

end LocalAndGlobalSampling

end ExactKreiss
