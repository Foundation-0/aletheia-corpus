import Ising.PaperII.Cubic.ProductFormula.Placement

/-!
# The coefficientwise product identity `𝒢₃ = B₀ ∏_{m ≥ 0} T_m` (stage AE)

`manuscript/cubic_ising_ams.tex`, definitions tex 999-1023 and the formal part of Theorem 5.3
(`bulk:product`, tex 1025-1072).

* `cubAE_B0_eq`: `B₀ = exp f̂_1`; `cubAE_T_eq`: `T_m = exp (f̂_{2L} - f̂_L)`, `L = 2^m`
  (`log T_m` is the difference of two accelerated combinations, `cubAE_fhat_double_sub`).
* `cubAE_G3M_eq`: the partial products telescope, `𝒢_{3,M} = exp f̂_{2^M}`.
* `cubAE_T_sub_one`: `T_m - 1 = O_tot(t^{2^{m+1}+2})` (eq. `bulk:factor-order`).
* `cubAE_G3M_sub_G3`: `𝒢_{3,M} - 𝒢₃ = O_tot(t^{2^{M+1}+2})`, hence every coefficient of the
  partial products is eventually that of `𝒢₃` (`cubAE_coeff_G3M`), and the partial products
  converge to `𝒢₃` coefficientwise.
* `cubAE_hasProd`: in the product topology of `ℚ[[t₁, t₂, t₃]]` the family `(T_m)` is
  multipliable and `𝒢₃ = B₀ ∏'_{m ≥ 0} T_m` (eq. `bulk:formal-product`).
* `cubAE_G3_rename`: `G₃(z) = 𝒢₃(z, z, z)` (tex 1022-1023).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-! ### Logarithms of the products of cube polynomials -/

/-- A product of powers of cube polynomials has constant term `1`. -/
theorem cubAE_constantCoeff_Pser_pow (L n : ℕ) :
    MvPowerSeries.constantCoeff (cubAE_Pser L ^ n) = 1 := by
  rw [map_pow, cubAE_constantCoeff_Pser, one_pow]

/-- The inverse of a series with constant term `1` has constant term `1`. -/
theorem cubAE_constantCoeff_inv {P : MvPowerSeries (Fin 3) ℚ}
    (hP : MvPowerSeries.constantCoeff P = 1) : MvPowerSeries.constantCoeff P⁻¹ = 1 := by
  rw [MvPowerSeries.constantCoeff_inv, hP, inv_one]

/-- `log P^□_L^n = n log P^□_L`. -/
theorem cubAE_log_Pser_pow (L n : ℕ) :
    cubAE_log (cubAE_Pser L ^ n) = (n : ℚ) • cubAE_logP L :=
  cubAE_log_pow (cubAE_constantCoeff_Pser L) n

/-- The logarithm of a quotient `P Q⁻¹` of series with constant term `1`. -/
theorem cubAE_log_mul_inv {P Q : MvPowerSeries (Fin 3) ℚ}
    (hP : MvPowerSeries.constantCoeff P = 1) (hQ : MvPowerSeries.constantCoeff Q = 1) :
    cubAE_log (P * Q⁻¹) = cubAE_log P - cubAE_log Q := by
  rw [cubAE_log_mul hP (cubAE_constantCoeff_inv hQ), cubAE_log_inv hQ, sub_eq_add_neg]

/-- `log` of the argument of `B₀`:
`log (P^□_8 (P^□_2)^{14} / ((P^□_4)^7 (P^□_1)^8)) = log P^□_8 + 14 log P^□_2 - 7 log P^□_4 -
8 log P^□_1`. -/
theorem cubAE_log_B0_arg :
    cubAE_log (cubAE_Pser 8 * cubAE_Pser 2 ^ 14 * (cubAE_Pser 4 ^ 7 * cubAE_Pser 1 ^ 8)⁻¹) =
      cubAE_logP 8 + (14 : ℚ) • cubAE_logP 2 - ((7 : ℚ) • cubAE_logP 4 +
        (8 : ℚ) • cubAE_logP 1) := by
  have h1 := cubAE_constantCoeff_Pser
  have h2 := cubAE_constantCoeff_Pser_pow
  rw [cubAE_log_mul_inv (by rw [map_mul, h1, h2, one_mul]) (by rw [map_mul, h2, h2, one_mul]),
    cubAE_log_mul (h1 8) (h2 2 14), cubAE_log_mul (h2 4 7) (h2 1 8), cubAE_log_Pser_pow,
    cubAE_log_Pser_pow, cubAE_log_Pser_pow]
  rfl

/-- `log` of the argument of `T_m`: with `L = 2^m`,
`log ((P^□_L)^{64} (P^□_{4L})^{70} P^□_{16L} / ((P^□_{2L})^{120} (P^□_{8L})^{15})) =
64 log P^□_L + 70 log P^□_{4L} + log P^□_{16L} - 120 log P^□_{2L} - 15 log P^□_{8L}`. -/
theorem cubAE_log_T_arg (L : ℕ) :
    cubAE_log (cubAE_Pser L ^ 64 * cubAE_Pser (4 * L) ^ 70 * cubAE_Pser (16 * L) *
      (cubAE_Pser (2 * L) ^ 120 * cubAE_Pser (8 * L) ^ 15)⁻¹) =
      (64 : ℚ) • cubAE_logP L + (70 : ℚ) • cubAE_logP (4 * L) + cubAE_logP (16 * L) -
        ((120 : ℚ) • cubAE_logP (2 * L) + (15 : ℚ) • cubAE_logP (8 * L)) := by
  have h1 := cubAE_constantCoeff_Pser
  have h2 := cubAE_constantCoeff_Pser_pow
  rw [cubAE_log_mul_inv (by rw [map_mul, map_mul, h2, h2, h1, one_mul, one_mul])
      (by rw [map_mul, h2, h2, one_mul]),
    cubAE_log_mul (by rw [map_mul, h2, h2, one_mul]) (h1 _), cubAE_log_mul (h2 _ _) (h2 _ _),
    cubAE_log_mul (h2 _ _) (h2 _ _), cubAE_log_Pser_pow, cubAE_log_Pser_pow,
    cubAE_log_Pser_pow, cubAE_log_Pser_pow]
  rfl

/-! ### `B₀ = exp f̂_1`, `T_m = exp (f̂_{2L} - f̂_L)` and telescoping -/

/-- `B₀ = exp f̂_1` (tex 1050). -/
theorem cubAE_B0_eq : cubAE_B0 = cubAE_exp (cubAE_fhat 1) := by
  rw [cubAE_B0, cubAE_fpow, cubAE_log_B0_arg]
  congr 1
  ext α
  simp only [cubAE_fhat, MvPowerSeries.coeff_smul, map_add, map_sub, Nat.cast_one, one_pow,
    mul_one]
  ring

/-- Direct subtraction of eq. `bulk:fhat-definition` at side lengths `2L` and `L` (tex
1051-1059): `f̂_{2L} - f̂_L = (64 log P^□_L - 120 log P^□_{2L} + 70 log P^□_{4L} -
15 log P^□_{8L} + log P^□_{16L}) / (1344 L³)` for `L ≠ 0`. -/
theorem cubAE_fhat_double_sub {L : ℕ} (hL : L ≠ 0) :
    cubAE_fhat (2 * L) - cubAE_fhat L =
      (1344 * (L : ℚ) ^ 3)⁻¹ • ((64 : ℚ) • cubAE_logP L + (70 : ℚ) • cubAE_logP (4 * L) +
        cubAE_logP (16 * L) - ((120 : ℚ) • cubAE_logP (2 * L) +
          (15 : ℚ) • cubAE_logP (8 * L))) := by
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast hL
  ext α
  rw [map_sub, cubAE_coeff_fhat, cubAE_coeff_fhat, show 2 * (2 * L) = 4 * L by ring,
    show 4 * (2 * L) = 8 * L by ring, show 8 * (2 * L) = 16 * L by ring]
  simp only [MvPowerSeries.coeff_smul, map_add, map_sub]
  push_cast
  field_simp
  ring

/-- `T_m = exp (f̂_{2L} - f̂_L)` with `L = 2^m` (tex 1059-1060: `log T_m = f̂_{2L} - f̂_L`). -/
theorem cubAE_T_eq (m : ℕ) :
    cubAE_T m = cubAE_exp (cubAE_fhat (2 ^ (m + 1)) - cubAE_fhat (2 ^ m)) := by
  rw [cubAE_T, cubAE_fpow, cubAE_log_T_arg, show 2 ^ (m + 1) = 2 * 2 ^ m by ring,
    cubAE_fhat_double_sub (by positivity)]
  congr 2
  push_cast
  ring

/-- The partial products telescope: `𝒢_{3,M} = B₀ ∏_{m<M} T_m = exp f̂_{2^M}` (tex 1069-1070,
eq. `bulk:product-error`, first part). -/
theorem cubAE_G3M_eq (M : ℕ) : cubAE_G3M M = cubAE_exp (cubAE_fhat (2 ^ M)) := by
  induction M with
  | zero => rw [cubAE_G3M, Finset.range_zero, Finset.prod_empty, mul_one, pow_zero, cubAE_B0_eq]
  | succ M ih =>
    rw [cubAE_G3M, Finset.prod_range_succ, ← mul_assoc, ← cubAE_G3M, ih, cubAE_T_eq,
      ← cubAE_exp_add (cubAE_constantCoeff_fhat _)
        (by rw [map_sub, cubAE_constantCoeff_fhat, cubAE_constantCoeff_fhat, sub_zero]),
      add_sub_cancel]

/-! ### Orders -/

/-- `T_m - 1 = O_tot(t^{2^{m+1}+2})` (eq. `bulk:factor-order`, tex 1032-1033). -/
theorem cubAE_T_sub_one (m : ℕ) : cubAB_IsOTot (cubAE_T m - 1) (2 ^ (m + 1) + 2) := by
  rw [cubAE_T_eq]
  refine cubAE_isOTot_exp_sub_one
    (by rw [map_sub, cubAE_constantCoeff_fhat, cubAE_constantCoeff_fhat, sub_zero]) ?_
  have h1 := cubAE_fhat_sub_Phi3 (2 ^ (m + 1)) Nat.one_le_two_pow
  have h2 := cubAE_fhat_sub_Phi3 (2 ^ m) Nat.one_le_two_pow
  have h := cubAE_isOTot_sub (cubAE_isOTot_mono h1 (show 2 ^ (m + 1) + 2 ≤ 2 * 2 ^ (m + 1) + 2
    by omega)) (cubAE_isOTot_mono h2 (show 2 ^ (m + 1) + 2 ≤ 2 * 2 ^ m + 2 by rw [pow_succ]; omega))
  rwa [sub_sub_sub_cancel_right] at h

/-- `𝒢_{3,M} - 𝒢₃ = O_tot(t^{2^{M+1}+2})`: by eq. `bulk:formal-accuracy`,
`exp f̂_{2^M} - exp Φ₃ = exp Φ₃ (exp (f̂_{2^M} - Φ₃) - 1)` (tex 1070-1072). -/
theorem cubAE_G3M_sub_G3 (M : ℕ) : cubAB_IsOTot (cubAE_G3M M - cubAE_G3) (2 ^ (M + 1) + 2) := by
  have hΦ : MvPowerSeries.constantCoeff cubAB_Phi3 = 0 := cubAB_constantCoeff_Phi 3
  have hD : MvPowerSeries.constantCoeff (cubAE_fhat (2 ^ M) - cubAB_Phi3) = 0 := by
    rw [map_sub, cubAE_constantCoeff_fhat, hΦ, sub_zero]
  have h := cubAE_fhat_sub_Phi3 (2 ^ M) Nat.one_le_two_pow
  rw [show 2 * 2 ^ M + 2 = 2 ^ (M + 1) + 2 by rw [pow_succ, mul_comm]] at h
  have e : cubAE_G3M M - cubAE_G3 =
      cubAE_G3 * (cubAE_exp (cubAE_fhat (2 ^ M) - cubAB_Phi3) - 1) := by
    rw [cubAE_G3M_eq, cubAE_G3, mul_sub, mul_one, ← cubAE_exp_add hΦ hD, add_sub_cancel]
  rw [e]
  exact cubAE_isOTot_mul_left _ (cubAE_isOTot_exp_sub_one hD h)

/-- Coefficientwise form of eq. `bulk:formal-product`: every coefficient of total degree
`< 2^{M+1} + 2` of `𝒢_{3,M} = B₀ ∏_{m<M} T_m` is that of `𝒢₃`. -/
theorem cubAE_coeff_G3M {M : ℕ} {α : Fin 3 →₀ ℕ} (hα : α.degree < 2 ^ (M + 1) + 2) :
    MvPowerSeries.coeff α (cubAE_G3M M) = MvPowerSeries.coeff α cubAE_G3 := by
  have h := (cubAB_isOTot_iff _ _).1 (cubAE_G3M_sub_G3 M) α hα
  rwa [map_sub, sub_eq_zero] at h

/-- Each coefficient of the partial products is eventually constant, equal to that of `𝒢₃`
(tex 1067-1072). -/
theorem cubAE_eventually_coeff_G3M (α : Fin 3 →₀ ℕ) :
    ∀ᶠ M in atTop, MvPowerSeries.coeff α (cubAE_G3M M) = MvPowerSeries.coeff α cubAE_G3 := by
  filter_upwards [eventually_ge_atTop α.degree] with M hM
  refine cubAE_coeff_G3M (lt_of_le_of_lt hM ?_)
  have := Nat.lt_two_pow_self (n := M)
  rw [pow_succ]
  omega

/-! ### The infinite product in the product topology -/

open MvPowerSeries.WithPiTopology

/-- The partial products `B₀ ∏_{m<M} T_m` converge to `𝒢₃` in the product (coefficientwise)
topology of `ℚ[[t₁, t₂, t₃]]`. -/
theorem cubAE_tendsto_G3M : Tendsto cubAE_G3M atTop (𝓝 cubAE_G3) := by
  rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro α
  exact tendsto_nhds_of_eventually_eq (cubAE_eventually_coeff_G3M α)

/-- The orders of `T_m - 1` tend to infinity. -/
theorem cubAE_tendsto_order_T_sub_one :
    Tendsto (fun m ↦ (cubAE_T m - 1).order) atTop (𝓝 ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [eventually_ge_atTop n] with m hm
  have h := cubAE_T_sub_one m
  rw [cubAB_IsOTot, cubAB_ordTot_eq_order] at h
  refine lt_of_lt_of_le ?_ h
  have := Nat.lt_two_pow_self (n := m + 1)
  exact_mod_cast (show n < 2 ^ (m + 1) + 2 by omega)

/-- **Eq. `bulk:formal-product`** (tex 1027-1031): the family `(T_m)_{m ≥ 0}` is multipliable in
the product topology of `ℚ[[t₁, t₂, t₃]]`, and `𝒢₃ = B₀ ∏_{m ≥ 0} T_m`. -/
theorem cubAE_hasProd : Multipliable cubAE_T ∧ cubAE_G3 = cubAE_B0 * ∏' m, cubAE_T m := by
  have hmul : Multipliable cubAE_T := by
    have h := MvPowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
      cubAE_tendsto_order_T_sub_one
    simpa only [add_sub_cancel] using h
  refine ⟨hmul, ?_⟩
  have h1 : Tendsto (fun M ↦ cubAE_B0 * ∏ m ∈ range M, cubAE_T m) atTop
      (𝓝 (cubAE_B0 * ∏' m, cubAE_T m)) :=
    hmul.hasProd.tendsto_prod_nat.const_mul cubAE_B0
  exact tendsto_nhds_unique cubAE_tendsto_G3M h1

/-! ### `G₃(z) = 𝒢₃(z, z, z)` -/

/-- The isotropic series `G₃ = exp F₃` of stage AB is `𝒢₃(z, z, z)` (tex 1022-1023): renaming
all three variables to `z` commutes with the exponential. -/
theorem cubAE_G3_rename : MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) cubAE_G3 = cubAB_G3 := by
  have hΦ : MvPowerSeries.constantCoeff cubAB_Phi3 = 0 := cubAB_constantCoeff_Phi 3
  rw [cubAE_G3, cubAE_exp, cubAB_G3, cubAB_F3, MvPowerSeries.rename_eq_subst,
    MvPowerSeries.rename_eq_subst, PowerSeries.subst, PowerSeries.subst,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hΦ).const
      (MvPowerSeries.HasSubst.X_comp _)]

end

end Ising3D
