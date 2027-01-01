import Ising.PaperII.Cubic.Correlations.Torus
import Ising.PaperII.Cubic.Lattices.Bridge
import Ising.Shared.Lattice.Series.TorusHtMain

/-!
# The Euler form of the torus stabilisation (stage AC, Lemma 2.6, second part)

`manuscript/cubic_ising_ams.tex`, Lemma 2.6, eq. `(eq:Euler-stabilization)` (tex 326-329), and
Section 14, eq. `(mod:eq-bulk-torus)` (tex 2777-2783): for `n ∈ ℕ`, `L > 2n` and `L ≥ 3`,

`E_n = L^{-3} [zⁿ] z P_{T_L}'(z) / P_{T_L}(z)`,

where `P_{T_L}(z)` is the isotropic specialisation of the directional torus polynomial
(`cubAC_torusIso 3 L`) and `E_n = [zⁿ] z H₃(z)` (`cubAB_E`).

* `cubAC_torusIso_three`: `P_{T_L}(z)` is the library's `torusHtPoly L`;
* `cubAC_torusSeries_three`: as a rational power series it is `torusHtGraphSeries (infraEdges L)`;
* `cubAC_euler`: the Euler form. The proof uses the isotropic torus identity of the library
  (`torusHt_coeff_graphLog_eq`, `[z^j] log P_{T_L}(z) = L³ [z^j] F₃(z)` for `j < L`) and the
  logarithmic derivative `z (log P)' = z P'/P`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

/-- The isotropic torus polynomial `P_{T_L}(z)` as a power series over `ℚ`. -/
def cubAC_torusSeries (d L : ℕ) [NeZero d] [NeZero L] : PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ) (cubAC_torusIso d L : PowerSeries ℤ)

/-- For `d = 3` the isotropic torus polynomial `P_{T_L}(z)` is the library's `torusHtPoly L`. -/
theorem cubAC_torusIso_three (L : ℕ) [NeZero L] : cubAC_torusIso 3 L = torusHtPoly L := by
  rw [cubAC_torusIso, cubAC_torusP, MvPolynomial.aeval_rename]
  have h : ((fun _ ↦ (Polynomial.X : Polynomial ℤ)) ∘ (cubAC_torusDir (d := 3) (L := L))) =
      fun _ ↦ Polynomial.X := rfl
  rw [h, cubAA_isoSpec_P_eq_evenDetEnum, cubAB_torusEdges_three, evenDetEnum, torusHtPoly]

/-- For `d = 3` the isotropic torus series `P_{T_L}(z) ∈ ℚ[[z]]` is the library's
`torusHtGraphSeries (infraEdges L)`. -/
theorem cubAC_torusSeries_three (L : ℕ) [NeZero L] :
    cubAC_torusSeries 3 L = torusHtGraphSeries (infraEdges L) := by
  rw [cubAC_torusSeries, cubAC_torusIso_three, torusHt_map_poly]

/-- The logarithmic derivative: for `g` without constant term, `(log (1 + g))' · (1 + g) = g'`. -/
theorem cubAC_derivative_log_mul {g : PowerSeries ℚ} (hg : constantCoeff g = 0) :
    derivative ((log ℚ).subst g : PowerSeries ℚ) * (1 + g) = derivative g := by
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have h1 := congrArg (substAlgHom hs (R := ℚ)) (derivative_log_mul_one_add_X (A := ℚ))
  rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X hs] at h1
  rw [derivative_subst hs]
  calc (derivative (log ℚ)).subst g * derivative g * (1 + g)
      = ((derivative (log ℚ)).subst g * (1 + g)) * derivative g := by ring
    _ = derivative g := by rw [h1, one_mul]

/-- `[zⁿ] z f' = n [zⁿ] f`. -/
theorem cubAC_coeff_X_mul_derivative (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * derivative f) = n * coeff n f := by
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- **Euler form of the torus stabilisation** (Lemma 2.6, eq. `(eq:Euler-stabilization)`,
tex 326-329; eq. `(mod:eq-bulk-torus)`, tex 2777-2783): for every `n ∈ ℕ` and `L ≥ 3` with
`L > 2n`, `E_n = L^{-3} [zⁿ] z P_{T_L}'(z) / P_{T_L}(z)`. -/
theorem cubAC_euler {L : ℕ} [NeZero L] (hL : 3 ≤ L) (n : ℕ) (hn : 2 * n < L) :
    cubAB_E n = ((L : ℚ) ^ 3)⁻¹ * coeff n
      (X * derivative (cubAC_torusSeries 3 L) * (cubAC_torusSeries 3 L)⁻¹) := by
  set P := cubAC_torusSeries 3 L with hPdef
  have hP : P = torusHtGraphSeries (infraEdges L) := cubAC_torusSeries_three L
  have hP1 : constantCoeff P = 1 := by rw [hP, torusHt_constantCoeff_graphSeries]
  have hg : constantCoeff (P - 1) = 0 := by rw [map_sub, hP1, map_one, sub_self]
  have hlog : torusHtGraphLog (infraEdges L) = (log ℚ).subst (P - 1) := by
    rw [torusHtGraphLog, hP]
  have hd := cubAC_derivative_log_mul hg
  rw [add_sub_cancel, map_sub, Derivation.map_one_eq_zero, sub_zero] at hd
  have hX : X * derivative P * P⁻¹ = X * derivative (torusHtGraphLog (infraEdges L)) := by
    rw [hlog, ← hd, mul_assoc, mul_assoc,
      PowerSeries.mul_inv_cancel P (by rw [hP1]; exact one_ne_zero), mul_one]
  have hL0 : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show L ≠ 0 by omega))
  rw [hX, cubAC_coeff_X_mul_derivative, cubAB_E, cubAB_H3, cubAC_coeff_X_mul_derivative]
  by_cases hn0 : n = 0
  · subst hn0
    simp
  rw [torusHt_coeff_graphLog_eq hL n (by omega), ← cubAB_F3_eq, map_nsmul, nsmul_eq_mul,
    Nat.cast_pow]
  field_simp

end

end Ising3D
