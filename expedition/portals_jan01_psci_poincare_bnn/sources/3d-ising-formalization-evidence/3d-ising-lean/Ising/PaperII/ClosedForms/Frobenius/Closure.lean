import Ising.PaperII.ClosedForms.Frobenius.Type
import Ising.Shared.ClosedForms.Onsager.ClosureSubst

/-!
# Stage NoGoC: elementary members of the class of integer symbols

Complements to part C-h (`NoGoCType.lean`), for the use of the later stages: the class
`noGoC_OnsagerInt` (Onsager type with integer symbols, arbitrary complex multipliers) contains

* constants (`noGoC_int_C`),
* one torus mean of the logarithm of an integer symbol (`noGoC_int_torusMean_log`),
* logarithms of polynomials in the couplings with integer coefficients and constant term `1`
  (`noGoC_int_log`), in particular `log(1 - t²)` (`noGoC_int_log_one_sub_sq`),

and it is closed under negatives and differences (`noGoC_int_neg`, `noGoC_int_sub`). Hence adding
a member of the class does not change membership (`noGoC_int_add_iff`, and
`noGoC_type_add_iff` for `OnsagerType`), and an elementary part `c + μ log(1 - t²)` can be
dropped (`noGoC_int_add_elem_iff`, the analogue of `noGoA_type_add_elem_iff`).
-/

set_option autoImplicit false

namespace Ising3D

/-- Constants are of Onsager type with integer symbols (no symbol at all). -/
theorem noGoC_int_C {n : ℕ} (c : ℂ) :
    noGoC_OnsagerInt (MvPowerSeries.C c : MvPowerSeries (Fin n) ℂ) :=
  ⟨0, 0, c, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]⟩

/-- The torus mean of the logarithm of one integer symbol is of Onsager type with integer
symbols. -/
theorem noGoC_int_torusMean_log {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1) (hInt : noGoC_IntSym P) :
    noGoC_OnsagerInt (onsager_torusMean (onsager_log P)) :=
  ⟨m, 1, 0, fun _ ↦ 1, fun _ ↦ P, fun _ ↦ hP, fun _ ↦ hInt, by
    rw [map_zero, zero_add, Fin.sum_univ_one, one_smul]⟩

/-- The logarithm of a polynomial in the couplings with integer coefficients and constant term
`1` is of Onsager type with integer symbols (a symbol without angles). -/
theorem noGoC_int_log {n : ℕ} (Q : MvPolynomial (Fin n) ℤ)
    (hQ : MvPolynomial.constantCoeff Q = 1) :
    noGoC_OnsagerInt ((PowerSeries.log ℂ).subst
      (((MvPolynomial.map (Int.castRingHom ℂ) Q : MvPolynomial (Fin n) ℂ) :
        MvPowerSeries (Fin n) ℂ) - 1)) := by
  have hQc : MvPolynomial.constantCoeff (MvPolynomial.map (Int.castRingHom ℂ) Q) = 1 := by
    rw [MvPolynomial.constantCoeff_map, hQ, map_one]
  rw [← onsager_cl_torusMean_log_map (m := 0) _ hQc]
  refine noGoC_int_torusMean_log _ ?_ fun e b ↦ ⟨Q.coeff e, ?_⟩
  · rw [MvPolynomial.constantCoeff_map, hQc, map_one]
  · rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, Subsingleton.elim b 0,
      onsager_cl_coeff_algebraMap, Int.coe_castRingHom]

/-- `log(1 - t²)` is of Onsager type with integer symbols. -/
theorem noGoC_int_log_one_sub_sq :
    noGoC_OnsagerInt ((PowerSeries.log ℂ).subst
      (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2)) := by
  have h := noGoC_int_log (1 - MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℤ) (by simp)
  have hcoe : ((MvPolynomial.map (Int.castRingHom ℂ)
      (1 - MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℤ) : MvPolynomial (Fin 1) ℂ) :
        MvPowerSeries (Fin 1) ℂ) - 1 = -(MvPowerSeries.X 0) ^ 2 := by
    rw [map_sub, map_one, map_pow, MvPolynomial.map_X,
      ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one, map_pow,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    ring
  rwa [hcoe] at h

/-- Onsager type with integer symbols is closed under negatives. -/
theorem noGoC_int_neg {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (hF : noGoC_OnsagerInt F) :
    noGoC_OnsagerInt (-F) := by
  have h := noGoC_int_smul hF (-1)
  rwa [neg_one_smul] at h

/-- Onsager type with integer symbols is closed under differences. -/
theorem noGoC_int_sub {n : ℕ} {F G : MvPowerSeries (Fin n) ℂ} (hF : noGoC_OnsagerInt F)
    (hG : noGoC_OnsagerInt G) : noGoC_OnsagerInt (F - G) := by
  rw [sub_eq_add_neg]
  exact noGoC_int_add hF (noGoC_int_neg hG)

/-- Adding a series of Onsager type with integer symbols does not change membership in the
class. -/
theorem noGoC_int_add_iff {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) {G : MvPowerSeries (Fin n) ℂ}
    (hG : noGoC_OnsagerInt G) : noGoC_OnsagerInt (F + G) ↔ noGoC_OnsagerInt F := by
  refine ⟨fun h ↦ ?_, fun h ↦ noGoC_int_add h hG⟩
  have h2 := noGoC_int_sub h hG
  rwa [add_sub_cancel_right] at h2

/-- Adding a series of Onsager type does not change being of Onsager type. -/
theorem noGoC_type_add_iff {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) {G : MvPowerSeries (Fin n) ℂ}
    (hG : OnsagerType G) : OnsagerType (F + G) ↔ OnsagerType F := by
  refine ⟨fun h ↦ ?_, fun h ↦ noGoC_type_add h hG⟩
  have h2 := noGoC_type_add h (noGoC_type_smul hG (-1))
  rwa [neg_one_smul, add_neg_cancel_right] at h2

/-- The elementary part `c + μ log(1 - t²)` can be dropped: `c + μ log(1 - t²) + F` is of Onsager
type with integer symbols if and only if `F` is. -/
theorem noGoC_int_add_elem_iff (F : MvPowerSeries (Fin 1) ℂ) (c μ : ℂ) :
    noGoC_OnsagerInt (MvPowerSeries.C c +
      μ • (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
      F) ↔ noGoC_OnsagerInt F := by
  have hE : noGoC_OnsagerInt (MvPowerSeries.C c +
      μ • (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2)) :=
    noGoC_int_add (noGoC_int_C c) (noGoC_int_smul noGoC_int_log_one_sub_sq μ)
  rw [add_comm, noGoC_int_add_iff F hE]

end Ising3D
