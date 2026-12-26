/- Reading edition
Establishes subring membership for rational pairing phases and scaled theta translates,
and reduces arbitrary translation indices to bounded representatives up to a subring
factor.
-/

import P.Periods.I.IntegralPeriodMapsAndThetaValueConditions
import P.Periods.T.ThetaSectionValuesAtRationalPointsPart2

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

namespace HasIntegralThetaValues

theorem mono {R' : Subring ℂ} (b : HasIntegralThetaValues r W κ R) (le : R ≤ R') : HasIntegralThetaValues r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem ex_int_mul_sym_mem (b : HasIntegralThetaValues r W κ R) (hx : IsRat x) (hz : IsRat z) (t : ℤ) : ex (t * sym x z) ∈ R := by
  obtain ⟨q, e⟩ := exists_rat_sym_of_isRat hx hz
  simpa [e] using b.2.1 (t * q)

theorem theta_mem_of_isRat (b : HasIntegralThetaValues r W κ R) (hx : IsRat x) : κ * thetaChar W x ∈ R := by
  obtain ⟨a, rfl⟩ := exists_rational_eq hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - Torsion5.hpq2 c)).2.1 c

theorem exists_inverse_theta_translate (b : HasIntegralThetaValues r W κ R) (hx : IsRat x) : ∃ l, ∃ u ∈ R, u * (κ * thetaChar W (x + scaledShiftPoint r l)) = 1 := by
  obtain ⟨a, rfl⟩ := exists_rational_eq hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨up c, _, h₁, ?_⟩
  rw [scaledShiftPoint, ← torsionPoint_eq_inv_smul, ← withTensor_ratTorsionRep, ← withTensor_add2]
  exact div_mul_cancel₀ _ h₀

theorem scaledThetaTranslate_mem (b : HasIntegralThetaValues r W κ R) (k₀ : k ≠ 0) (hx : IsRat x) (l) :
    scaledThetaTranslate W κ k x l ∈ R := by
  have u : IsRat (scaledShiftPoint k l) := isRat_inv_nat_smul (isRat_latticePoint l) k₀
  rw [scaledThetaTranslate, translateWitt, mul_left_comm]
  exact R.mul_mem (by simpa using b.ex_int_mul_sym_mem u hx 1) (b.theta_mem_of_isRat (isRat_add hx u))

theorem exists_unit_scaledTheta_reduce (b : HasIntegralThetaValues r W κ R) (hW : CellAssignment W) (k₀ : k ≠ 0) (l) : ∃ u ∈ R, ∃ c : LayeredIndex (Fin h) k,
    ∀ z, scaledThetaTranslate W κ k z l = u * scaledThetaTranslate W κ k z (up c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := reduce2 (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show up (0 : LayeredIndex (Fin h) k) = 0 by ext <;> simp [up], zero_add, zero_add] at hm
  have e₁ : scaledShiftPoint k l = point2 c + localShiftPoint m := by
    rw [scaledShiftPoint, hm, latticePoint_add, latticePoint_zsmul, smul_add, torsionPoint_eq_inv_smul, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := translate_translate2 1 (point2 c) (localShiftPoint m) (thetaChar W)
  rw [hW.translate_lattice_thetaChar, translate_smul, ← ex_intCast, ← inv_smul_eq_iff₀ (ex_ne_zero _)] at e₂
  refine ⟨_, R.mul_mem (b.ex_int_mul_sym_mem (isRat_latticePoint m) (isRat_torsionPoint c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [scaledThetaTranslate, scaledThetaTranslate, e₁, ← e₂, scaledShiftPoint, ← torsionPoint_eq_inv_smul]
  simp only [Pi.smul_apply, smul_eq_mul, ex, ← Complex.exp_neg]
  push_cast
  ring_nf

end HasIntegralThetaValues

end PeriodLatticeRealization
