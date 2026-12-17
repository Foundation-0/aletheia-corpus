/- Reading edition
Expresses products of translated theta functions as finite sums over torsion
characteristics and derives a weighted version with coefficients in a specified subring.
-/

import P.Periods.S.ScaledThetaSubringClosure
import P.AdditionalResults.C.ComplexThetaAdditionIdentity

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix Torsion5

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : V (Fin h)}

theorem exists_theta_product_phase_formula (hW : CellAssignment W) (r₀ : r ≠ 0) : ∃ c : LayeredIndex (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → V (Fin h)) B δ, ∑ j, A j = r • B → ∑ j, β j = r • δ →
      (r : ℂ) ^ h * ∏ j, translateWitt 1 (β j) (thetaChar W) (A j) =
        ∑ b, ex (c b) * ex ((-r : ℤ) * sym (point2 b) δ) * ∏ j, translateWitt 1 (β j - δ + point2 b) (thetaChar W) (A j - B) := by
  obtain ⟨c, hc⟩ := (complex_theta_system hW r₀).exists_torsion_shift_prod_norm_le
  have dense : DenseRange (withTensor : RatCharSpace (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  have cont := hW.holomorphic.continuous2
  have real (a : Fin (2 * r) → V (Fin h)) : (r : ℂ) ^ h * ∏ i, thetaChar W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (point2 b) (∑ j, a j)) * ∏ i, thetaChar W (a i + point2 b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold ex sym
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (withTensor : RatCharSpace (Fin h) → V (Fin h)) withTensor_add2
    have sum : withTensor (∑ j, a j) = ∑ j, withTensor (a j) := map_sum ρ _ _
    have sub (u v) : withTensor (u - v) = withTensor u - withTensor v := map_sub ρ u v
    have form (u v : RatCharSpace (Fin h)) : ((hyPolar u v : ℚ) : ℂ) = sym (withTensor u) (withTensor v) := by rw [sym_withTensor_eq_ratSymp, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, withTensor_smul, sum, withTensor_add2, withTensor_ratTorsionRep, Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ hCard A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq hCard).symm
  have s₁ (A : J → V (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, hCard]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => thetaChar W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j => thetaChar W (A j - B + (β j - δ) + point2 (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [translateWitt, Finset.prod_mul_distrib, ← ex_sum, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add, ← ex_add]
  congr 2
  let σ := LinearMap.mk₂ ℝ (sym : V (Fin h) → _) sym_add_left (fun t a b => sym_smul_left a b t) sym_add_right
    fun t a b => sym_smul_right a b t
  have : ∑ j, σ (β j) (A j) + σ (point2 b) ((r : ℝ) • -(B + δ)) = -r * σ (point2 b) δ + ∑ j, σ (β j - δ + point2 b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul, map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, hCard]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def torsionPointHom (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ V (Fin h) :=
  .mk' (scaledShiftPoint k) fun a b => by rw [scaledShiftPoint, latticePoint_add, smul_add, scaledShiftPoint, scaledShiftPoint]

theorem torsionPoint_mul_smul_cancel (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) : scaledShiftPoint (r * k) (k • l) = scaledShiftPoint r l := by
  rw [scaledShiftPoint, ← natCast_zsmul, latticePoint_zsmul, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), scaledShiftPoint]

theorem scaledThetaTranslate_neg (l) : scaledThetaTranslate W κ k (-z) l = scaledThetaTranslate W κ k z (-l) := by
  rw [scaledThetaTranslate, scaledThetaTranslate, show scaledShiftPoint k (-l) = -scaledShiftPoint k l from map_neg (torsionPointHom h k) l, translateWitt, translateWitt,
    ← thetaChar_neg, neg_add, neg_neg, sym_antisymm, sym_neg_left, sym_neg_left, neg_neg, sym_antisymm]

namespace HasIntegralThetaValues

theorem exists_invertible_translate (b : HasIntegralThetaValues r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * scaledThetaTranslate W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ := b.exists_inverse_theta_translate (x := scaledShiftPoint (r * k) l) (isRat_inv_nat_smul (isRat_latticePoint l) (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [scaledThetaTranslate, show scaledShiftPoint _ (l + k • p) = scaledShiftPoint _ l + scaledShiftPoint _ (k • p) from map_add (torsionPointHom h _) _ _,
    torsionPoint_mul_smul_cancel k₀, translateWitt, sym_zero_right, zero_add]
  simpa [ex_zero] using e

theorem prod_scaledTheta_eq_sum (b : HasIntegralThetaValues r W κ R) (hW : CellAssignment W) (r₀ : r ≠ 0) (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → V (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i, m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : LayeredIndex (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, scaledThetaTranslate W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i, scaledThetaTranslate W κ (r * k) (A i - B) (l i - d + k • up c) ^ m i := by
  obtain ⟨c, hc⟩ := exists_theta_product_phase_formula hW r₀
  let t := torsionPointHom h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : LayeredIndex (Fin h) r) (i) : scaledShiftPoint (r * k) (l i - d + k • up c) = t (l i) - t d + point2 c := by
    rw [torsionPoint_eq_inv_smul, ← map_sub, ← scaledShiftPoint, ← show t (k • up c) = _ from torsionPoint_mul_smul_cancel k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a => mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.ex_int_mul_sym_mem (isRat_torsionPoint a)
    (isRat_inv_nat_smul (isRat_latticePoint d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [scaledThetaTranslate, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i, κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end HasIntegralThetaValues

end PeriodLatticeRealization
