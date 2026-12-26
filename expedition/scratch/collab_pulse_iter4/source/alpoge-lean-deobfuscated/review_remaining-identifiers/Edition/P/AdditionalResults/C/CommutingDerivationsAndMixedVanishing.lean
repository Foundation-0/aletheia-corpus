/- Reading edition
Proves that coordinate and directional derivations commute, then converts vanishing along
finitely many directions into vanishing of all mixed derivatives below a prescribed order.
-/

import Mathlib
import P.AdditionalResults.A.AuxiliaryFunctionAnalyticReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace CyclicIsogenyBounds.PeriodMethod.AuxiliaryDerivations

open CyclicIsogenyBounds.PeriodMethod

variable {l : ℂ} (Λ : PeriodData l)

theorem x_index_ne_y_index (i j : Fin 4) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem x_index_ne_of_ne {i j : Fin 4} (h : i ≠ j) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.castAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem y_index_ne_of_ne {i j : Fin 4} (h : i ≠ j) : (Fin.natAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem coordinate_deriv_other_var (i : Fin 4) (k : Fin 8) (h1 : k ≠ Fin.castAdd 4 i) (h2 : k ≠ Fin.natAdd 4 i) :
    Λ.hWittSpec i (MvPolynomial.X k) = 0 := by
  simp only [PeriodData.hWittSpec, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, if_neg h1, if_neg h2, smul_zero, add_zero]

theorem coordinate_deriv_var (j : Fin 4) (k : Fin 8) :
    Λ.hWittSpec j (MvPolynomial.X k) = 2 * conicParam j * (Pi.single (Fin.castAdd 4 j) (1 : ArithmeticCompatibleForms) : Fin 8 → ArithmeticCompatibleForms) k +
      Polynomial.aeval (periodVariable j) (Polynomial.derivative (Λ.toPoint2 j)) *
        (Pi.single (Fin.natAdd 4 j) (1 : ArithmeticCompatibleForms) : Fin 8 → ArithmeticCompatibleForms) k := by
  simp only [PeriodData.hWittSpec, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    smul_eq_mul]

theorem coordinate_deriv_other_x {i j : Fin 4} (h : i ≠ j) : Λ.hWittSpec i (periodVariable j) = 0 :=
  coordinate_deriv_other_var Λ i _ (x_index_ne_of_ne (Ne.symm h)) (x_index_ne_y_index j i)

theorem coordinate_deriv_other_y {i j : Fin 4} (h : i ≠ j) : Λ.hWittSpec i (conicParam j) = 0 :=
  coordinate_deriv_other_var Λ i _ (fun e => x_index_ne_y_index i j e.symm) (y_index_ne_of_ne (Ne.symm h))

theorem mixed_coordinate_deriv_var_zero {i j : Fin 4} (h : i ≠ j) (k : Fin 8) :
    Λ.hWittSpec i (Λ.hWittSpec j (MvPolynomial.X k)) = 0 := by
  have hx := coordinate_deriv_other_x Λ h
  have hy := coordinate_deriv_other_y Λ h
  have ha : ∀ p : Polynomial ℂ, Λ.hWittSpec i (Polynomial.aeval (periodVariable j) p) = 0 := by
    intro p
    rw [Derivation.map_aeval, hx, smul_zero]
  have h2 : Λ.hWittSpec i (2 * conicParam j) = 0 := by
    rw [two_mul, map_add, hy, add_zero]
  rw [coordinate_deriv_var]
  simp only [Pi.single_apply]
  split_ifs <;> simp only [mul_one, mul_zero, map_add, map_zero, h2, ha, add_zero]

theorem coordinate_deriv_lie_zero (i j : Fin 4) : ⁅Λ.hWittSpec i, Λ.hWittSpec j⁆ = 0 := by
  by_cases h : i = j
  · subst h
    exact lie_self _
  · apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply, mixed_coordinate_deriv_var_zero Λ h k, mixed_coordinate_deriv_var_zero Λ (Ne.symm h) k, sub_zero]
    rfl

theorem directional_deriv_lie_zero (v w : Fin 4 → ℂ) : ⁅Λ.coordWeight v, Λ.coordWeight w⁆ = 0 := by
  simp only [PeriodData.coordWeight, sum_lie, lie_sum, smul_lie, lie_smul, coordinate_deriv_lie_zero, smul_zero,
    Finset.sum_const_zero]

theorem directional_deriv_commute (v w : Fin 4 → ℂ) :
    Commute (Λ.coordWeight v : Module.End ℂ ArithmeticCompatibleForms) (Λ.coordWeight w : Module.End ℂ ArithmeticCompatibleForms) := by
  have h := congrArg (fun D : Derivation ℂ ArithmeticCompatibleForms ArithmeticCompatibleForms => (D : Module.End ℂ ArithmeticCompatibleForms)) (directional_deriv_lie_zero Λ v w)
  simp only [Derivation.commutator_coe_linear_map, Ring.lie_def] at h
  have h' : (Λ.coordWeight v : Module.End ℂ ArithmeticCompatibleForms) * (Λ.coordWeight w : Module.End ℂ ArithmeticCompatibleForms) -
      (Λ.coordWeight w : Module.End ℂ ArithmeticCompatibleForms) * (Λ.coordWeight v : Module.End ℂ ArithmeticCompatibleForms) = 0 := by
    rw [h]
    rfl
  exact sub_eq_zero.mp h'

theorem directional_deriv_add_smul (v w : Fin 4 → ℂ) (c : ℂ) : Λ.coordWeight (v + c • w) = Λ.coordWeight v + c • Λ.coordWeight w := by
  simp only [PeriodData.coordWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem iterate_graph_deriv_eq_sum_pow (a : ℂ) (k : ℕ) (P : ArithmeticCompatibleForms) :
    (⇑(Λ.coordWeight (Λ.hWidthBound + a • Λ.periodVector3)))^[k] P =
      ((a • (Λ.coordWeight Λ.periodVector3 : Module.End ℂ ArithmeticCompatibleForms) + (Λ.coordWeight Λ.hWidthBound : Module.End ℂ ArithmeticCompatibleForms)) ^ k) P := by
  have e : (Λ.coordWeight (Λ.hWidthBound + a • Λ.periodVector3) : Module.End ℂ ArithmeticCompatibleForms) =
      a • (Λ.coordWeight Λ.periodVector3 : Module.End ℂ ArithmeticCompatibleForms) + (Λ.coordWeight Λ.hWidthBound : Module.End ℂ ArithmeticCompatibleForms) := by
    rw [directional_deriv_add_smul, add_comm]
    ext x
    simp
  rw [← e, Module.End.coe_pow, Derivation.coeFn_coe]

theorem iterate_deriv_eq_end_pow (D : Derivation ℂ ArithmeticCompatibleForms ArithmeticCompatibleForms) (k : ℕ) (P : ArithmeticCompatibleForms) :
    (⇑D)^[k] P = ((D : Module.End ℂ ArithmeticCompatibleForms) ^ k) P := by
  rw [Module.End.coe_pow, Derivation.coeFn_coe]

end CyclicIsogenyBounds.PeriodMethod.AuxiliaryDerivations

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.AuxiliaryDerivations

theorem mixed_vanishing_of_directional : CyclicIsogenyBounds.PeriodMethod.A.DirectionalToMixedVanishing := by
  intro l Λ T P hP κ hκ
  set A : Module.End ℂ ArithmeticCompatibleForms := (Λ.coordWeight Λ.hWidthBound : Module.End ℂ ArithmeticCompatibleForms) with hA
  set B : Module.End ℂ ArithmeticCompatibleForms := (Λ.coordWeight Λ.periodVector3 : Module.End ℂ ArithmeticCompatibleForms) with hB
  have hAB : Commute A B := directional_deriv_commute Λ Λ.hWidthBound Λ.periodVector3
  set k := κ 0 + κ 1 with hk
  let c : ℕ → ℂ := fun m => MvPolynomial.aeval Λ.halfPeriodWeierstrassValues ((B ^ m * A ^ (k - m)) P)
  let Q : Polynomial ℂ := ∑ m ∈ Finset.range (k + 1),
    Polynomial.C ((k.choose m : ℂ) * c m) * Polynomial.X ^ m
  have hQRoots : ∀ a : ℕ, a ≤ T → Q.eval (a : ℂ) = 0 := by
    intro a ha
    have h0 := hP a ha k hκ
    rw [iterate_graph_deriv_eq_sum_pow, (hAB.symm.smul_left (a : ℂ)).add_pow] at h0
    rw [← h0]
    simp only [Q, c, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, LinearMap.sum_apply, map_sum,
      smul_pow, Module.End.mul_apply, LinearMap.smul_apply, Module.End.natCast_apply,
      map_nsmul, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [nsmul_eq_mul]
    ring
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
      ((Finset.range (T + 1)).image (fun n : ℕ => (n : ℂ)))
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact hQRoots a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have : Q.natDegree ≤ k := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro m hm
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      omega
  have hCoeffEq := congrArg (fun q : Polynomial ℂ => q.coeff (κ 1)) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hCoeffEq
  rw [Finset.sum_eq_single (κ 1)] at hCoeffEq
  · rw [if_pos rfl] at hCoeffEq
    have hch : (k.choose (κ 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc := (mul_eq_zero.mp hCoeffEq).resolve_left hch
    simp only [c] at hc
    have hKSub : k - κ 1 = κ 0 := by omega
    rw [hKSub, ((hAB.pow_pow (κ 0) (κ 1)).eq).symm] at hc
    rw [PeriodData.iteratedDerivation4, Function.comp_apply, iterate_deriv_eq_end_pow, iterate_deriv_eq_end_pow]
    simpa [Module.End.mul_apply] using hc
  · intro m _ hm
    rw [if_neg (Ne.symm hm)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end CyclicIsogenyBounds.PeriodMethod
