import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace IsogenyEstimate.TranscendenceArgument.AuxiliaryPolyPigeonhole

open IsogenyEstimate.TranscendenceArgument

variable {l : ℂ} (Λ : Lat l)

theorem castAdd_ne_natAdd' (i j : Fin 4) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem castAdd_ne_castAdd' {i j : Fin 4} (h : i ≠ j) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.castAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem natAdd_ne_natAdd' {i j : Fin 4} (h : i ≠ j) : (Fin.natAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem dI_X_eq_zero_of_ne (i : Fin 4) (k : Fin 8) (h1 : k ≠ Fin.castAdd 4 i) (h2 : k ≠ Fin.natAdd 4 i) :
    Λ.dI i (MvPolynomial.X k) = 0 := by
  simp only [Lat.dI, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, if_neg h1, if_neg h2, smul_zero, add_zero]

theorem dI_X_eq_single_add_single (j : Fin 4) (k : Fin 8) :
    Λ.dI j (MvPolynomial.X k) = 2 * yv j * (Pi.single (Fin.castAdd 4 j) (1 : Pol) : Fin 8 → Pol) k +
      Polynomial.aeval (xv j) (Polynomial.derivative (Λ.fc j)) *
        (Pi.single (Fin.natAdd 4 j) (1 : Pol) : Fin 8 → Pol) k := by
  simp only [Lat.dI, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    smul_eq_mul]

theorem dI_xv_eq_zero_of_ne {i j : Fin 4} (h : i ≠ j) : Λ.dI i (xv j) = 0 :=
  dI_X_eq_zero_of_ne Λ i _ (castAdd_ne_castAdd' (Ne.symm h)) (castAdd_ne_natAdd' j i)

theorem dI_yv_eq_zero_of_ne {i j : Fin 4} (h : i ≠ j) : Λ.dI i (yv j) = 0 :=
  dI_X_eq_zero_of_ne Λ i _ (fun e => castAdd_ne_natAdd' i j e.symm) (natAdd_ne_natAdd' (Ne.symm h))

theorem dI_dI_X_eq_zero_of_ne {i j : Fin 4} (h : i ≠ j) (k : Fin 8) :
    Λ.dI i (Λ.dI j (MvPolynomial.X k)) = 0 := by
  have hx := dI_xv_eq_zero_of_ne Λ h
  have hy := dI_yv_eq_zero_of_ne Λ h
  have ha : ∀ p : Polynomial ℂ, Λ.dI i (Polynomial.aeval (xv j) p) = 0 := by
    intro p
    rw [Derivation.map_aeval, hx, smul_zero]
  have h2 : Λ.dI i (2 * yv j) = 0 := by
    rw [two_mul, map_add, hy, add_zero]
  rw [dI_X_eq_single_add_single]
  simp only [Pi.single_apply]
  split_ifs <;> simp only [mul_one, mul_zero, map_add, map_zero, h2, ha, add_zero]

theorem lie_dI_dI_eq_zero (i j : Fin 4) : ⁅Λ.dI i, Λ.dI j⁆ = 0 := by
  by_cases h : i = j
  · subst h
    exact lie_self _
  · apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply, dI_dI_X_eq_zero_of_ne Λ h k, dI_dI_X_eq_zero_of_ne Λ (Ne.symm h) k, sub_zero]
    rfl

theorem lie_dv_dv_eq_zero (v w : Fin 4 → ℂ) : ⁅Λ.dv v, Λ.dv w⁆ = 0 := by
  simp only [Lat.dv, sum_lie, lie_sum, smul_lie, lie_smul, lie_dI_dI_eq_zero, smul_zero,
    Finset.sum_const_zero]

theorem commute_directionalDerivation (v w : Fin 4 → ℂ) :
    Commute (Λ.dv v : Module.End ℂ Pol) (Λ.dv w : Module.End ℂ Pol) := by
  have h := congrArg (fun D : Derivation ℂ Pol Pol => (D : Module.End ℂ Pol)) (lie_dv_dv_eq_zero Λ v w)
  simp only [Derivation.commutator_coe_linear_map, Ring.lie_def] at h
  have h' : (Λ.dv v : Module.End ℂ Pol) * (Λ.dv w : Module.End ℂ Pol) -
      (Λ.dv w : Module.End ℂ Pol) * (Λ.dv v : Module.End ℂ Pol) = 0 := by
    rw [h]
    rfl
  exact sub_eq_zero.mp h'

theorem dv_add_smul_eq (v w : Fin 4 → ℂ) (c : ℂ) : Λ.dv (v + c • w) = Λ.dv v + c • Λ.dv w := by
  simp only [Lat.dv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem iterate_dv_eq_pow (a : ℂ) (k : ℕ) (P : Pol) :
    (⇑(Λ.dv (Λ.w1 + a • Λ.w2)))^[k] P =
      ((a • (Λ.dv Λ.w2 : Module.End ℂ Pol) + (Λ.dv Λ.w1 : Module.End ℂ Pol)) ^ k) P := by
  have e : (Λ.dv (Λ.w1 + a • Λ.w2) : Module.End ℂ Pol) =
      a • (Λ.dv Λ.w2 : Module.End ℂ Pol) + (Λ.dv Λ.w1 : Module.End ℂ Pol) := by
    rw [dv_add_smul_eq, add_comm]
    ext x
    simp
  rw [← e, Module.End.coe_pow, Derivation.coeFn_coe]

theorem iter_eq (D : Derivation ℂ Pol Pol) (k : ℕ) (P : Pol) :
    (⇑D)^[k] P = ((D : Module.End ℂ Pol) ^ k) P := by
  rw [Module.End.coe_pow, Derivation.coeFn_coe]

end IsogenyEstimate.TranscendenceArgument.AuxiliaryPolyPigeonhole

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.AuxiliaryPolyPigeonhole

theorem directional_derivative_interpolation : IsogenyEstimate.TranscendenceArgument.A.VanishingOfDirectionalVanishing := by
  intro l Λ T P hP κ hκ
  set A : Module.End ℂ Pol := (Λ.dv Λ.w1 : Module.End ℂ Pol) with hA
  set B : Module.End ℂ Pol := (Λ.dv Λ.w2 : Module.End ℂ Pol) with hB
  have hAB : Commute A B := commute_directionalDerivation Λ Λ.w1 Λ.w2
  set k := κ 0 + κ 1 with hk
  let c : ℕ → ℂ := fun m => MvPolynomial.aeval Λ.p0 ((B ^ m * A ^ (k - m)) P)
  let Q : Polynomial ℂ := ∑ m ∈ Finset.range (k + 1),
    Polynomial.C ((k.choose m : ℂ) * c m) * Polynomial.X ^ m
  have hev : ∀ a : ℕ, a ≤ T → Q.eval (a : ℂ) = 0 := by
    intro a ha
    have h0 := hP a ha k hκ
    rw [iterate_dv_eq_pow, (hAB.symm.smul_left (a : ℂ)).add_pow] at h0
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
      exact hev a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have : Q.natDegree ≤ k := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro m hm
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      omega
  have hcoef := congrArg (fun q : Polynomial ℂ => q.coeff (κ 1)) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoef
  rw [Finset.sum_eq_single (κ 1)] at hcoef
  · rw [if_pos rfl] at hcoef
    have hch : (k.choose (κ 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc := (mul_eq_zero.mp hcoef).resolve_left hch
    simp only [c] at hc
    have hkm : k - κ 1 = κ 0 := by omega
    rw [hkm, ((hAB.pow_pow (κ 0) (κ 1)).eq).symm] at hc
    rw [Lat.dK, Function.comp_apply, iter_eq, iter_eq]
    simpa [Module.End.mul_apply] using hc
  · intro m _ hm
    rw [if_neg (Ne.symm hm)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end IsogenyEstimate.TranscendenceArgument
