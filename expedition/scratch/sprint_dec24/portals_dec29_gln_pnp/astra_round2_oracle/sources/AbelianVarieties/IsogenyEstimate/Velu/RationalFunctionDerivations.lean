import Mathlib
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationExtension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V.VeluCommutingDerivations

open Polynomial

noncomputable section

variable {Om : Type} [Field Om]

theorem ext_fun (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A) :
    ∃ φ : B →+ B, (∀ a : A, φ (algebraMap A B a) = algebraMap A B (D a)) ∧
      ∀ x y : B, φ (x * y) = x * φ y + y * φ x := by
  obtain ⟨D', hD', -⟩ := IsogenyEstimate.G.G1i_holds R A B M D
  exact ⟨D'.toLinearMap.toAddMonoidHom, hD', fun x y => by simp⟩

theorem ext_exists (D : Derivation ℤ Om[X] Om[X]) :
    ∃ φ : RatFunc Om →+ RatFunc Om,
      (∀ a : Om[X], φ (algebraMap Om[X] (RatFunc Om) a) = algebraMap Om[X] (RatFunc Om) (D a)) ∧
      ∀ x y : RatFunc Om, φ (x * y) = x * φ y + y * φ x :=
  @ext_fun ℤ Om[X] (RatFunc Om) _ _ _ _ (Ring.toIntAlgebra _) _ _ (nonZeroDivisors Om[X]) _ D

def mkS (φ : RatFunc Om →+ RatFunc Om) (h : ∀ a b, φ (a * b) = a * φ b + b * φ a) :
    Derivation ℤ (RatFunc Om) (RatFunc Om) where
  toFun := φ
  map_add' := φ.map_add
  map_smul' n z := by
    rw [RingHom.id_apply, Algebra.smul_def, eq_intCast, ← zsmul_eq_mul]
    exact map_zsmul φ n z
  map_one_eq_zero' := by
    have h1 := h 1 1
    simp only [mul_one, one_mul] at h1
    change φ 1 = 0
    linear_combination -h1
  leibniz' a b := by
    change φ (a * b) = a * φ b + b * φ a
    exact h a b

def dx : Derivation ℤ (RatFunc Om) (RatFunc Om) :=
  mkS (ext_exists ((derivative' (R := Om)).restrictScalars ℤ)).choose
    (ext_exists ((derivative' (R := Om)).restrictScalars ℤ)).choose_spec.2

theorem dx_algebraMap_polynomial (p : Om[X]) :
    dx (algebraMap Om[X] (RatFunc Om) p) = algebraMap Om[X] (RatFunc Om) (derivative p) :=
  (ext_exists ((derivative' (R := Om)).restrictScalars ℤ)).choose_spec.1 p

def dP (δ : Derivation ℤ Om Om) : Derivation ℤ Om[X] Om[X] :=
  @Differential.mapCoeffs Om _ ⟨δ⟩

theorem dP_coeff (δ : Derivation ℤ Om Om) (p : Om[X]) (i : ℕ) :
    (dP δ p).coeff i = δ (p.coeff i) :=
  @Differential.coeff_mapCoeffs Om _ ⟨δ⟩ p i

def de (δ : Derivation ℤ Om Om) : Derivation ℤ (RatFunc Om) (RatFunc Om) :=
  mkS (ext_exists (dP δ)).choose (ext_exists (dP δ)).choose_spec.2

theorem de_algebraMap_polynomial (δ : Derivation ℤ Om Om) (p : Om[X]) :
    de δ (algebraMap Om[X] (RatFunc Om) p) = algebraMap Om[X] (RatFunc Om) (dP δ p) :=
  (ext_exists (dP δ)).choose_spec.1 p

theorem algebraMap_ratFunc_C (c : Om) :
    algebraMap Om[X] (RatFunc Om) (Polynomial.C c) = algebraMap Om (RatFunc Om) c := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem dx_X_eq_one₂ : dx (RatFunc.X : RatFunc Om) = 1 := by
  rw [← RatFunc.algebraMap_X, dx_algebraMap_polynomial, derivative_X, map_one]

theorem dx_algebraMap_const (c : Om) : dx (algebraMap Om (RatFunc Om) c) = 0 := by
  rw [← algebraMap_ratFunc_C, dx_algebraMap_polynomial, derivative_C, map_zero]

theorem de_X_eq_zero (δ : Derivation ℤ Om Om) : de δ (RatFunc.X : RatFunc Om) = 0 := by
  have h : dP δ (X : Om[X]) = 0 := by
    ext i; rw [dP_coeff, coeff_X]; split_ifs <;> simp
  rw [← RatFunc.algebraMap_X, de_algebraMap_polynomial, h, map_zero]

theorem coeffDerivation_algebraMap (δ : Derivation ℤ Om Om) (c : Om) :
    de δ (algebraMap Om (RatFunc Om) c) = algebraMap Om (RatFunc Om) (δ c) := by
  have h : dP δ (Polynomial.C c) = Polynomial.C (δ c) := by
    ext i; rw [dP_coeff, coeff_C, coeff_C]; split_ifs <;> simp
  rw [← algebraMap_ratFunc_C, de_algebraMap_polynomial, h, algebraMap_ratFunc_C]

theorem dP_derivative (δ : Derivation ℤ Om Om) (p : Om[X]) :
    derivative (dP δ p) = dP δ (derivative p) := by
  ext i
  rw [coeff_derivative, dP_coeff, dP_coeff, coeff_derivative, Derivation.leibniz]
  have h : δ ((i : Om) + 1) = 0 := by
    rw [← Nat.cast_succ]; exact δ.map_natCast _
  rw [h, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem comm (δ : Derivation ℤ Om Om) (z : RatFunc Om) : dx (de δ z) = de δ (dx z) := by
  have hC : ∀ a b : RatFunc Om, dx (de δ (a * b)) - de δ (dx (a * b)) =
      a * (dx (de δ b) - de δ (dx b)) + b * (dx (de δ a) - de δ (dx a)) := by
    intro a b
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hP : ∀ p : Om[X], dx (de δ (algebraMap Om[X] (RatFunc Om) p)) -
      de δ (dx (algebraMap Om[X] (RatFunc Om) p)) = 0 := by
    intro p
    rw [de_algebraMap_polynomial, dx_algebraMap_polynomial, dx_algebraMap_polynomial, de_algebraMap_polynomial, dP_derivative, sub_self]
  have hd : algebraMap Om[X] (RatFunc Om) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap Om[X] (RatFunc Om) z.num = z * algebraMap Om[X] (RatFunc Om) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := hC z (algebraMap Om[X] (RatFunc Om) z.denom)
  rw [← hz, hP, hP, mul_zero, zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hd)

theorem ratFuncDeriv_eq (z : RatFunc Om) : IsogenyEstimate.ratFuncDeriv z = dx z := by
  have hd : algebraMap Om[X] (RatFunc Om) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap Om[X] (RatFunc Om) z.num = z * algebraMap Om[X] (RatFunc Om) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := congrArg dx hz
  rw [Derivation.leibniz, dx_algebraMap_polynomial, dx_algebraMap_polynomial, smul_eq_mul, smul_eq_mul] at h
  rw [IsogenyEstimate.ratFuncDeriv, map_sub, map_mul, map_mul, div_eq_iff (pow_ne_zero 2 hd)]
  linear_combination (algebraMap Om[X] (RatFunc Om) z.denom) * h -
    (algebraMap Om[X] (RatFunc Om) (derivative z.denom)) * hz

theorem exists_const_of_deriv_eq_zero [CharZero Om] (z : RatFunc Om) (hz : dx z = 0) :
    ∃ c : Om, z = algebraMap Om (RatFunc Om) c := by
  by_cases hz0 : z = 0
  · exact ⟨0, by rw [hz0, map_zero]⟩
  have hnum0 : z.num ≠ 0 := fun h => hz0 (RatFunc.num_eq_zero_iff.mp h)
  rw [← ratFuncDeriv_eq, IsogenyEstimate.ratFuncDeriv, div_eq_zero_iff] at hz
  have h1 : derivative z.num * z.denom - z.num * derivative z.denom = 0 := by
    rcases hz with h | h
    · exact (map_eq_zero_iff _ (RatFunc.algebraMap_injective Om)).mp h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h)
        (RatFunc.algebraMap_ne_zero z.denom_ne_zero)
  have hnum' : derivative z.num = 0 := by
    by_contra hne
    have hdvd : z.num ∣ derivative z.num :=
      (RatFunc.isCoprime_num_denom z).dvd_of_dvd_mul_right ⟨derivative z.denom, sub_eq_zero.mp h1⟩
    have hle := natDegree_le_of_dvd hdvd hne
    have hdeg : z.num.natDegree ≠ 0 := fun h0 => hne (by rw [eq_C_of_natDegree_eq_zero h0]; simp)
    exact absurd (natDegree_derivative_lt hdeg) (not_lt.mpr hle)
  have hden' : derivative z.denom = 0 := by
    rw [hnum', zero_mul, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hnum0
  obtain ⟨a, ha⟩ : ∃ a, z.num = Polynomial.C a := ⟨_, eq_C_of_derivative_eq_zero hnum'⟩
  obtain ⟨b, hb⟩ : ∃ b, z.denom = Polynomial.C b := ⟨_, eq_C_of_derivative_eq_zero hden'⟩
  refine ⟨a / b, ?_⟩
  rw [← RatFunc.num_div_denom z, ha, hb, algebraMap_ratFunc_C, algebraMap_ratFunc_C, map_div₀]

end

end IsogenyEstimate.V.VeluCommutingDerivations
