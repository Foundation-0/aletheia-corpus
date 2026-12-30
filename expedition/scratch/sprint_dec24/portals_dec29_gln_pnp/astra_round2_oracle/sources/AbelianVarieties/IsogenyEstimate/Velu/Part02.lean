import Mathlib
import AbelianVarieties.IsogenyEstimate.Velu.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V.RatFuncDerivDenominator

open Polynomial IsogenyEstimate

noncomputable section

variable {Om : Type} [Field Om]

local notation "φ" => algebraMap Om[X] (RatFunc Om)

theorem ratFuncDeriv_div (p q : Om[X]) (hq : q ≠ 0) :
    ratFuncDeriv (φ p / φ q) = φ (derivative p * q - p * derivative q) / φ q ^ 2 := by
  set z : RatFunc Om := φ p / φ q with hz
  have hq' : φ q ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective Om)).mpr hq
  have hd' : φ z.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective Om)).mpr z.denom_ne_zero
  have h : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective Om
    have e := z.num_div_denom
    rw [hz, div_eq_div_iff hd' hq'] at e
    simpa only [map_mul] using e
  have h' := congrArg derivative h
  simp only [derivative_mul] at h'
  unfold ratFuncDeriv
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h' -
    (derivative z.denom * q + derivative q * z.denom) * h

theorem f_ne_zero (l : Om) : f l ≠ 0 := by
  unfold f
  refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
  simpa using X_sub_C_ne_zero (1 : Om)

end

end IsogenyEstimate.V.RatFuncDerivDenominator

namespace IsogenyEstimate.V

open Polynomial IsogenyEstimate IsogenyEstimate.V.RatFuncDerivDenominator

theorem lopEqCubicMul_holds : LopEqCubicMul := by
  intro Om _ _ l ξ
  obtain ⟨n, d, hd, rfl⟩ : ∃ n d : Om[X], d ≠ 0 ∧
      ξ = algebraMap Om[X] (RatFunc Om) n / algebraMap Om[X] (RatFunc Om) d :=
    ⟨ξ.num, ξ.denom, ξ.denom_ne_zero, ξ.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective Om
  have hd' : algebraMap Om[X] (RatFunc Om) d ≠ 0 := (map_ne_zero_iff _ inj).mpr hd
  have hf' : algebraMap Om[X] (RatFunc Om) (f l) ≠ 0 := (map_ne_zero_iff _ inj).mpr (f_ne_zero l)
  have hq : algebraMap Om[X] (RatFunc Om) n / algebraMap Om[X] (RatFunc Om) d /
      algebraMap Om[X] (RatFunc Om) (f l) =
      algebraMap Om[X] (RatFunc Om) n / algebraMap Om[X] (RatFunc Om) (d * f l) := by
    rw [map_mul, div_div]
  unfold Lop M
  rw [hq, ratFuncDeriv_div _ _ hd, ratFuncDeriv_div _ _ (mul_ne_zero hd (f_ne_zero l))]
  simp only [map_mul, map_sub, map_add, derivative_mul]
  field_simp
  ring

end IsogenyEstimate.V

namespace IsogenyEstimate.V.RatFuncDerivDenominator

open Polynomial IsogenyEstimate

noncomputable section

variable {Om : Type} [Field Om]

theorem f_squarefree (l : Om) (hl0 : l ≠ 0) (hl1 : l ≠ 1) : Squarefree (f l) := by
  have hf : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [hf]
  refine Separable.squarefree ?_
  refine (separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_
  · exact isCoprime_X_sub_C_of_isUnit_sub (by simp)
  · refine IsCoprime.mul_left ?_ ?_
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hl0.symm).isUnit
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hl1.symm).isUnit

theorem denom_one [CharZero Om] (l : Om) (hl0 : l ≠ 0) (hl1 : l ≠ 1) (A B γ : Om[X])
    (hB : B.Monic) (hAB : IsCoprime A B)
    (I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      γ * B ^ 2) : B = 1 := by
  by_contra hne
  have hBu : ¬ IsUnit B := fun h => hne (hB.isUnit_iff.mp h)
  obtain ⟨q, hq, hqB⟩ := WfDvdMonoid.exists_irreducible_factor hBu hB.ne_zero
  have hqp : Prime q := hq.prime
  obtain ⟨B1, hBeq, hqB1⟩ :=
    (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hB.ne_zero).exists_eq_pow_mul_and_not_dvd
  have hk : multiplicity q B ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hBeq
    exact hqB1 (hBeq ▸ hqB)
  obtain ⟨j, hj⟩ : ∃ j, multiplicity q B = j + 1 := ⟨multiplicity q B - 1, by omega⟩
  rw [hj] at hBeq
  have hdB : derivative B =
      C ((j : Om) + 1) * q ^ j * derivative q * B1 + q ^ (j + 1) * derivative B1 := by
    rw [hBeq, derivative_mul, derivative_pow_succ]
  have hqj : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  have nA : ¬ q ∣ A := fun h => hq.not_isUnit (hAB.isUnit_of_dvd' h hqB)
  have nq' : ¬ q ∣ derivative q := fun h => hq.not_isUnit (hq.separable.isUnit_of_dvd' dvd_rfl h)
  have nC : ∀ c : Om, c ≠ 0 → ¬ q ∣ C c := fun c hc h =>
    hq.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr hc.isUnit))
  have I1 := I
  rw [hdB, hBeq] at I1
  have s1 : q ∣ f l := by
    have key : q ^ j * (2 * f l * A * C ((j : Om) + 1) * derivative q * B1) =
        q ^ j * (q * (derivative (f l) * A * B1 + 2 * f l * derivative A * B1 -
          γ * q ^ (j + 1) * B1 ^ 2 - 2 * f l * A * derivative B1)) := by
      linear_combination (-1 : Om[X]) * I1
    have h := mul_left_cancel₀ hqj key
    have hd : q ∣ 2 * f l * A * C ((j : Om) + 1) * derivative q * B1 := ⟨_, h⟩
    rcases hqp.dvd_or_dvd hd with h1 | h1
    · rcases hqp.dvd_or_dvd h1 with h2 | h2
      · rcases hqp.dvd_or_dvd h2 with h3 | h3
        · rcases hqp.dvd_or_dvd h3 with h4 | h4
          · rcases hqp.dvd_or_dvd h4 with h5 | h5
            · exact (nC 2 two_ne_zero (by rw [show (C 2 : Om[X]) = 2 from map_ofNat C 2]; exact h5)).elim
            · exact h5
          · exact absurd h4 nA
        · exact absurd h3 (nC _ (by exact_mod_cast Nat.succ_ne_zero j))
      · exact absurd h2 nq'
    · exact absurd h1 hqB1
  obtain ⟨f1, hf1⟩ := s1
  have nf1 : ¬ q ∣ f1 := by
    rintro ⟨g, hg⟩
    exact hq.not_isUnit (f_squarefree l hl0 hl1 q ⟨g, by rw [hf1, hg]; ring⟩)
  rw [hf1, derivative_mul] at I1
  have key2 : q ^ (j + 1) * (A * B1 * f1 * derivative q * (2 * C ((j : Om) + 1) - 1)) =
      q ^ (j + 1) * (q * (derivative f1 * A * B1 + 2 * f1 * derivative A * B1 -
        2 * f1 * A * derivative B1 - γ * q ^ j * B1 ^ 2)) := by
    linear_combination (-1 : Om[X]) * I1
  have h := mul_left_cancel₀ (pow_ne_zero (j + 1) hq.ne_zero) key2
  have hd : q ∣ A * B1 * f1 * derivative q * (2 * C ((j : Om) + 1) - 1) := ⟨_, h⟩
  have hc : (2 * C ((j : Om) + 1) - 1 : Om[X]) = C (((2 * j + 1 : ℕ) : Om)) := by
    have e1 : (((2 * j + 1 : ℕ) : Om)) = 2 * ((j : Om) + 1) - 1 := by push_cast; ring
    rw [e1]
    simp only [map_sub, map_mul, map_one, map_ofNat]
  rw [hc] at hd
  rcases hqp.dvd_or_dvd hd with h1 | h1
  · rcases hqp.dvd_or_dvd h1 with h2 | h2
    · rcases hqp.dvd_or_dvd h2 with h3 | h3
      · rcases hqp.dvd_or_dvd h3 with h4 | h4
        · exact nA h4
        · exact hqB1 h4
      · exact nf1 h3
    · exact nq' h2
  · exact nC _ (by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)) h1

theorem num_zero [CharZero Om] (l : Om) (A : Om[X]) (α β : Om)
    (E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X) : A = 0 := by
  by_contra hA
  set m := A.natDegree with hm
  have hc : A.coeff m ≠ 0 := by simpa [hm] using hA
  have hf : f l = X ^ 3 - C (1 + l) * X ^ 2 + C l * X := by
    simp only [f, map_add, map_one]
    ring
  have hf' : derivative (f l) = 3 * X ^ 2 - 2 * (1 + C l) * X + C l := by
    simp only [f, derivative_mul, derivative_X, derivative_sub, derivative_one, derivative_C]
    ring
  have E2 : C 3 * (A * X ^ 2) - C (2 * (1 + l)) * (A * X) + C l * A +
      C 2 * ((derivative A * X) * X ^ 2) - C (2 * (1 + l)) * ((derivative A * X) * X) +
      C (2 * l) * (derivative A * X) = C α + C β * X := by
    rw [← E, hf', hf]
    simp only [map_mul, map_add, map_one, map_ofNat]
    ring
  have hD : ∀ n, (derivative A * X).coeff n = A.coeff n * n := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_mul_X, coeff_derivative]
      push_cast
      ring
  have e := congrArg (fun p => coeff p (m + 2)) E2
  simp only [coeff_add, coeff_sub, coeff_C_mul] at e
  rw [coeff_mul_X_pow, coeff_mul_X_pow, show m + 2 = (m + 1) + 1 by omega, coeff_mul_X,
    coeff_mul_X, hD, hD, hD] at e
  have z1 : A.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have z2 : A.coeff (m + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have z3 : (C α).coeff (m + 1 + 1) = 0 := by rw [coeff_C, if_neg (by omega)]
  have z4 : (X : Om[X]).coeff (m + 1 + 1) = 0 := by rw [coeff_X, if_neg (by omega)]
  rw [z1, z2, z3, z4] at e
  have hne : ((2 * m + 3 : ℕ) : Om) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
  apply hne
  have : A.coeff m * ((2 * m + 3 : ℕ) : Om) = 0 := by
    push_cast
    linear_combination e
  exact (mul_eq_zero.mp this).resolve_left hc

end

end IsogenyEstimate.V.RatFuncDerivDenominator

namespace IsogenyEstimate.V

open Polynomial IsogenyEstimate IsogenyEstimate.V.RatFuncDerivDenominator

theorem V3a_holds : V3a := by
  intro Om _ _ l hl0 hl1 z α β hz
  obtain ⟨A, B, hBm, hcop, rfl⟩ : ∃ A B : Om[X], B.Monic ∧ IsCoprime A B ∧
      z = algebraMap Om[X] (RatFunc Om) A / algebraMap Om[X] (RatFunc Om) B :=
    ⟨z.num, z.denom, z.monic_denom, z.isCoprime_num_denom, z.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective Om
  have hB0 := hBm.ne_zero
  have hB' : algebraMap Om[X] (RatFunc Om) B ≠ 0 := (map_ne_zero_iff _ inj).mpr hB0
  have I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      (C α + C β * X) * B ^ 2 := by
    apply inj
    unfold M at hz
    rw [ratFuncDeriv_div _ _ hB0] at hz
    calc _ = algebraMap Om[X] (RatFunc Om) B ^ 2 *
          (algebraMap Om[X] (RatFunc Om) (derivative (f l)) *
            (algebraMap Om[X] (RatFunc Om) A / algebraMap Om[X] (RatFunc Om) B) +
          2 * algebraMap Om[X] (RatFunc Om) (f l) *
            (algebraMap Om[X] (RatFunc Om) (derivative A * B - A * derivative B) /
              algebraMap Om[X] (RatFunc Om) B ^ 2)) := by
          simp only [map_mul, map_sub, map_add, map_ofNat]
          field_simp
      _ = _ := by
          rw [hz]
          simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
            RatFunc.algebraMap_eq_C]
          ring
  have hB1 := denom_one l hl0 hl1 A B _ hBm hcop I
  subst hB1
  have E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X := by
    simpa using I
  have hA := num_zero l A α β E
  subst hA
  have hγ : C α + C β * X = 0 := by simpa using E.symm
  have ha : α = 0 := by simpa using congrArg (fun p => coeff p 0) hγ
  have hb : β = 0 := by simpa using congrArg (fun p => coeff p 1) hγ
  exact ⟨by simp, ha, hb⟩

end IsogenyEstimate.V
