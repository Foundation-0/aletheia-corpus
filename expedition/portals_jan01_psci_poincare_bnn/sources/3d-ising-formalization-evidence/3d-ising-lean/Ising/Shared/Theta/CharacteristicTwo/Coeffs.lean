import Ising.Shared.Theta.Series.Definitions
import Ising.Shared.Theta.CharacteristicTwo.Taylor

/-!
# Stage C3: truncated membership of coefficients in a subfield

Stage C3 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`): the property
`modTwoCoeffsIn M N F` ("the first `N` coefficients of `F` lie in `M`") is closed under

* sums, products and powers (`modTwoCoeffsIn_add`, `modTwoCoeffsIn_mul`, `modTwoCoeffsIn_pow`),
  and it is monotone in `N` (`modTwoCoeffsIn_mono`);
* inverses: `modTwoCoeffsIn_of_mul_eq_one` (any `G` with `F G = 1`) and `modTwoCoeffsIn_inv`
  (`PowerSeries.invOfUnit F 1`), by the recursion
  `G_{k+1} = -F₀⁻¹ Σ_{a ≥ 1} F_a G_{k+1-a}`;
* odd roots (`modTwoCoeffsIn_of_pow_odd`): for `c = 2k + 1`, `F = F^c · (F²)^{-k}`, and the
  first `N` coefficients of `F² = Σ F_i² t^{2i}` only involve the first `⌈N/2⌉` coefficients of
  `F` (induction on `N`);
* substitution (`modTwoCoeffsIn_subst`): `[tⁱ] F(S) = Σ_{d ≤ i} F_d [tⁱ] Sᵈ`;
* compositional inversion (`modTwoCoeffsIn_substInv`): if `T(S(t)) = t` then
  `T_i σ₁ⁱ = [tⁱ] t - Σ_{d < i} T_d [tⁱ] Sᵈ`, a triangular recursion with unit diagonal `σ₁ⁱ`.
-/

open PowerSeries

namespace Ising3D

/-- Truncated membership is monotone in the truncation order. -/
theorem modTwoCoeffsIn_mono {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
    {N N' : ℕ} {F : PowerSeries (LaurentSeries (ZMod 2))} (h : N' ≤ N)
    (hF : modTwoCoeffsIn M N F) : modTwoCoeffsIn M N' F :=
  fun i hi ↦ hF i (lt_of_lt_of_le hi h)

/-- The constant series `1` has all its coefficients in `M`. -/
theorem modTwoCoeffsIn_one {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
    {N : ℕ} : modTwoCoeffsIn M N 1 := by
  intro i _
  rw [coeff_one]
  split_ifs
  · exact one_mem M
  · exact zero_mem M

/-- Truncated membership is closed under sums. -/
theorem modTwoCoeffsIn_add {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
    {N : ℕ} {F G : PowerSeries (LaurentSeries (ZMod 2))} (hF : modTwoCoeffsIn M N F)
    (hG : modTwoCoeffsIn M N G) : modTwoCoeffsIn M N (F + G) := by
  intro i hi
  rw [map_add]
  exact add_mem (hF i hi) (hG i hi)

/-- Truncated membership is closed under products. -/
theorem modTwoCoeffsIn_mul {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
    {N : ℕ} {F G : PowerSeries (LaurentSeries (ZMod 2))} (hF : modTwoCoeffsIn M N F)
    (hG : modTwoCoeffsIn M N G) : modTwoCoeffsIn M N (F * G) := by
  intro i hi
  rw [coeff_mul]
  refine sum_mem fun p hp ↦ ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact mul_mem (hF _ (by omega)) (hG _ (by omega))

/-- Truncated membership is closed under powers. -/
theorem modTwoCoeffsIn_pow {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
    {N : ℕ} {F : PowerSeries (LaurentSeries (ZMod 2))} (hF : modTwoCoeffsIn M N F) (k : ℕ) :
    modTwoCoeffsIn M N (F ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact modTwoCoeffsIn_one
  | succ k ih => rw [pow_succ]; exact modTwoCoeffsIn_mul ih hF

/-- Truncated membership passes to any inverse: if `F G = 1` and the first `N` coefficients of
`F` lie in `M`, so do those of `G` (`G₀ = F₀⁻¹` and `G_{k+1} = -F₀⁻¹ Σ_{a ≥ 1} F_a G_{k+1-a}`).
-/
theorem modTwoCoeffsIn_of_mul_eq_one
    {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))} {N : ℕ}
    {F G : PowerSeries (LaurentSeries (ZMod 2))} (hF : modTwoCoeffsIn M N F)
    (hFG : F * G = 1) : modTwoCoeffsIn M N G := by
  have h0 : coeff 0 F * coeff 0 G = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, ← map_mul, hFG,
      map_one]
  have hF0 : coeff 0 F ≠ 0 := left_ne_zero_of_mul_eq_one h0
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | k
    · rw [eq_inv_of_mul_eq_one_right h0]
      exact inv_mem (hF 0 hi)
    · have h := congrArg (coeff (k + 1)) hFG
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_one] at h
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h
      have hk : coeff (k + 1) G =
          -(∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff (p.1 + 1) F * coeff p.2 G) /
            coeff 0 F := by
        rw [eq_div_iff hF0, mul_comm, eq_neg_iff_add_eq_zero]
        exact h
      rw [hk]
      refine div_mem (neg_mem (sum_mem fun p hp ↦ ?_)) (hF 0 (by omega))
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      exact mul_mem (hF _ (by omega)) (ih _ (by omega) (by omega))

/-- Truncated membership is closed under inverses of series with constant coefficient `1`. -/
theorem modTwoCoeffsIn_inv {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
    {N : ℕ} {F : PowerSeries (LaurentSeries (ZMod 2))} (h1 : constantCoeff F = 1)
    (hF : modTwoCoeffsIn M N F) : modTwoCoeffsIn M N (PowerSeries.invOfUnit F 1) :=
  modTwoCoeffsIn_of_mul_eq_one hF (mul_invOfUnit F 1 (by rw [h1, Units.val_one]))

/-- Truncated membership is closed under odd roots: if `F(0) = 1`, `c` odd and the first `N`
coefficients of `F^c` lie in `M`, so do those of `F`. -/
theorem modTwoCoeffsIn_of_pow_odd
    {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))} {N c : ℕ}
    {F : PowerSeries (LaurentSeries (ZMod 2))} (h1 : constantCoeff F = 1) (hc : Odd c)
    (hF : modTwoCoeffsIn M N (F ^ c)) : modTwoCoeffsIn M N F := by
  have hchar : CharP (LaurentSeries (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (LaurentSeries (ZMod 2))).injective 2
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 2 with hN | hN
    · intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0, coeff_zero_eq_constantCoeff_apply, h1]
      exact one_mem M
    · have hhalf : modTwoCoeffsIn M ((N + 1) / 2) F :=
        ih ((N + 1) / 2) (by omega) (modTwoCoeffsIn_mono (by omega) hF)
      have hsq : modTwoCoeffsIn M N (F ^ 2) := by
        intro i hi
        rw [modTwo_coeff_sq]
        split_ifs with hd
        · exact pow_mem (hhalf _ (by omega)) 2
        · exact zero_mem M
      obtain ⟨k, rfl⟩ := hc
      have hone : constantCoeff ((F ^ 2) ^ k) = ((1 : (LaurentSeries (ZMod 2))ˣ) :
          LaurentSeries (ZMod 2)) := by
        rw [map_pow, map_pow, h1, one_pow, one_pow, Units.val_one]
      have hFk : F = F ^ (2 * k + 1) * invOfUnit ((F ^ 2) ^ k) 1 := by
        rw [pow_succ, pow_mul, mul_right_comm, mul_invOfUnit _ 1 hone, one_mul]
      rw [hFk]
      exact modTwoCoeffsIn_mul hF
        (modTwoCoeffsIn_of_mul_eq_one (modTwoCoeffsIn_pow hsq k) (mul_invOfUnit _ 1 hone))

/-- Truncated membership is closed under substitution of a series without constant term. -/
theorem modTwoCoeffsIn_subst
    {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))} {N : ℕ}
    {F S : PowerSeries (LaurentSeries (ZMod 2))} (hS0 : constantCoeff S = 0)
    (hF : modTwoCoeffsIn M N F) (hS : modTwoCoeffsIn M N S) :
    modTwoCoeffsIn M N (F.subst S : PowerSeries (LaurentSeries (ZMod 2))) := by
  intro i hi
  rw [modTwo_coeff_subst F S hS0]
  refine sum_mem fun d hd ↦ mul_mem (hF d ?_) (modTwoCoeffsIn_pow hS d i hi)
  have := Finset.mem_range.mp hd
  omega

/-- Truncated membership is closed under compositional inversion (`S = σ₁ t + …`, `σ₁ ∈ M`
nonzero). -/
theorem modTwoCoeffsIn_substInv
    {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))} {N : ℕ}
    {S : PowerSeries (LaurentSeries (ZMod 2))} (hS0 : constantCoeff S = 0)
    (hS1 : IsUnit (coeff 1 S)) (hS : modTwoCoeffsIn M N S) :
    modTwoCoeffsIn M N (S.substInvOfIsUnit hS1) := by
  have hTS : ((S.substInvOfIsUnit hS1).subst S : PowerSeries (LaurentSeries (ZMod 2))) = X :=
    subst_substInvOfIsUnit_left S hS0 hS1
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_substInvOfIsUnit]
      exact zero_mem M
    · have h := congrArg (coeff i) hTS
      rw [modTwo_coeff_subst _ S hS0, Finset.sum_range_succ, modTwo_coeff_pow_self S hS0] at h
      have hne : coeff 1 S ^ i ≠ 0 := pow_ne_zero i hS1.ne_zero
      have hi' : coeff i (S.substInvOfIsUnit hS1) =
          (coeff i (X : PowerSeries (LaurentSeries (ZMod 2))) -
            ∑ d ∈ Finset.range i, coeff d (S.substInvOfIsUnit hS1) * coeff i (S ^ d)) /
              coeff 1 S ^ i := by
        rw [eq_div_iff hne, ← h]
        ring
      rw [hi']
      refine div_mem (sub_mem ?_ (sum_mem fun d hd ↦ ?_)) (pow_mem (hS 1 (by omega)) i)
      · rw [coeff_X]
        split_ifs
        · exact one_mem M
        · exact zero_mem M
      · have hd' := Finset.mem_range.mp hd
        exact mul_mem (ih d hd' (by omega)) (modTwoCoeffsIn_pow hS d i hi)

end Ising3D
