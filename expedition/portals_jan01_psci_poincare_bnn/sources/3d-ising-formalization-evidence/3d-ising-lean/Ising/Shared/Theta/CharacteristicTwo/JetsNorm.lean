import Ising.Shared.Theta.Series.Field
import Ising.Shared.Theta.CharacteristicTwo.Coeffs

/-!
# Stage E1 (tools): normalised Taylor series in `F₂((z))` and abstract jet extraction

Tools for stage E1 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`), in
`Ω = F₂((z))` over `k = F₂(z)`.

* `modTwoJetsNorm x = x(z + t)/x(z) ∈ Ω[[t]]`, the normalised Taylor shift of a Laurent series
  (`modTwoLaurentTaylor` divided by `x`). It is multiplicative (`modTwoJetsNorm_mul`,
  `modTwoJetsNorm_pow`), equal to `modTwoNormTaylor` on power series (`modTwoJetsNorm_coe`), and
  `modTwoJetsNorm_X`, `modTwoJetsNorm_one_add_X` compute it on `z` and `1 + z`.
* `modTwoJets_chain`: the chain rule `modTwo_hasse_subst` in normalised form,
  `ν(f ∘ g) = Σ_j C_j σ^j` with `σ = ν(g) - 1` and
  `C_j = ((q^j ∂^{[j]} f) ∘ g)/(f ∘ g)` (`modTwoJetsC`).
* `modTwoJets_forward`, `modTwoJets_backward`: abstract jet extraction. If `ν_W = L(σ)`,
  `σ = ν_g - 1` and `ν_g · (ν_W⁸ N₁⁴) = B` with `N₁`, `B` defined over `M`, then the first `N`
  coefficients of `ν_W` lie in `M` if and only if those of `L` do (the backward direction needs
  the linear coefficient of `σ` to be a unit and uses the compositional inverse of `σ`).
-/

open PowerSeries

namespace Ising3D

/-! ## The normalised Taylor shift on Laurent series -/

/-- The normalised Taylor shift `x(z + t)/x(z) ∈ Ω[[t]]` of a Laurent series `x ∈ Ω = F₂((z))`
(`modTwoLaurentTaylor` divided by `x`); it is multiplicative, and on power series it is
`modTwoNormTaylor`. -/
noncomputable def modTwoJetsNorm (x : LaurentSeries (ZMod 2)) :
    PowerSeries (LaurentSeries (ZMod 2)) :=
  modTwoLaurentTaylor x * C x⁻¹

/-- On power series the normalised Taylor shift is the generating series of the normalised
jets. -/
theorem modTwoJetsNorm_coe (f : (ZMod 2)⟦X⟧) :
    modTwoJetsNorm (HahnSeries.ofPowerSeries ℤ (ZMod 2) f) = modTwoNormTaylor f := by
  refine PowerSeries.ext fun j ↦ ?_
  rw [modTwoJetsNorm, coeff_mul_C, modTwoLaurentTaylor_coeff_coe, modTwoNormTaylor, coeff_mk,
    modTwoJet, div_eq_mul_inv]

/-- The normalised Taylor shift is multiplicative: `(xy)(z+t)/(xy)(z)` is the product of the
normalised shifts of `x` and `y`. -/
theorem modTwoJetsNorm_mul (x y : LaurentSeries (ZMod 2)) :
    modTwoJetsNorm (x * y) = modTwoJetsNorm x * modTwoJetsNorm y := by
  rw [modTwoJetsNorm, modTwoJetsNorm, modTwoJetsNorm, map_mul, mul_inv, map_mul]
  ring

/-- The normalised Taylor shift commutes with powers. -/
theorem modTwoJetsNorm_pow (x : LaurentSeries (ZMod 2)) (k : ℕ) :
    modTwoJetsNorm (x ^ k) = modTwoJetsNorm x ^ k := by
  rw [modTwoJetsNorm, modTwoJetsNorm, map_pow, ← inv_pow, map_pow, mul_pow]

/-- The normalised Taylor shift of a nonzero Laurent series has constant coefficient `1`. -/
theorem modTwoJetsNorm_constantCoeff {x : LaurentSeries (ZMod 2)} (hx : x ≠ 0) :
    constantCoeff (modTwoJetsNorm x) = 1 := by
  rw [modTwoJetsNorm, map_mul, modTwoLaurentTaylor_constantCoeff, constantCoeff_C,
    mul_inv_cancel₀ hx]

/-- The normalised Taylor series of a nonzero power series has constant coefficient `1`. -/
theorem modTwoJets_normTaylor_constantCoeff {f : (ZMod 2)⟦X⟧} (hf : f ≠ 0) :
    constantCoeff (modTwoNormTaylor f) = 1 := by
  rw [← modTwoJetsNorm_coe]
  refine modTwoJetsNorm_constantCoeff fun h0 ↦ hf ?_
  exact HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)

/-- The normalised Taylor shift of `z` is `1 + t/z`. -/
theorem modTwoJetsNorm_X :
    modTwoJetsNorm (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) =
      1 + C (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X := by
  have hT : HahnSeries.single (1 : ℤ) (1 : ZMod 2) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have h1 : C (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) *
      C (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ =
        (1 : PowerSeries (LaurentSeries (ZMod 2))) := by
    rw [← map_mul, mul_inv_cancel₀ hT, map_one]
  rw [modTwoJetsNorm, ← HahnSeries.ofPowerSeries_X, modTwoLaurentTaylor_coe, hasseObsTaylor_X,
    map_add, PowerSeries.map_C, PowerSeries.map_X, HahnSeries.ofPowerSeries_X]
  linear_combination h1

/-- `1 + z` is a nonzero Laurent series. -/
theorem modTwoJets_one_add_ne_zero :
    (1 : LaurentSeries (ZMod 2)) + HahnSeries.single (1 : ℤ) (1 : ZMod 2) ≠ 0 :=
  (modTwo_order_add_eq_left one_ne_zero (Or.inr (by
    rw [HahnSeries.order_one, HahnSeries.order_single one_ne_zero]
    exact zero_lt_one))).1

/-- The normalised Taylor shift of `1 + z` is `1 + t/(1 + z)`. -/
theorem modTwoJetsNorm_one_add_X :
    modTwoJetsNorm (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) =
      1 + C (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X := by
  have h1 : C (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) *
      C (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ =
        (1 : PowerSeries (LaurentSeries (ZMod 2))) := by
    rw [← map_mul, mul_inv_cancel₀ modTwoJets_one_add_ne_zero, map_one]
  rw [modTwoJetsNorm, map_add modTwoLaurentTaylor, map_one, ← HahnSeries.ofPowerSeries_X,
    modTwoLaurentTaylor_coe, hasseObsTaylor_X, map_add, PowerSeries.map_C, PowerSeries.map_X,
    HahnSeries.ofPowerSeries_X]
  rw [map_add, map_one] at h1
  linear_combination h1

/-! ## The chain rule in normalised form -/

/-- The coefficients `C_j = ((q^j ∂^{[j]} f) ∘ g)/(f ∘ g) ∈ F₂((z))` of the normalised chain
rule: `(f ∘ g)(z + t)/(f ∘ g)(z) = Σ_j C_j σ^j` with `σ = g(z + t)/g(z) - 1`. -/
noncomputable def modTwoJetsC (f g : (ZMod 2)⟦X⟧) (j : ℕ) : LaurentSeries (ZMod 2) :=
  HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X ^ j * hasseObsDeriv j f) g) /
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp f g)

/-- The Taylor increment of a nonzero power series `g`, in `F₂((z))[[t]]`:
`g(z + t) - g(z) = g(z) σ` with `σ = g(z + t)/g(z) - 1`. -/
theorem modTwoJets_taylor_sub (g : (ZMod 2)⟦X⟧) (hg0 : g ≠ 0) :
    PowerSeries.map (HahnSeries.ofPowerSeries ℤ (ZMod 2)) (hasseObsTaylor g - C g) =
      C (HahnSeries.ofPowerSeries ℤ (ZMod 2) g) * (modTwoNormTaylor g - 1) := by
  have hne : HahnSeries.ofPowerSeries ℤ (ZMod 2) g ≠ 0 := fun h0 ↦
    hg0 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
  have h1 : C (HahnSeries.ofPowerSeries ℤ (ZMod 2) g) *
      C (HahnSeries.ofPowerSeries ℤ (ZMod 2) g)⁻¹ =
        (1 : PowerSeries (LaurentSeries (ZMod 2))) := by
    rw [← map_mul, mul_inv_cancel₀ hne, map_one]
  rw [map_sub, PowerSeries.map_C, ← modTwoLaurentTaylor_coe, ← modTwoJetsNorm_coe,
    modTwoJetsNorm]
  linear_combination (-(modTwoLaurentTaylor (HahnSeries.ofPowerSeries ℤ (ZMod 2) g))) * h1

/-- **Chain rule in normalised form**: for `g(0) = 0`, `g ≠ 0`,
`(f ∘ g)(z + t)/(f ∘ g)(z) = Σ_j C_j σ^j`, `σ = g(z + t)/g(z) - 1`,
`C_j = ((q^j ∂^{[j]} f) ∘ g)/(f ∘ g)` (the chain rule `modTwo_hasse_subst` divided by
`f ∘ g`). -/
theorem modTwoJets_chain (f g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (hg0 : g ≠ 0) :
    modTwoNormTaylor (modTwoComp f g) =
      (PowerSeries.mk (modTwoJetsC f g)).subst (modTwoNormTaylor g - 1) := by
  have hσ : constantCoeff (modTwoNormTaylor g - 1) = 0 := by
    rw [map_sub, modTwoJets_normTaylor_constantCoeff hg0, map_one, sub_self]
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  have hφX : φ X = HahnSeries.ofPowerSeries ℤ (ZMod 2) g := by
    rw [hφ, modTwoComp, PowerSeries.subst_X (HasSubst.of_constantCoeff_zero' hg)]
  refine PowerSeries.ext fun n ↦ ?_
  rw [modTwo_coeff_subst _ _ hσ, modTwoNormTaylor, coeff_mk, modTwoJet,
    modTwo_hasse_subst f g hg n, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, ← coeff_map, map_pow (PowerSeries.map _), modTwoJets_taylor_sub g hg0, mul_pow,
    ← map_pow C, coeff_C_mul, coeff_mk, modTwoJetsC, ← hφ, ← hφ, ← hφ, map_mul φ, map_pow φ,
    hφX]
  ring

/-! ## Truncated membership: auxiliary closure properties -/

/-- Truncated membership is closed under differences. -/
theorem modTwoJets_coeffsIn_sub
    {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))} {N : ℕ}
    {F G : PowerSeries (LaurentSeries (ZMod 2))} (hF : modTwoCoeffsIn M N F)
    (hG : modTwoCoeffsIn M N G) : modTwoCoeffsIn M N (F - G) := by
  intro i hi
  rw [map_sub]
  exact sub_mem (hF i hi) (hG i hi)

/-- The series `1 + a t` with `a ∈ M` has all its coefficients in `M`. -/
theorem modTwoJets_coeffsIn_linear
    {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))} {N : ℕ}
    {a : LaurentSeries (ZMod 2)} (ha : a ∈ M) : modTwoCoeffsIn M N (1 + C a * X) := by
  intro i _
  rw [map_add, coeff_one, coeff_C_mul, coeff_X]
  refine add_mem ?_ (mul_mem ha ?_)
  · split_ifs
    · exact one_mem M
    · exact zero_mem M
  · split_ifs
    · exact one_mem M
    · exact zero_mem M

/-- The Laurent series `z` lies in every intermediate field of `F₂((z))/F₂(z)`. -/
theorem modTwoJets_single_mem
    (M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) :
    HahnSeries.single (1 : ℤ) (1 : ZMod 2) ∈ M :=
  modTwo_algebraMap_X ▸ M.algebraMap_mem _

/-- In characteristic two the square of a series whose first `⌈N/2⌉` coefficients lie in `M`
has its first `N` coefficients in `M`. -/
theorem modTwoJets_coeffsIn_sq
    {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))} {N : ℕ}
    {F : PowerSeries (LaurentSeries (ZMod 2))} (hF : modTwoCoeffsIn M ((N + 1) / 2) F) :
    modTwoCoeffsIn M N (F ^ 2) := by
  have hchar := modTwo_laurent_charP
  intro i hi
  rw [modTwo_coeff_sq]
  split_ifs with hd
  · exact pow_mem (hF _ (by omega)) 2
  · exact zero_mem M

/-! ## Abstract jet extraction -/

/-- From the gauge relation `ν_g · (ν_W⁸ N₁⁴) = B`: if the first `N` coefficients of `ν_W⁸`,
`N₁` and `B` lie in `M`, so do those of `σ = ν_g - 1`. -/
theorem modTwoJets_sigma_coeffsIn
    {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))} {N : ℕ}
    {νW νg N1 B : PowerSeries (LaurentSeries (ZMod 2))} (hW : constantCoeff νW = 1)
    (h1 : constantCoeff N1 = 1) (hrel : νg * (νW ^ 8 * N1 ^ 4) = B)
    (hN1 : modTwoCoeffsIn M N N1) (hB : modTwoCoeffsIn M N B)
    (h8 : modTwoCoeffsIn M N (νW ^ 8)) : modTwoCoeffsIn M N (νg - 1) := by
  have hone : constantCoeff (νW ^ 8 * N1 ^ 4) = ((1 : (LaurentSeries (ZMod 2))ˣ) :
      LaurentSeries (ZMod 2)) := by
    rw [map_mul, map_pow, map_pow, hW, h1, one_pow, one_pow, mul_one, Units.val_one]
  have hinv := mul_invOfUnit (νW ^ 8 * N1 ^ 4) 1 hone
  have hνg : νg = B * invOfUnit (νW ^ 8 * N1 ^ 4) 1 := by
    rw [← hrel, mul_assoc, hinv, mul_one]
  have hP : modTwoCoeffsIn M N (νW ^ 8 * N1 ^ 4) :=
    modTwoCoeffsIn_mul h8 (modTwoCoeffsIn_pow hN1 4)
  rw [hνg]
  exact modTwoJets_coeffsIn_sub (modTwoCoeffsIn_mul hB (modTwoCoeffsIn_of_mul_eq_one hP hinv))
    modTwoCoeffsIn_one

/-- **Abstract jet extraction, forward direction.** Let `ν_W = L(σ)`, `σ = ν_g - 1`, and
`ν_g · (ν_W⁸ N₁⁴) = B` with `N₁`, `B` over `M`. If the first `N` coefficients of `L` lie in
`M`, so do those of `ν_W`: modulo `t^N` the series `ν_W⁸` only involves `ν_W` modulo
`t^{⌈N/2⌉}` (induction on `N`). -/
theorem modTwoJets_forward
    {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
    {νW νg L N1 B : PowerSeries (LaurentSeries (ZMod 2))} (hW : constantCoeff νW = 1)
    (hg : constantCoeff νg = 1) (h1 : constantCoeff N1 = 1)
    (hsub : νW = (L.subst (νg - 1) : PowerSeries (LaurentSeries (ZMod 2))))
    (hrel : νg * (νW ^ 8 * N1 ^ 4) = B) (hN1 : ∀ N, modTwoCoeffsIn M N N1)
    (hB : ∀ N, modTwoCoeffsIn M N B) (N : ℕ) (hL : modTwoCoeffsIn M N L) :
    modTwoCoeffsIn M N νW := by
  have hσ0 : constantCoeff (νg - 1) = 0 := by rw [map_sub, hg, map_one, sub_self]
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 2 with hN | hN
    · intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0, coeff_zero_eq_constantCoeff_apply, hW]
      exact one_mem M
    · have hhalf : modTwoCoeffsIn M ((N + 1) / 2) νW :=
        ih ((N + 1) / 2) (by omega) (modTwoCoeffsIn_mono (by omega) hL)
      have h8 : modTwoCoeffsIn M N (νW ^ 8) := by
        rw [show νW ^ 8 = (νW ^ 2) ^ 4 by ring]
        exact modTwoCoeffsIn_pow (modTwoJets_coeffsIn_sq hhalf) 4
      have hσ := modTwoJets_sigma_coeffsIn hW h1 hrel (hN1 N) (hB N) h8
      have hsubst := modTwoCoeffsIn_subst hσ0 hL hσ
      rwa [← hsub] at hsubst

/-- **Abstract jet extraction, backward direction.** In the situation of
`modTwoJets_forward`, if moreover the linear coefficient of `σ` is a unit, then conversely the
first `N` coefficients of `L` lie in `M` as soon as those of `ν_W` do: `L = ν_W ∘ σ⁻¹`
(compositional inverse). -/
theorem modTwoJets_backward
    {M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
    {νW νg L N1 B : PowerSeries (LaurentSeries (ZMod 2))} (hW : constantCoeff νW = 1)
    (hg : constantCoeff νg = 1) (h1 : constantCoeff N1 = 1)
    (hsub : νW = (L.subst (νg - 1) : PowerSeries (LaurentSeries (ZMod 2))))
    (hrel : νg * (νW ^ 8 * N1 ^ 4) = B) (hN1 : ∀ N, modTwoCoeffsIn M N N1)
    (hB : ∀ N, modTwoCoeffsIn M N B) (hunit : IsUnit (coeff 1 (νg - 1))) (N : ℕ)
    (hνW : modTwoCoeffsIn M N νW) : modTwoCoeffsIn M N L := by
  have hσ0 : constantCoeff (νg - 1) = 0 := by rw [map_sub, hg, map_one, sub_self]
  have hσ := modTwoJets_sigma_coeffsIn hW h1 hrel (hN1 N) (hB N) (modTwoCoeffsIn_pow hνW 8)
  have hτ := modTwoCoeffsIn_substInv hσ0 hunit hσ
  have hτ0 : constantCoeff ((νg - 1).substInvOfIsUnit hunit) = 0 :=
    constantCoeff_substInvOfIsUnit _ _
  have hL : (νW.subst ((νg - 1).substInvOfIsUnit hunit) :
      PowerSeries (LaurentSeries (ZMod 2))) = L := by
    rw [hsub, subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hσ0)
      (HasSubst.of_constantCoeff_zero' hτ0), subst_substInvOfIsUnit_right _ hσ0 hunit, X_subst]
  rw [← hL]
  exact modTwoCoeffsIn_subst hτ0 hνW hτ

end Ising3D
