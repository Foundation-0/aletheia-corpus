import Ising.Shared.Arithmetic.Independence.Conditional
import Ising.PaperI.Isotropic.Series.IsotropicRemarks

/-!
# The jets of the energy and of the pressure in the proof of `thm:indep` (audit INp1, INp4)

`manuscript/ising_obstructions_combined.tex`, proof of Theorem `thm:indep`, l.2361-2368 and
l.2379-2383. With `K = ℂ(z)` embedded in `ℂ((z))`:

* INp1 (l.2361-2368): `𝒰 = -J(3z + (1 - z²)H)`, `𝒰' = -J(3 - 2zH + (1 - z²)H')`
  (`combQX_energy_derivative`), the inversion `H = (-𝒰/J - 3z)/(1 - z²)`,
  `H' = (-𝒰'/J - 3 + 2zH)/(1 - z²)` (`combQX_energy_inv_H`, `combQX_energy_inv_H_deriv`), and
  `K(𝒰, 𝒰') = K(H, H')` (`combQX_energy_field_eq`).
* INp4 (l.2379-2381): `P' = H + 3z/(1 - z²)`, `P'' = H' + 3(1 + z²)/(1 - z²)²`
  (`combQX_pressure_derivative`, `combQX_pressure_derivative_two`) and `K(P', P'') = K(H, H')`
  (`combQX_pressure_field_eq`).

The fields `K(a, b)` are `IntermediateField.adjoin (RatFunc ℂ) {a, b}` inside
`LaurentSeries ℂ` (Mathlib's algebra structure `RatFunc ℂ → LaurentSeries ℂ`, the Laurent
expansion at `0`); the series are the library's `artIndepH`, `artIndepEnergy J`, `artIndepP` in
`ℂ⟦z⟧`. Quotients by `1 - z²` are written with the inverse of the unit `1 - z²` of `ℂ⟦z⟧`.
Everything here is proved.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

/-- The constant coefficient of `1 - z²` is `1`. -/
theorem combQX_constantCoeff_one_sub_X_sq : constantCoeff (1 - X ^ 2 : ℂ⟦X⟧) ≠ 0 := by
  simp

/-- `(1 - z²)(1 - z²)⁻¹ = 1` in `ℂ⟦z⟧`. -/
theorem combQX_one_sub_X_sq_mul_inv : (1 - X ^ 2 : ℂ⟦X⟧) * (1 - X ^ 2 : ℂ⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ combQX_constantCoeff_one_sub_X_sq

/-- `((1 - z²)²)⁻¹ = ((1 - z²)⁻¹)²` in `ℂ⟦z⟧`. -/
theorem combQX_one_sub_X_sq_sq_mul_inv :
    ((1 - X ^ 2 : ℂ⟦X⟧) ^ 2) * ((1 - X ^ 2 : ℂ⟦X⟧) ^ 2)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- The derivative of the constant series `3` vanishes. -/
theorem combQX_derivative_three : PowerSeries.derivative (3 : ℂ⟦X⟧) = 0 := by
  rw [show (3 : ℂ⟦X⟧) = C 3 from (map_ofNat C 3).symm, PowerSeries.derivative_C]

/-- **The derivative of the energy relation** (INp1, l.2363-2364):
`𝒰' = -J(3 - 2zH + (1 - z²)H')` for `𝒰 = -J(3z + (1 - z²)H)`. -/
theorem combQX_energy_derivative (J : ℂ) :
    PowerSeries.derivative (artIndepEnergy J) =
      -(C J * (3 - 2 * X * artIndepH + (1 - X ^ 2) * PowerSeries.derivative artIndepH)) := by
  rw [artIndepEnergy, map_neg, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
    smul_eq_mul, map_add, Derivation.leibniz, Derivation.leibniz,
    artIndep_derivative_one_sub_X_sq, PowerSeries.derivative_X, combQX_derivative_three,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- **Inversion of the energy relation, first line** (INp1, l.2365):
`H = (-𝒰/J - 3z)/(1 - z²)` for `J ≠ 0`. -/
theorem combQX_energy_inv_H (J : ℂ) (hJ : J ≠ 0) :
    artIndepH = (-(C J⁻¹ * artIndepEnergy J) - 3 * X) * (1 - X ^ 2 : ℂ⟦X⟧)⁻¹ := by
  have hJJ : C J⁻¹ * C J = (1 : ℂ⟦X⟧) := by rw [← map_mul, inv_mul_cancel₀ hJ, map_one]
  have h1 : -(C J⁻¹ * artIndepEnergy J) - 3 * X = (1 - X ^ 2) * artIndepH := by
    rw [artIndepEnergy]
    linear_combination (3 * X + (1 - X ^ 2) * artIndepH) * hJJ
  rw [h1]
  linear_combination (-artIndepH) * combQX_one_sub_X_sq_mul_inv

/-- **Inversion of the energy relation, second line** (INp1, l.2366):
`H' = (-𝒰'/J - 3 + 2zH)/(1 - z²)` for `J ≠ 0`. -/
theorem combQX_energy_inv_H_deriv (J : ℂ) (hJ : J ≠ 0) :
    PowerSeries.derivative artIndepH =
      (-(C J⁻¹ * PowerSeries.derivative (artIndepEnergy J)) - 3 + 2 * X * artIndepH) *
        (1 - X ^ 2 : ℂ⟦X⟧)⁻¹ := by
  have hJJ : C J⁻¹ * C J = (1 : ℂ⟦X⟧) := by rw [← map_mul, inv_mul_cancel₀ hJ, map_one]
  have h1 : -(C J⁻¹ * PowerSeries.derivative (artIndepEnergy J)) - 3 + 2 * X * artIndepH =
      (1 - X ^ 2) * PowerSeries.derivative artIndepH := by
    rw [combQX_energy_derivative]
    linear_combination
      (3 - 2 * X * artIndepH + (1 - X ^ 2) * PowerSeries.derivative artIndepH) * hJJ
  rw [h1]
  linear_combination (-PowerSeries.derivative artIndepH) * combQX_one_sub_X_sq_mul_inv

/-- **The first derivative of the pressure** (INp4, l.2380): `P' = H + 3z/(1 - z²)`. -/
theorem combQX_pressure_derivative :
    PowerSeries.derivative artIndepP = artIndepH + 3 * X * (1 - X ^ 2 : ℂ⟦X⟧)⁻¹ := by
  have h := combR_isoRemarks_thetaP
  linear_combination (1 - X ^ 2 : ℂ⟦X⟧)⁻¹ * h +
    (artIndepH - PowerSeries.derivative artIndepP) * combQX_one_sub_X_sq_mul_inv

/-- The multiplied form of the second derivative of the pressure:
`(1 - z²)² P'' = (1 - z²)² H' + 3(1 + z²)`. -/
theorem combQX_pressure_derivative_two_mul :
    (1 - X ^ 2 : ℂ⟦X⟧) ^ 2 * PowerSeries.derivative (PowerSeries.derivative artIndepP) =
      (1 - X ^ 2) ^ 2 * PowerSeries.derivative artIndepH + 3 * (1 + X ^ 2) := by
  have h := congrArg (fun f : ℂ⟦X⟧ ↦ PowerSeries.derivative f) combR_isoRemarks_thetaP
  simp only [map_add, Derivation.leibniz, smul_eq_mul, artIndep_derivative_one_sub_X_sq,
    PowerSeries.derivative_X, combQX_derivative_three] at h
  linear_combination (1 - X ^ 2) * h + 2 * X * combR_isoRemarks_thetaP

/-- **The second derivative of the pressure** (INp4, l.2380):
`P'' = H' + 3(1 + z²)/(1 - z²)²`. -/
theorem combQX_pressure_derivative_two :
    PowerSeries.derivative (PowerSeries.derivative artIndepP) =
      PowerSeries.derivative artIndepH + 3 * (1 + X ^ 2) * ((1 - X ^ 2 : ℂ⟦X⟧) ^ 2)⁻¹ := by
  have h := combQX_pressure_derivative_two_mul
  linear_combination ((1 - X ^ 2 : ℂ⟦X⟧) ^ 2)⁻¹ * h +
    (PowerSeries.derivative artIndepH -
      PowerSeries.derivative (PowerSeries.derivative artIndepP)) *
      combQX_one_sub_X_sq_sq_mul_inv

/-! ## The fields `K(𝒰, 𝒰') = K(H, H') = K(P', P'')` inside `ℂ((z))` -/

/-- The Laurent expansion of a polynomial lies in every intermediate field of
`ℂ((z))/ℂ(z)`. -/
theorem combQX_coe_polynomial_mem (F : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ))
    (P : Polynomial ℂ) : (((P : ℂ⟦X⟧) : LaurentSeries ℂ)) ∈ F := by
  rw [RatFunc.coe_coe]
  exact F.algebraMap_mem _

/-- `z`, as a Laurent series, lies in every intermediate field of `ℂ((z))/ℂ(z)`. -/
theorem combQX_coe_X_mem (F : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ)) :
    (((X : ℂ⟦X⟧) : LaurentSeries ℂ)) ∈ F := by
  have h := combQX_coe_polynomial_mem F Polynomial.X
  rwa [Polynomial.coe_X] at h

/-- Constants, as Laurent series, lie in every intermediate field of `ℂ((z))/ℂ(z)`. -/
theorem combQX_coe_C_mem (F : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ)) (a : ℂ) :
    (((C a : ℂ⟦X⟧) : LaurentSeries ℂ)) ∈ F := by
  have h := combQX_coe_polynomial_mem F (Polynomial.C a)
  rwa [Polynomial.coe_C] at h

/-- `1 - z²`, as a Laurent series, lies in every intermediate field of `ℂ((z))/ℂ(z)`. -/
theorem combQX_coe_one_sub_X_sq_mem (F : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ)) :
    (((1 - X ^ 2 : ℂ⟦X⟧) : LaurentSeries ℂ)) ∈ F := by
  have h := combQX_coe_polynomial_mem F (1 - Polynomial.X ^ 2)
  rwa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] at h

/-- Division by a nonzero series: if `a` and `a b` lie in an intermediate field of
`ℂ((z))/ℂ(z)` and `a ≠ 0`, then so does `b`. -/
theorem combQX_coe_mem_of_mul_mem (F : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ))
    {a b : ℂ⟦X⟧} (ha0 : a ≠ 0) (ha : ((a : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F)
    (hab : ((a * b : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F) : ((b : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F := by
  have ha0' : ((a : ℂ⟦X⟧) : LaurentSeries ℂ) ≠ 0 := by
    rw [ne_eq, ← PowerSeries.coe_zero (R := ℂ)]
    exact fun h ↦ ha0 (HahnSeries.ofPowerSeries_injective h)
  have h : ((b : ℂ⟦X⟧) : LaurentSeries ℂ) =
      (((a : ℂ⟦X⟧) : LaurentSeries ℂ))⁻¹ * ((a * b : ℂ⟦X⟧) : LaurentSeries ℂ) := by
    rw [PowerSeries.coe_mul, ← mul_assoc, inv_mul_cancel₀ ha0', one_mul]
  rw [h]
  exact F.mul_mem (F.inv_mem ha) hab

/-- **`K(𝒰, 𝒰') = K(H, H')`** (INp1, l.2368), as subfields of `ℂ((z))` over `K = ℂ(z)`, for
`J ≠ 0`. -/
theorem combQX_energy_field_eq (J : ℂ) (hJ : J ≠ 0) :
    IntermediateField.adjoin (RatFunc ℂ)
        {((artIndepEnergy J : ℂ⟦X⟧) : LaurentSeries ℂ),
          ((PowerSeries.derivative (artIndepEnergy J) : ℂ⟦X⟧) : LaurentSeries ℂ)} =
      IntermediateField.adjoin (RatFunc ℂ)
        {((artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ),
          ((PowerSeries.derivative artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ)} := by
  have h0 := artIndep_one_sub_X_sq_ne_zero
  have hJJ : C J⁻¹ * C J = (1 : ℂ⟦X⟧) := by rw [← map_mul, inv_mul_cancel₀ hJ, map_one]
  apply le_antisymm
  · -- `𝒰, 𝒰' ∈ K(H, H')`
    set F := IntermediateField.adjoin (RatFunc ℂ)
      {((artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ),
        ((PowerSeries.derivative artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ)} with hF
    have hH : ((artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hH' : ((PowerSeries.derivative artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hX := combQX_coe_X_mem F
    have h1X := combQX_coe_one_sub_X_sq_mem F
    have h3 := combQX_coe_C_mem F 3
    have h2 := combQX_coe_C_mem F 2
    have hCJ := combQX_coe_C_mem F J
    rw [IntermediateField.adjoin_le_iff]
    rintro u (rfl | rfl)
    · have e : artIndepEnergy J = -(C J * (C 3 * X + (1 - X ^ 2) * artIndepH)) := by
        rw [artIndepEnergy, map_ofNat]
      rw [e]
      simp only [PowerSeries.coe_neg, PowerSeries.coe_mul, PowerSeries.coe_add]
      exact F.neg_mem (F.mul_mem hCJ (F.add_mem (F.mul_mem h3 hX) (F.mul_mem h1X hH)))
    · have e : PowerSeries.derivative (artIndepEnergy J) =
          -(C J * (C 3 + -(C 2 * X * artIndepH) +
            (1 - X ^ 2) * PowerSeries.derivative artIndepH)) := by
        rw [combQX_energy_derivative, map_ofNat, map_ofNat]
        ring
      rw [e]
      simp only [PowerSeries.coe_neg, PowerSeries.coe_mul, PowerSeries.coe_add]
      exact F.neg_mem (F.mul_mem hCJ (F.add_mem (F.add_mem h3
        (F.neg_mem (F.mul_mem (F.mul_mem h2 hX) hH))) (F.mul_mem h1X hH')))
  · -- `H, H' ∈ K(𝒰, 𝒰')`
    set F := IntermediateField.adjoin (RatFunc ℂ)
      {((artIndepEnergy J : ℂ⟦X⟧) : LaurentSeries ℂ),
        ((PowerSeries.derivative (artIndepEnergy J) : ℂ⟦X⟧) : LaurentSeries ℂ)} with hF
    have hU : ((artIndepEnergy J : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hU' : ((PowerSeries.derivative (artIndepEnergy J) : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hX := combQX_coe_X_mem F
    have h1X := combQX_coe_one_sub_X_sq_mem F
    have h3 := combQX_coe_C_mem F 3
    have h2 := combQX_coe_C_mem F 2
    have hCJ := combQX_coe_C_mem F J⁻¹
    have hH : ((artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F := by
      refine combQX_coe_mem_of_mul_mem F h0 h1X ?_
      have e : (1 - X ^ 2) * artIndepH = -(C J⁻¹ * artIndepEnergy J) + -(C 3 * X) := by
        rw [artIndepEnergy, map_ofNat]
        linear_combination (-(3 * X + (1 - X ^ 2) * artIndepH)) * hJJ
      rw [e]
      simp only [PowerSeries.coe_neg, PowerSeries.coe_mul, PowerSeries.coe_add]
      exact F.add_mem (F.neg_mem (F.mul_mem hCJ hU)) (F.neg_mem (F.mul_mem h3 hX))
    rw [IntermediateField.adjoin_le_iff]
    rintro u (rfl | rfl)
    · exact hH
    · refine combQX_coe_mem_of_mul_mem F h0 h1X ?_
      have e : (1 - X ^ 2) * PowerSeries.derivative artIndepH =
          -(C J⁻¹ * PowerSeries.derivative (artIndepEnergy J)) + -C 3 +
            C 2 * X * artIndepH := by
        rw [combQX_energy_derivative, map_ofNat, map_ofNat]
        linear_combination
          (-(3 - 2 * X * artIndepH + (1 - X ^ 2) * PowerSeries.derivative artIndepH)) * hJJ
      rw [e]
      simp only [PowerSeries.coe_neg, PowerSeries.coe_mul, PowerSeries.coe_add]
      exact F.add_mem (F.add_mem (F.neg_mem (F.mul_mem hCJ hU')) (F.neg_mem h3))
        (F.mul_mem (F.mul_mem h2 hX) hH)

/-- **`K(P', P'') = K(H, H')`** (INp4, l.2381), as subfields of `ℂ((z))` over `K = ℂ(z)`. -/
theorem combQX_pressure_field_eq :
    IntermediateField.adjoin (RatFunc ℂ)
        {((PowerSeries.derivative artIndepP : ℂ⟦X⟧) : LaurentSeries ℂ),
          ((PowerSeries.derivative (PowerSeries.derivative artIndepP) : ℂ⟦X⟧) :
            LaurentSeries ℂ)} =
      IntermediateField.adjoin (RatFunc ℂ)
        {((artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ),
          ((PowerSeries.derivative artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ)} := by
  have h0 := artIndep_one_sub_X_sq_ne_zero
  have h02 : (1 - X ^ 2 : ℂ⟦X⟧) ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have hP1 : (1 - X ^ 2 : ℂ⟦X⟧) * PowerSeries.derivative artIndepP =
      C 3 * X + (1 - X ^ 2) * artIndepH := by
    rw [combR_isoRemarks_thetaP, map_ofNat]
  have hP2 : (1 - X ^ 2 : ℂ⟦X⟧) ^ 2 * PowerSeries.derivative (PowerSeries.derivative artIndepP) =
      (1 - X ^ 2) * ((1 - X ^ 2) * PowerSeries.derivative artIndepH) + C 3 * (1 + X * X) := by
    rw [combQX_pressure_derivative_two_mul, map_ofNat]
    ring
  apply le_antisymm
  · set F := IntermediateField.adjoin (RatFunc ℂ)
      {((artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ),
        ((PowerSeries.derivative artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ)} with hF
    have hH : ((artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hH' : ((PowerSeries.derivative artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hX := combQX_coe_X_mem F
    have h1X := combQX_coe_one_sub_X_sq_mem F
    have h3 := combQX_coe_C_mem F 3
    have h1 := combQX_coe_C_mem F 1
    have h1X2 : (((1 - X ^ 2 : ℂ⟦X⟧) ^ 2 : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F := by
      rw [pow_two, PowerSeries.coe_mul]
      exact F.mul_mem h1X h1X
    rw [IntermediateField.adjoin_le_iff]
    rintro u (rfl | rfl)
    · refine combQX_coe_mem_of_mul_mem F h0 h1X ?_
      rw [hP1]
      simp only [PowerSeries.coe_mul, PowerSeries.coe_add]
      exact F.add_mem (F.mul_mem h3 hX) (F.mul_mem h1X hH)
    · refine combQX_coe_mem_of_mul_mem F h02 h1X2 ?_
      rw [hP2, ← map_one (C (R := ℂ))]
      simp only [PowerSeries.coe_mul, PowerSeries.coe_add]
      exact F.add_mem (F.mul_mem h1X (F.mul_mem h1X hH'))
        (F.mul_mem h3 (F.add_mem h1 (F.mul_mem hX hX)))
  · set F := IntermediateField.adjoin (RatFunc ℂ)
      {((PowerSeries.derivative artIndepP : ℂ⟦X⟧) : LaurentSeries ℂ),
        ((PowerSeries.derivative (PowerSeries.derivative artIndepP) : ℂ⟦X⟧) :
          LaurentSeries ℂ)} with hF
    have hP : ((PowerSeries.derivative artIndepP : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hP' : ((PowerSeries.derivative (PowerSeries.derivative artIndepP) : ℂ⟦X⟧) :
        LaurentSeries ℂ) ∈ F := IntermediateField.subset_adjoin _ _ (by simp)
    have hX := combQX_coe_X_mem F
    have h1X := combQX_coe_one_sub_X_sq_mem F
    have h3 := combQX_coe_C_mem F 3
    have h1 := combQX_coe_C_mem F 1
    have h1X2 : (((1 - X ^ 2 : ℂ⟦X⟧) ^ 2 : ℂ⟦X⟧) : LaurentSeries ℂ) ∈ F := by
      rw [pow_two, PowerSeries.coe_mul]
      exact F.mul_mem h1X h1X
    rw [IntermediateField.adjoin_le_iff]
    rintro u (rfl | rfl)
    · refine combQX_coe_mem_of_mul_mem F h0 h1X ?_
      have e : (1 - X ^ 2) * artIndepH =
          (1 - X ^ 2) * PowerSeries.derivative artIndepP + -(C 3 * X) := by
        rw [hP1]
        ring
      rw [e]
      simp only [PowerSeries.coe_neg, PowerSeries.coe_mul, PowerSeries.coe_add]
      exact F.add_mem (F.mul_mem h1X hP) (F.neg_mem (F.mul_mem h3 hX))
    · refine combQX_coe_mem_of_mul_mem F h02 h1X2 ?_
      have e : (1 - X ^ 2) ^ 2 * PowerSeries.derivative artIndepH =
          (1 - X ^ 2) * (1 - X ^ 2) *
            PowerSeries.derivative (PowerSeries.derivative artIndepP) +
            -(C 3 * (C 1 + X * X)) := by
        rw [map_one]
        linear_combination (-1 : ℂ⟦X⟧) * hP2
      rw [e]
      simp only [PowerSeries.coe_neg, PowerSeries.coe_mul, PowerSeries.coe_add]
      exact F.add_mem (F.mul_mem (F.mul_mem h1X h1X) hP')
        (F.neg_mem (F.mul_mem h3 (F.add_mem h1 (F.mul_mem hX hX))))

end

end Ising3D
