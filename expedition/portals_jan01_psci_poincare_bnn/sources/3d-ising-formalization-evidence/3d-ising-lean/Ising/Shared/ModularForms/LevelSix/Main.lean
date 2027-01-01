import Ising.Shared.ModularForms.LevelSix.Compare

/-!
# Proposition 4.1: the level-six Euler-product bridge

Let `Φ` be the lattice return product of the simple cubic lattice (`cubicPhi`),
`E(q) = ∏ (1 - qⁿ)` and `D(q) = ∏ (1 - qⁿ)^{n²}` (`bridgeEta`, `bridgeDq`). With
`v = s (E(s²) E(s¹²) / (E(s⁴) E(s⁶)))⁶` and `κ = v + v⁻¹`, Proposition 4.1 states

`κ Φ(1/κ) = s⁻¹ D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)`.

This file proves it, without modular forms, in the following forms.

* `bridge_prop41_q` (variable `q = s²`, over `ℚ`):
  `(1 + g) Φ₁(g/(1 + g)²) = w̃ D(q²)⁸ D(q⁶)²⁴ / (D(q)⁴ D(q³)¹²)`, where `Φ(t) = Φ₁(t²)`,
  `w̃ = (E(q) E(q⁶) / (E(q²) E(q³)))⁶` and `g = q w̃²`;
* `bridge_prop41` (variable `s`, power series over `ℚ`):
  `(1 + v²) Φ(v/(1 + v²)) = w D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)` with `w = v/s`;
* `bridge_inv_kappa`, `bridge_prop41_laurent` (Laurent series over `ℚ`): `1/κ = v/(1 + v²)` and
  `κ Φ(1/κ) = s⁻¹ D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)`;
* `bridge_prop41_int` (power series over `ℤ`): for every `ν ∈ ℤ⟦s⟧` with
  `ν (E(s⁴) E(s⁶))⁶ = (E(s²) E(s¹²))⁶`, with `v = s ν`,
  `(1 + v²) Φ(v/(1 + v²)) D(s²)⁴ D(s⁶)¹² = ν D(s⁴)⁸ D(s¹²)²⁴`;
  `bridge_nu_map` (the image of such a `ν` in `ℚ⟦s⟧` is `w`), `bridgeWInt`, `bridge_WInt_spec`,
  `bridge_WInt_map`, `bridge_nu_unique` (existence and uniqueness of `ν`) and
  `bridge_prop41_int_WInt`.

The proof pulls both sides of the `q`-form back along the mirror map `q(h)`
(`IsingNonDFinite.BridgeCompare`), where they satisfy the same first-order equation, and uses
that the pull-back is injective.
-/

open PowerSeries

namespace Ising3D

/-! ### The variable `q` -/

/-- The common logarithmic derivative `½ (1 - 18h + 9h²) - ½ A u²` has no constant term. -/
theorem bridge_LD_constantCoeff : constantCoeff bridgeLD = 0 := by
  simp [bridgeLD, bridgeAh, latticePeriodU_constantCoeff]

/-- **Proposition 4.1 in the variable `q = s²`**: with `Φ(t) = Φ₁(t²)` the lattice return
product, `E(q) = ∏ (1 - qⁿ)`, `D(q) = ∏ (1 - qⁿ)^{n²}`, `w̃ = (E(q) E(q⁶) / (E(q²) E(q³)))⁶` and
`g = q w̃²`,
`(1 + g) Φ₁(g/(1 + g)²) = w̃ D(q²)⁸ D(q⁶)²⁴ / (D(q)⁴ D(q³)¹²)`. -/
theorem bridge_prop41_q :
    (1 + bridgeG) * PowerSeries.subst bridgeXq bridgePhiEven = bridgeWq * bridgeRHSq := by
  obtain ⟨hcL, hcR⟩ := bridge_LR_constantCoeff
  apply bridge_pull_injective
  refine bridge_logDeriv_unique (P := bridgeP) (M := bridgeLD)
    (by rw [bridge_P_constantCoeff]; exact one_ne_zero) bridge_LD_constantCoeff
    bridge_pullL_theta bridge_pullR_theta ?_
  rw [bridge_pull_constantCoeff, bridge_pull_constantCoeff, hcL, hcR]

/-! ### From `q` to `s` -/

/-- `(F(X^q))(X^p) = F(X^r)` for `r = p q`. -/
theorem bridge_expand_expand {R : Type*} [CommRing R] (p q r : ℕ) [NeZero p] [NeZero q]
    [NeZero r] (h : p * q = r) (F : R⟦X⟧) :
    bridgeExpand p (bridgeExpand q F) = bridgeExpand r F := by
  subst h
  exact (expand_mul p (NeZero.ne p) q (NeZero.ne q) F).symm

/-- `F ↦ F(X^d)` commutes with inverses of series with nonzero constant coefficient. -/
theorem bridge_expand_inv (d : ℕ) [NeZero d] {F : ℚ⟦X⟧} (hF : constantCoeff F ≠ 0) :
    bridgeExpand d F⁻¹ = (bridgeExpand d F)⁻¹ :=
  bridge_map_inv hF (bridgeExpand (R := ℚ) d).toRingHom

/-- `F ↦ F(X^d)` commutes with substitution into a fixed series: `(F ∘ φ)(X^d) = F ∘ φ(X^d)`
for `φ(0) = 0`. -/
theorem bridge_expand_subst (d : ℕ) [NeZero d] {φ : ℚ⟦X⟧} (hφ : constantCoeff φ = 0)
    (F : ℚ⟦X⟧) :
    bridgeExpand d (PowerSeries.subst φ F) = PowerSeries.subst (bridgeExpand d φ) F :=
  PowerSeries.expand_subst d (NeZero.ne d) (HasSubst.of_constantCoeff_zero' hφ) F

/-- `w̃(s²) = w(s)`. -/
theorem bridge_Wq_expand : bridgeExpand 2 bridgeWq = bridgeW := by
  have h0 : constantCoeff (bridgeExpand 2 (bridgeEta ℚ) * bridgeExpand 3 (bridgeEta ℚ)) ≠ 0 := by
    rw [map_mul, bridge_eta_expand_constantCoeff, bridge_eta_expand_constantCoeff]
    norm_num
  rw [bridgeWq, bridgeW, map_pow, map_mul, map_mul, bridge_expand_inv 2 h0, map_mul,
    bridge_expand_expand 2 6 12 rfl, bridge_expand_expand 2 2 4 rfl,
    bridge_expand_expand 2 3 6 rfl]

/-- `g(s²) = v(s)²`. -/
theorem bridge_G_expand : bridgeExpand 2 bridgeG = bridgeV ^ 2 := by
  rw [bridgeG, map_mul, map_pow, expand_X, bridge_Wq_expand, bridgeV]
  ring

/-- `v` has no constant term. -/
theorem bridge_V_constantCoeff : constantCoeff bridgeV = 0 := by
  simp [bridgeV]

/-- `x(s²) = v²/(1 + v²)²`. -/
theorem bridge_Xq_expand :
    bridgeExpand 2 bridgeXq = bridgeV ^ 2 * ((1 + bridgeV ^ 2) ^ 2)⁻¹ := by
  have h0 : constantCoeff ((1 + bridgeG) ^ 2) ≠ 0 := by simp [bridge_G_constantCoeff]
  rw [bridgeXq, map_mul, bridge_expand_inv 2 h0, map_pow, map_add, map_one, bridge_G_expand]

/-- The right side: `R̃(s²) = D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)`. -/
theorem bridge_RHSq_expand : bridgeExpand 2 bridgeRHSq = bridgeRHS := by
  have h0 : constantCoeff (bridgeDq ℚ ^ 4 * bridgeExpand 3 (bridgeDq ℚ) ^ 12) ≠ 0 := by
    rw [map_mul, map_pow, map_pow, bridge_Dq_constantCoeff, bridge_Dq_expand_constantCoeff]
    norm_num
  rw [bridgeRHSq, bridgeRHS, map_mul, map_mul, bridge_expand_inv 2 h0, map_mul, map_pow,
    map_pow, map_pow, map_pow, bridge_expand_expand 2 2 4 rfl,
    bridge_expand_expand 2 6 12 rfl, bridge_expand_expand 2 3 6 rfl]

/-- `Φ(T) = Φ₁(T²)` for a series `T` without constant term. -/
theorem bridge_phi_subst_sq {T : ℚ⟦X⟧} (hT : constantCoeff T = 0) :
    PowerSeries.subst T bridgePhi = PowerSeries.subst (T ^ 2) bridgePhiEven := by
  have hs : HasSubst T := HasSubst.of_constantCoeff_zero' hT
  rw [bridge_phi_even, expand_apply,
    PowerSeries.subst_comp_subst_apply (HasSubst.X_pow two_ne_zero) hs,
    PowerSeries.subst_pow hs, PowerSeries.subst_X hs]

/-! ### The variable `s` -/

/-- **Proposition 4.1 as an identity of power series in `s`**: with `Φ` the lattice return
product of the simple cubic lattice, `E(q) = ∏ (1 - qⁿ)`, `D(q) = ∏ (1 - qⁿ)^{n²}`,
`w = (E(s²) E(s¹²) / (E(s⁴) E(s⁶)))⁶` and `v = s w`,
`(1 + v²) Φ(v/(1 + v²)) = w D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)`.
This is the report's formula `κ Φ(1/κ) = s⁻¹ D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)`, `κ = v + v⁻¹`,
multiplied by `v`: indeed `v κ = 1 + v²`, `1/κ = v/(1 + v²)` and `v s⁻¹ = w` is a power series
with constant coefficient `1`; see `bridge_prop41_laurent` for the form with the pole. -/
theorem bridge_prop41 :
    (1 + bridgeV ^ 2) * PowerSeries.subst (bridgeV * (1 + bridgeV ^ 2)⁻¹) bridgePhi =
      bridgeW * bridgeRHS := by
  have hT : constantCoeff (bridgeV * (1 + bridgeV ^ 2)⁻¹) = 0 := by
    rw [map_mul, bridge_V_constantCoeff, zero_mul]
  have h := congrArg (bridgeExpand 2) bridge_prop41_q
  rw [map_mul, map_mul, map_add, map_one, bridge_G_expand, bridge_Wq_expand,
    bridge_RHSq_expand, bridge_expand_subst 2 bridge_Xq_constantCoeff, bridge_Xq_expand] at h
  rw [bridge_phi_subst_sq hT, mul_pow, PowerSeries.inv_pow]
  exact h

/-! ### Laurent series -/

/-- `w` has constant coefficient `1`. -/
theorem bridge_W_constantCoeff : constantCoeff bridgeW = 1 := by
  rw [bridgeW, map_pow, map_mul, map_mul, constantCoeff_inv, map_mul,
    bridge_eta_expand_constantCoeff, bridge_eta_expand_constantCoeff,
    bridge_eta_expand_constantCoeff, bridge_eta_expand_constantCoeff]
  norm_num

/-- `v` is not zero. -/
theorem bridge_V_ne_zero : bridgeV ≠ 0 := by
  rw [bridgeV]
  exact mul_ne_zero X_ne_zero
    (bridge_ne_zero_of_constantCoeff (by rw [bridge_W_constantCoeff]; exact one_ne_zero))

/-- `1/κ = v/(1 + v²)` as Laurent series, for `κ = v + v⁻¹`. -/
theorem bridge_inv_kappa :
    HahnSeries.ofPowerSeries ℤ ℚ (bridgeV * (1 + bridgeV ^ 2)⁻¹) =
      (HahnSeries.ofPowerSeries ℤ ℚ bridgeV + (HahnSeries.ofPowerSeries ℤ ℚ bridgeV)⁻¹)⁻¹ := by
  have hv : HahnSeries.ofPowerSeries ℤ ℚ bridgeV ≠ 0 := fun h ↦
    bridge_V_ne_zero (HahnSeries.ofPowerSeries_injective (by rw [h, map_zero]))
  have h1 : (1 + bridgeV ^ 2)⁻¹ * (1 + bridgeV ^ 2) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [bridge_V_constantCoeff])
  have h2 := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) h1
  rw [map_mul, map_add, map_one, map_pow] at h2
  rw [map_mul]
  set v := HahnSeries.ofPowerSeries ℤ ℚ bridgeV with hv_def
  set i := HahnSeries.ofPowerSeries ℤ ℚ (1 + bridgeV ^ 2)⁻¹ with hi_def
  have h5 : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
  exact eq_inv_of_mul_eq_one_left (by linear_combination h2 + i * h5)

/-- **Proposition 4.1 as an identity of Laurent series in `s`**:
`κ Φ(1/κ) = s⁻¹ D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)` with `κ = v + v⁻¹`,
`v = s (E(s²) E(s¹²) / (E(s⁴) E(s⁶)))⁶`; here `Φ(1/κ)` is the power series
`Φ(v/(1 + v²))`, see `bridge_inv_kappa`. -/
theorem bridge_prop41_laurent :
    (HahnSeries.ofPowerSeries ℤ ℚ bridgeV + (HahnSeries.ofPowerSeries ℤ ℚ bridgeV)⁻¹) *
        HahnSeries.ofPowerSeries ℤ ℚ
          (PowerSeries.subst (bridgeV * (1 + bridgeV ^ 2)⁻¹) bridgePhi) =
      HahnSeries.single (-1 : ℤ) (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ bridgeRHS := by
  have hv : HahnSeries.ofPowerSeries ℤ ℚ bridgeV ≠ 0 := fun h ↦
    bridge_V_ne_zero (HahnSeries.ofPowerSeries_injective (by rw [h, map_zero]))
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) bridge_prop41
  rw [map_mul, map_mul, map_add, map_one, map_pow] at h
  have hV : HahnSeries.ofPowerSeries ℤ ℚ bridgeV =
      HahnSeries.single (1 : ℤ) (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ bridgeW := by
    rw [bridgeV, map_mul, HahnSeries.ofPowerSeries_X]
  have hs : HahnSeries.single (1 : ℤ) (1 : ℚ) * HahnSeries.single (-1 : ℤ) (1 : ℚ) = 1 := by
    rw [HahnSeries.single_mul_single]
    simp
  have h5 := mul_inv_cancel₀ hv
  apply mul_left_cancel₀ hv
  generalize HahnSeries.ofPowerSeries ℤ ℚ
    (PowerSeries.subst (bridgeV * (1 + bridgeV ^ 2)⁻¹) bridgePhi) = S at h ⊢
  linear_combination h + S * h5 -
    (HahnSeries.single (-1 : ℤ) (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ bridgeRHS) * hV -
    (HahnSeries.ofPowerSeries ℤ ℚ bridgeW * HahnSeries.ofPowerSeries ℤ ℚ bridgeRHS) * hs

/-! ### Integrality -/

/-- **The image of `ν`**: an integral power series `ν` with
`ν (E(s⁴) E(s⁶))⁶ = (E(s²) E(s¹²))⁶` has image `w = (E(s²) E(s¹²) / (E(s⁴) E(s⁶)))⁶`
in `ℚ⟦s⟧`. -/
theorem bridge_nu_map (ν : ℤ⟦X⟧)
    (hν : ν * (bridgeExpand 4 (bridgeEta ℤ) * bridgeExpand 6 (bridgeEta ℤ)) ^ 6 =
      (bridgeExpand 2 (bridgeEta ℤ) * bridgeExpand 12 (bridgeEta ℤ)) ^ 6) :
    PowerSeries.map (Int.castRingHom ℚ) ν = bridgeW := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hν
  simp only [map_mul, map_pow, map_expand, bridge_eta_map] at h
  have h0 : constantCoeff
      ((bridgeExpand 4 (bridgeEta ℚ) * bridgeExpand 6 (bridgeEta ℚ)) ^ 6) ≠ 0 := by
    rw [map_pow, map_mul, bridge_eta_expand_constantCoeff, bridge_eta_expand_constantCoeff]
    norm_num
  rw [bridgeW, mul_pow, PowerSeries.inv_pow]
  exact (PowerSeries.eq_mul_inv_iff_mul_eq h0).2 h

/-- The change of coefficients `ℤ → ℚ` commutes with substitution: the image of `F ∘ T`
(`T(0) = 0`) is the composite of the images. -/
theorem bridge_map_subst {T : ℤ⟦X⟧} (hT : constantCoeff T = 0) (F : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.subst T F) =
      PowerSeries.subst (PowerSeries.map (Int.castRingHom ℚ) T)
        (PowerSeries.map (Int.castRingHom ℚ) F) :=
  PowerSeries.map_subst (HasSubst.of_constantCoeff_zero' hT) F

/-- **Proposition 4.1 over `ℤ`**: let `E = ∏ (1 - qⁿ)` and `D = ∏ (1 - qⁿ)^{n²}` in `ℤ⟦q⟧`, and
let `ν ∈ ℤ⟦s⟧` satisfy `ν (E(s⁴) E(s⁶))⁶ = (E(s²) E(s¹²))⁶`. Then, with `v = s ν`,
`(1 + v²) Φ(v/(1 + v²)) D(s²)⁴ D(s⁶)¹² = ν D(s⁴)⁸ D(s¹²)²⁴` in `ℤ⟦s⟧`, where `Φ = cubicPhi` and
`1/(1 + v²)` is the inverse of a power series with constant coefficient `1`.
This is `κ Φ(1/κ) = s⁻¹ D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)` (`κ = v + v⁻¹`) multiplied by
`v D(s²)⁴ D(s⁶)¹²`; its image in `ℚ⟦s⟧` is `bridge_prop41` multiplied by `D(s²)⁴ D(s⁶)¹²`. -/
theorem bridge_prop41_int (ν : ℤ⟦X⟧)
    (hν : ν * (bridgeExpand 4 (bridgeEta ℤ) * bridgeExpand 6 (bridgeEta ℤ)) ^ 6 =
      (bridgeExpand 2 (bridgeEta ℤ) * bridgeExpand 12 (bridgeEta ℤ)) ^ 6) :
    (1 + (X * ν) ^ 2) *
        cubicPhi.subst (X * ν * PowerSeries.invOfUnit (1 + (X * ν) ^ 2) 1) *
        bridgeExpand 2 (bridgeDq ℤ) ^ 4 * bridgeExpand 6 (bridgeDq ℤ) ^ 12 =
      ν * bridgeExpand 4 (bridgeDq ℤ) ^ 8 * bridgeExpand 12 (bridgeDq ℤ) ^ 24 := by
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hT : constantCoeff (X * ν * PowerSeries.invOfUnit (1 + (X * ν) ^ 2) 1) = 0 := by simp
  have hV : PowerSeries.map (Int.castRingHom ℚ) (X * ν) = bridgeV := by
    rw [map_mul, map_X, bridge_nu_map ν hν, bridgeV]
  have hI : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOfUnit (1 + (X * ν) ^ 2) 1) =
      (1 + bridgeV ^ 2)⁻¹ := by
    apply bridge_eq_inv_of_mul_eq_one
    have h1 := congrArg (PowerSeries.map (Int.castRingHom ℚ))
      (PowerSeries.invOfUnit_mul (1 + (X * ν) ^ 2) 1 (by simp))
    rwa [map_mul, map_add, map_pow, hV, map_one] at h1
  have hD : constantCoeff (bridgeExpand 2 (bridgeDq ℚ) ^ 4 * bridgeExpand 6 (bridgeDq ℚ) ^ 12)
      ≠ 0 := by
    rw [map_mul, map_pow, map_pow, bridge_Dq_expand_constantCoeff,
      bridge_Dq_expand_constantCoeff]
    norm_num
  have hi := PowerSeries.inv_mul_cancel _ hD
  have h := bridge_prop41
  rw [bridgeRHS] at h
  simp only [map_mul, map_pow, map_expand, bridge_Dq_map, bridge_nu_map ν hν]
  rw [bridge_map_subst hT, map_mul, hV, hI, map_add, map_one, map_pow, hV]
  change _ * PowerSeries.subst (bridgeV * (1 + bridgeV ^ 2)⁻¹) bridgePhi * _ * _ = _
  linear_combination (bridgeExpand 2 (bridgeDq ℚ) ^ 4 * bridgeExpand 6 (bridgeDq ℚ) ^ 12) * h +
    (bridgeW * (bridgeExpand 4 (bridgeDq ℚ) ^ 8 * bridgeExpand 12 (bridgeDq ℚ) ^ 24)) * hi

/-- The integral power series `w = (E(s²) E(s¹²) / (E(s⁴) E(s⁶)))⁶ ∈ ℤ⟦s⟧`; the denominator
has constant coefficient `1`. -/
noncomputable def bridgeWInt : ℤ⟦X⟧ :=
  (bridgeExpand 2 (bridgeEta ℤ) * bridgeExpand 12 (bridgeEta ℤ)) ^ 6 *
    PowerSeries.invOfUnit ((bridgeExpand 4 (bridgeEta ℤ) * bridgeExpand 6 (bridgeEta ℤ)) ^ 6) 1

/-- The defining property of the integral `w`: `w (E(s⁴) E(s⁶))⁶ = (E(s²) E(s¹²))⁶`. -/
theorem bridge_WInt_spec :
    bridgeWInt * (bridgeExpand 4 (bridgeEta ℤ) * bridgeExpand 6 (bridgeEta ℤ)) ^ 6 =
      (bridgeExpand 2 (bridgeEta ℤ) * bridgeExpand 12 (bridgeEta ℤ)) ^ 6 := by
  have h0 : constantCoeff
      ((bridgeExpand 4 (bridgeEta ℤ) * bridgeExpand 6 (bridgeEta ℤ)) ^ 6) = ((1 : ℤˣ) : ℤ) := by
    rw [map_pow, map_mul, bridge_eta_expand_constantCoeff, bridge_eta_expand_constantCoeff]
    norm_num
  rw [bridgeWInt, mul_assoc, PowerSeries.invOfUnit_mul _ 1 h0, mul_one]

/-- The image of the integral `w` in `ℚ⟦s⟧` is `w`. -/
theorem bridge_WInt_map : PowerSeries.map (Int.castRingHom ℚ) bridgeWInt = bridgeW :=
  bridge_nu_map bridgeWInt bridge_WInt_spec

/-- Uniqueness of `ν`: an integral power series `ν` with
`ν (E(s⁴) E(s⁶))⁶ = (E(s²) E(s¹²))⁶` is the integral `w`. -/
theorem bridge_nu_unique (ν : ℤ⟦X⟧)
    (hν : ν * (bridgeExpand 4 (bridgeEta ℤ) * bridgeExpand 6 (bridgeEta ℤ)) ^ 6 =
      (bridgeExpand 2 (bridgeEta ℤ) * bridgeExpand 12 (bridgeEta ℤ)) ^ 6) :
    ν = bridgeWInt :=
  PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    ((bridge_nu_map ν hν).trans bridge_WInt_map.symm)

/-- **Proposition 4.1 over `ℤ`** for the integral `w = (E(s²) E(s¹²) / (E(s⁴) E(s⁶)))⁶`:
with `v = s w`, `(1 + v²) Φ(v/(1 + v²)) D(s²)⁴ D(s⁶)¹² = w D(s⁴)⁸ D(s¹²)²⁴` in `ℤ⟦s⟧`. -/
theorem bridge_prop41_int_WInt :
    (1 + (X * bridgeWInt) ^ 2) *
        cubicPhi.subst (X * bridgeWInt * PowerSeries.invOfUnit (1 + (X * bridgeWInt) ^ 2) 1) *
        bridgeExpand 2 (bridgeDq ℤ) ^ 4 * bridgeExpand 6 (bridgeDq ℤ) ^ 12 =
      bridgeWInt * bridgeExpand 4 (bridgeDq ℤ) ^ 8 * bridgeExpand 12 (bridgeDq ℤ) ^ 24 :=
  bridge_prop41_int bridgeWInt bridge_WInt_spec

end Ising3D
