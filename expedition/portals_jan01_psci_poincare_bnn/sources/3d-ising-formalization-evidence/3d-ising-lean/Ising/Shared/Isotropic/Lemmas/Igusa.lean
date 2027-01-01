import Ising.Shared.Theta.Valuations.Tower

/-!
# The theta tower as Igusa's Kummer tower (Appendix D.3 of the combined manuscript)

Appendix D.3 ("Identification with the classical Igusa tower") of
`ising_obstructions_combined.tex`: Igusa's curve in the parameter `x = j⁻¹` is
`E_x : Y² + XY = X³ + x`; for compatible points `P_m` of exact order `2^m`
(`[2]P_m = P_{m-1}`) the Kummer coordinates `T_m = X(P_m)^{2^m}` satisfy `T_2 = x` and
`T_m² + T_{m-1} T_m + x^{2^{m-1}} = 0`; the theta elements
`X_m = q E(q^M)⁶ (B_{M,2d-1}/B_{M,1})²` (`M = 4d = 2^m`, `q = q₀(x)`) satisfy the same
recurrence with `X_2 = x`, and generate the theta fields.

**Elliptic-curve side** (Mathlib's `WeierstrassCurve`, any field `F` of characteristic two):

* `combI_igusaCurve x = ⟨1, 0, 0, 0, x⟩`, with `Δ = x`, `c₄ = 1`, `j = x⁻¹`
  (`combI_igusa_Δ`, `combI_igusa_c₄`, `combI_igusa_j`);
* the duplication formula `X([2]P) = X(P)² + x/X(P)²` for `X(P) ≠ 0`
  (`combI_igusa_double`), and `[2]P = 0` iff `X(P) = 0` (`combI_igusa_two_torsion`);
* the Kummer recurrence for `[2]P = P₀`: `(X^{2^{k+1}})² + X₀^{2^k} X^{2^{k+1}} + x^{2^k} = 0`
  (`combI_igusa_T_rec`), and `X(P)⁴ = x` when `X([2]P) = 0` (`combI_igusa_T_two`).

**Theta side** (the library's coordinate `z`, `x = β(z) = z/(1+z)⁴`, theta fields
`L_n = thetaTowerField modTwoS n`, `d = 2ⁿ`, `m = n + 2`):

* `combI_igusaX n = X_{n+2}(β(z))`, the evaluation at `q = s(z)` of the `q`-series
  `combI_igusaXq n = q E(q^{4d})⁶ (K_{n,2d-1}/K_{n,1})²`;
* `X_2 = β` (`combI_igusaX_zero`), `X_{n+3}^{2ⁿ} = β^{2·4ⁿ} u_{n+1,1}/u_{n+1,4d-1}`
  (`combI_igusaX_pow`), the recurrence `X_{n+3}² + X_{n+2} X_{n+3} + β^{2^{n+2}} = 0`
  (`combI_igusaX_rec`), and `F₂(z)(X_{n+2}) = L_n` (`combI_igusaX_field`).

**Identification** (`combI_igusa_identification`): over the algebraic closure of `F₂((z))`
there are points `P_m` of `E_β` (`m ≥ 2`) with `[2]P_{m+1} = P_m`, `[2^{m-1}]P_m ≠ 0`,
`[2^m]P_m = 0` (exact order `2^m`) and `X(P_m)^{2^m} = X_m`; hence `F₂(z)(T_m) = L_{m-2}`.
This is the manuscript's identification after the base change `F₂(x) → F₂(z)`, `x = β(z)`:
the library has the theta tower only over `F₂(z)` and `F₂(y)`, not over `F₂(x)` itself.
-/

open PowerSeries

namespace Ising3D

/-! ## Igusa's curve over a field of characteristic two -/

/-- Igusa's curve `E_x : Y² + XY = X³ + x` (`a₁ = 1`, `a₂ = a₃ = a₄ = 0`, `a₆ = x`). -/
def combI_igusaCurve {R : Type*} [CommRing R] (x : R) : WeierstrassCurve R := ⟨1, 0, 0, 0, x⟩

section Curve

variable {F : Type*} [Field F] [CharP F 2]

/-- `2 = 0` in a field of characteristic two. -/
theorem combI_igusa_two (F : Type*) [Field F] [CharP F 2] : (2 : F) = 0 := CharTwo.two_eq_zero

/-- The discriminant of `E_x` is `x` in characteristic two. -/
theorem combI_igusa_Δ (x : F) : (combI_igusaCurve x).Δ = x := by
  rw [WeierstrassCurve.Δ_of_char_two]
  simp [combI_igusaCurve, WeierstrassCurve.b₈]

omit [CharP F 2] in
/-- `c₄(E_x) = 1`. -/
theorem combI_igusa_c₄ (x : F) : (combI_igusaCurve x).c₄ = 1 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, combI_igusaCurve]
  ring

/-- `E_x` is elliptic for `x ≠ 0`. -/
theorem combI_igusa_isElliptic {x : F} (hx : x ≠ 0) : (combI_igusaCurve x).IsElliptic :=
  ⟨by rw [combI_igusa_Δ]; exact hx.isUnit⟩

/-- **`j(E_x) = x⁻¹`**: `E_x` is Igusa's curve in the parameter `x = j⁻¹`. -/
theorem combI_igusa_j (x : F) [(combI_igusaCurve x).IsElliptic] :
    (combI_igusaCurve x).j = x⁻¹ := by
  rw [WeierstrassCurve.j, combI_igusa_c₄, one_pow, mul_one, Units.val_inv_eq_inv_val,
    WeierstrassCurve.coe_Δ', combI_igusa_Δ]

omit [CharP F 2] in
/-- The equation of `E_x`. -/
theorem combI_igusa_equation {x X Y : F} :
    (combI_igusaCurve x).toAffine.Equation X Y ↔ Y ^ 2 + X * Y = X ^ 3 + x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [combI_igusaCurve]

/-- `Y ≠ negY(X, Y)` iff `X ≠ 0` on `E_x` in characteristic two. -/
theorem combI_igusa_negY {x X Y : F} :
    Y = (combI_igusaCurve x).toAffine.negY X Y ↔ X = 0 := by
  simp only [WeierstrassCurve.Affine.negY, combI_igusaCurve, one_mul, sub_zero]
  constructor
  · intro h
    linear_combination h - Y * combI_igusa_two F
  · intro h
    rw [h]
    linear_combination Y * combI_igusa_two F

variable [DecidableEq F]

/-- **The duplication formula.** On `E_x`, a point `P = (X, Y)` with `X ≠ 0` has
`[2]P = (X² + x/X², Y₁)` for some `Y₁`. -/
theorem combI_igusa_double {x X Y : F} (h : (combI_igusaCurve x).toAffine.Nonsingular X Y)
    (hX : X ≠ 0) :
    ∃ (X₁ Y₁ : F) (h₁ : (combI_igusaCurve x).toAffine.Nonsingular X₁ Y₁),
      WeierstrassCurve.Affine.Point.some X Y h + .some X Y h = .some X₁ Y₁ h₁ ∧
        X₁ = X ^ 2 + x / X ^ 2 := by
  have hy : Y ≠ (combI_igusaCurve x).toAffine.negY X Y := fun h' ↦ hX (combI_igusa_negY.mp h')
  refine ⟨_, _, _, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy, ?_⟩
  have heq := combI_igusa_equation.mp h.1
  rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
  simp only [WeierstrassCurve.Affine.negY, combI_igusaCurve]
  have hd : Y - (-Y - 1 * X - 0) = X := by linear_combination Y * combI_igusa_two F
  rw [hd]
  field_simp
  linear_combination heq + (4 * X ^ 4 - 3 * X ^ 2 * Y + X ^ 3 - X * Y) * combI_igusa_two F

/-- **Two-torsion.** On `E_x`, `[2]P = 0` for `P = (X, Y)` iff `X = 0`. -/
theorem combI_igusa_two_torsion {x X Y : F} (h : (combI_igusaCurve x).toAffine.Nonsingular X Y) :
    WeierstrassCurve.Affine.Point.some X Y h + .some X Y h = 0 ↔ X = 0 := by
  constructor
  · intro h0
    by_contra hX
    have hy : Y ≠ (combI_igusaCurve x).toAffine.negY X Y := fun h' ↦ hX (combI_igusa_negY.mp h')
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy] at h0
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h0
  · intro hX
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (combI_igusa_negY.mpr hX)

/-- **The Kummer recurrence.** If `[2]P = P₀` on `E_x` with `X = X(P) ≠ 0`, `X₀ = X(P₀)`, then
for every `k`, `T = X^{2^{k+1}}` and `T₀ = X₀^{2^k}` satisfy `T² + T₀ T + x^{2^k} = 0`; with
`k = m - 1` this is `T_m² + T_{m-1} T_m + x^{2^{m-1}} = 0` for `T_m = X(P_m)^{2^m}`. -/
theorem combI_igusa_T_rec {x X Y X₀ Y₀ : F} {h : (combI_igusaCurve x).toAffine.Nonsingular X Y}
    {h₀ : (combI_igusaCurve x).toAffine.Nonsingular X₀ Y₀}
    (hP : WeierstrassCurve.Affine.Point.some X Y h + .some X Y h = .some X₀ Y₀ h₀) (hX : X ≠ 0)
    (k : ℕ) : (X ^ 2 ^ (k + 1)) ^ 2 + X₀ ^ 2 ^ k * X ^ 2 ^ (k + 1) + x ^ 2 ^ k = 0 := by
  obtain ⟨X₁, Y₁, h₁, hd, hX₁⟩ := combI_igusa_double h hX
  rw [hd] at hP
  have hXX : X₁ = X₀ := (WeierstrassCurve.Affine.Point.some.inj hP).1
  have base : (X ^ 2) ^ 2 + X₀ * X ^ 2 + x = 0 := by
    rw [← hXX, hX₁]
    field_simp
    linear_combination (X ^ 4 + x) * combI_igusa_two F
  have e := congrArg (fun t : F ↦ t ^ 2 ^ k) base
  simp only [add_pow_char_pow, mul_pow, ne_eq, pow_eq_zero_iff', OfNat.ofNat_ne_zero,
    false_and, not_false_eq_true, zero_pow] at e
  rw [← e]
  ring

/-- **The base of the tower.** If `X([2]P) = 0` (so `[2]P` is the point of order two), then
`X(P)⁴ = x`; that is, `T_2 = x`. -/
theorem combI_igusa_T_two {x X Y Y₀ : F} {h : (combI_igusaCurve x).toAffine.Nonsingular X Y}
    {h₀ : (combI_igusaCurve x).toAffine.Nonsingular 0 Y₀}
    (hP : WeierstrassCurve.Affine.Point.some X Y h + .some X Y h = .some 0 Y₀ h₀) :
    X ^ 4 = x := by
  have hX : X ≠ 0 := by
    intro hX
    rw [(combI_igusa_two_torsion h).mpr hX] at hP
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hP.symm
  have := combI_igusa_T_rec hP hX 0
  simp only [pow_zero, zero_add, pow_one, zero_mul, add_zero] at this
  linear_combination this - x * combI_igusa_two F

end Curve

/-! ## The theta elements `X_m` in the coordinate `z` -/

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- The `q`-series `X_{n+2}(q) = q E(q^{4d})⁶ (K_{n,2d-1}/K_{n,1})²` of Appendix D.2, `d = 2ⁿ`
(`K_{n,r} = B_{4d,r} = ∏_{m ≡ ±r (4d)} (1 - q^m)`). -/
noncomputable def combI_igusaXq (n : ℕ) : (ZMod 2)⟦X⟧ :=
  X * expand (2 ^ (n + 2)) (pow_ne_zero _ two_ne_zero) modTwoEta ^ 6 *
    (thetaTowerK n ((2 ^ (n + 1) - 1 : ℕ) : ℤ) * (thetaTowerK n ((1 : ℕ) : ℤ))⁻¹) ^ 2

/-- `X_{n+2}` at `q = s(z)`, i.e. as a function of `z` through `x = β(z)`. -/
noncomputable def combI_igusaX (n : ℕ) : Ω := artTowerC3_ev (combI_igusaXq n)

/-- The products `K_{n,r}` are formal units. -/
theorem combI_K_mul_inv (n : ℕ) (r : ℤ) : thetaTowerK n r * (thetaTowerK n r)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [thetaTowerK, thetaTowerProd_constantCoeff]; simp)

/-- `X_2 = x`: at level `0` the theta quotient is trivial and `q E(q⁴)⁶ = q Θ(q)⁸ = Δ(q)`. -/
theorem combI_igusaX_zero : combI_igusaX 0 = algebraMap 𝔽 Ω modTwoBeta := by
  have hq : combI_igusaXq 0 = X * thetaTowerJacobi ^ 8 := by
    rw [combI_igusaXq, artTower_expand_two_pow (0 + 2), show ((2 ^ (0 + 1) - 1 : ℕ) : ℤ) =
      ((1 : ℕ) : ℤ) by norm_num, combI_K_mul_inv, one_pow, mul_one, ← modTwo_jacobi]
    ring
  rw [combI_igusaX, hq, artTowerC3_ev, thetaTowerField_delta]

/-- The `q`-series identity `X_{m+3}(q) · q^{d-1} K_{m+1,1}² = Δ(q)^d K_{m+1,2d-1}²`,
`d = 2^{m+1}`. -/
theorem combI_igusaXq_mul (m : ℕ) :
    combI_igusaXq (m + 1) * (X ^ (2 ^ (m + 1) - 1) * thetaTowerK (m + 1) ((1 : ℕ) : ℤ) ^ 2) =
      (X * thetaTowerJacobi ^ 8) ^ (2 ^ (m + 1)) *
        thetaTowerK (m + 1) ((2 ^ (m + 2) - 1 : ℕ) : ℤ) ^ 2 := by
  set N := 2 ^ (m + 1) - 1 with hN
  have h1 : 2 ^ (m + 1) = N + 1 := by have := Nat.one_le_two_pow (n := m + 1); omega
  have h3 : 2 ^ (m + 1 + 2) = 4 * (N + 1) := by rw [← h1]; ring
  rw [combI_igusaXq, artTower_expand_two_pow (m + 1 + 2), h3, ← modTwo_jacobi,
    show m + 1 + 1 = m + 2 from rfl, h1]
  set K3 := thetaTowerK (m + 1) ((2 ^ (m + 2) - 1 : ℕ) : ℤ)
  set K1 := thetaTowerK (m + 1) ((1 : ℕ) : ℤ)
  have hK := combI_K_mul_inv (m + 1) ((1 : ℕ) : ℤ)
  calc X * (modTwoEta ^ (4 * (N + 1))) ^ 6 * (K3 * K1⁻¹) ^ 2 * (X ^ N * K1 ^ 2)
      = X ^ (N + 1) * modTwoEta ^ (24 * (N + 1)) * K3 ^ 2 * (K1 * K1⁻¹) ^ 2 := by ring
    _ = (X * (modTwoEta ^ 3) ^ 8) ^ (N + 1) * K3 ^ 2 := by rw [hK]; ring

/-- `X_{m+3} ρ_{m+1} = x^{2^{m+1}}` for the library's `ρ_{m+1} = artTowerC3_rhoz m`. -/
theorem combI_igusaX_mul_rho (m : ℕ) :
    combI_igusaX (m + 1) * artTowerC3_rhoz m = algebraMap 𝔽 Ω modTwoBeta ^ (2 ^ (m + 1)) := by
  obtain ⟨φ, hφ⟩ := artTowerC3_ev_hom
  have hK3 : φ (thetaTowerK (m + 1) ((2 ^ (m + 2) - 1 : ℕ) : ℤ)) ≠ 0 := by
    rw [hφ]
    exact artTowerC3_ev_ne_zero (by rw [thetaTowerK, thetaTowerProd_constantCoeff]; norm_num)
  have hq := congrArg φ (combI_igusaXq_mul m)
  simp only [map_mul, map_pow] at hq
  rw [combI_igusaX, artTowerC3_rhoz, ← hφ, ← hφ, ← hφ, ← hφ, ← thetaTowerField_delta,
    ← artTowerC3_ev, ← hφ]
  simp only [map_mul, map_pow]
  field_simp
  linear_combination hq

/-- `X_m ≠ 0`. -/
theorem combI_igusaX_ne_zero (n : ℕ) : combI_igusaX n ≠ 0 := by
  rcases n with _ | m
  · rw [combI_igusaX_zero]; exact artTowerC3_beta_ne_zero
  · intro h
    have := combI_igusaX_mul_rho m
    rw [h, zero_mul] at this
    exact pow_ne_zero _ artTowerC3_beta_ne_zero this.symm

/-- **The ratio formula of Appendix D.2**: `X_m^{d/2} = x^{d²/2} u_{m,1}/u_{m,2d-1}` at level
`m + 1` (`d = 2^{m+1}`), i.e. `X_{m+3}^{2^m} = β^{2·4^m} u_{m+1,1}/u_{m+1,4·2^m-1}`. -/
theorem combI_igusaX_pow (m : ℕ) :
    combI_igusaX (m + 1) ^ (2 ^ m) = algebraMap 𝔽 Ω modTwoBeta ^ (2 * 4 ^ m) *
      (thetaTowerU modTwoS (m + 1) 1 / thetaTowerU modTwoS (m + 1) (2 ^ (m + 2) - 1)) := by
  have h := combI_igusaX_mul_rho m
  have hρ : artTowerC3_rhoz m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact pow_ne_zero _ artTowerC3_beta_ne_zero h.symm
  have hX : combI_igusaX (m + 1) = algebraMap 𝔽 Ω modTwoBeta ^ (2 ^ (m + 1)) /
      artTowerC3_rhoz m := by rw [eq_div_iff hρ, h]
  have h24 : 2 ^ (m + 1) * 2 ^ m = 2 * 4 ^ m := by
    have : (4 : ℕ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
    rw [this]; ring
  rw [hX, div_pow, artTowerC3_rhoz_pow, ← pow_mul, h24, div_div_eq_mul_div, mul_div_assoc]

/-- The ratio formula in terms of the library's generators `b_k = thetaTowerGen k`:
`X_{m+3}^{2^m} = β^{2·4^m} b_{m+2}/(b_{m+2} + b_{m+1})`. -/
theorem combI_igusaX_pow_gen (m : ℕ) :
    combI_igusaX (m + 1) ^ (2 ^ m) = algebraMap 𝔽 Ω modTwoBeta ^ (2 * 4 ^ m) *
      (thetaTowerGen (m + 2) / (thetaTowerGen (m + 2) + thetaTowerGen (m + 1))) := by
  rw [combI_igusaX_pow, show (2 : ℤ) ^ (m + 2) = 2 ^ (m + 1 + 1) from rfl,
    thetaTowerField_gen_sibling (m + 1), ← thetaTowerField_gen_succ]


/-- `b_{k+1} + b_k ≠ 0` (it is `u_{k,2d-1}`). -/
theorem combI_gen_add_ne_zero (k : ℕ) : thetaTowerGen (k + 1) + thetaTowerGen k ≠ 0 := by
  rcases k with _ | k
  · rw [artTower_gen_one, show thetaTowerGen 0 = 0 from rfl, add_zero]; exact one_ne_zero
  · intro h
    apply artTowerC3_wz_add_one_ne_zero k
    have h1 := artTower_gen_succ_ne_zero k
    rw [artTower_w, div_add_one h1, h, zero_div]

/-- `X_{n+2}^{2ⁿ} = β^{4ⁿ} (b_{n+1}/(b_{n+1} + b_n))²` (for `n = 0` this is `X_2 = β`). -/
theorem combI_igusaX_pow_gen' (n : ℕ) :
    combI_igusaX n ^ (2 ^ n) = algebraMap 𝔽 Ω modTwoBeta ^ (4 ^ n) *
      (thetaTowerGen (n + 1) / (thetaTowerGen (n + 1) + thetaTowerGen n)) ^ 2 := by
  rcases n with _ | k
  · rw [combI_igusaX_zero, artTower_gen_one, show thetaTowerGen 0 = 0 from rfl]
    simp
  · rw [pow_succ, pow_mul, combI_igusaX_pow_gen k, mul_pow, ← pow_mul]
    congr 2
    rw [pow_succ]; ring

/-- **The Kummer recurrence for the theta elements**:
`X_{n+3}² + X_{n+2} X_{n+3} + x^{2^{n+2}} = 0`, i.e. `X_m² + X_{m-1} X_m + x^{2^{m-1}} = 0` for
`m ≥ 3`, with `X_2 = x` (`combI_igusaX_zero`): the recurrence of `combI_igusa_T_rec`. -/
theorem combI_igusaX_rec (n : ℕ) :
    combI_igusaX (n + 1) ^ 2 + combI_igusaX n * combI_igusaX (n + 1) +
      algebraMap 𝔽 Ω modTwoBeta ^ (2 ^ (n + 2)) = 0 := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  have ha := combI_igusaX_pow_gen n
  have hb := combI_igusaX_pow_gen' n
  have hrec := thetaTower_gen_rec n
  have hg2 := artTower_gen_succ_ne_zero (n + 1)
  have hg1 := artTower_gen_succ_ne_zero n
  have hS := combI_gen_add_ne_zero (n + 1)
  have hT := combI_gen_add_ne_zero n
  have hB := artTowerC3_beta_ne_zero
  set a := combI_igusaX (n + 1)
  set b := combI_igusaX n
  set B := algebraMap 𝔽 Ω modTwoBeta
  set g₂ := thetaTowerGen (n + 2)
  set g₁ := thetaTowerGen (n + 1)
  set g₀ := thetaTowerGen n
  have h44 : 2 ^ (n + 2) * 2 ^ n = 4 * 4 ^ n := by
    have : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [this]; ring
  have key : (a ^ 2 + b * a + B ^ (2 ^ (n + 2))) ^ (2 ^ n) = 0 := by
    rw [add_pow_char_pow, add_pow_char_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm 2 (2 ^ n), pow_mul, ha, hb, h44]
    set P := B ^ (4 ^ n) with hP
    have hP2 : B ^ (2 * 4 ^ n) = P ^ 2 := by rw [hP, ← pow_mul, mul_comm]
    have hP4 : B ^ (4 * 4 ^ n) = P ^ 4 := by rw [hP, ← pow_mul, mul_comm]
    rw [hP2, hP4]
    field_simp
    linear_combination P ^ 3 * g₁ ^ 2 * hrec + (P ^ 4 * (g₁ + g₀) ^ 2 * g₁ ^ 2 +
      P ^ 4 * (g₁ + g₀) ^ 2 * (g₂ ^ 2 + g₂ * g₁)) * h2
  exact pow_eq_zero_iff (pow_ne_zero n two_ne_zero) |>.mp key


/-- `X_m ∈ L_{m-2}`: `X_{n+2}` lies in the theta field of level `n`. -/
theorem combI_igusaX_mem (n : ℕ) : combI_igusaX n ∈ thetaTowerField modTwoS n := by
  rcases n with _ | m
  · rw [combI_igusaX_zero]; exact IntermediateField.algebraMap_mem _ _
  · have h := combI_igusaX_mul_rho m
    have hρ : artTowerC3_rhoz m ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h; exact pow_ne_zero _ artTowerC3_beta_ne_zero h.symm
    rw [← eq_div_iff hρ] at h
    rw [h]
    exact div_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _) (artTowerC3_rhoz_mem m)

/-- **`F₂(z)(X_m) = L_{m-2}`**: the theta element `X_{n+2}` generates the theta field of level
`n` over `F₂(z)` (the base change of `F₂(x)(X_m) = K_{2^{m-2}}`). -/
theorem combI_igusaX_field (n : ℕ) :
    IntermediateField.adjoin 𝔽 {combI_igusaX n} = thetaTowerField modTwoS n := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  induction n with
  | zero =>
    have hL0 : thetaTowerField modTwoS 0 = ⊥ :=
      IntermediateField.finrank_eq_one_iff.mp (by rw [artIndep_tower_finrank]; rfl)
    rw [combI_igusaX_zero, hL0, IntermediateField.adjoin_simple_eq_bot_iff]
    exact IntermediateField.algebraMap_mem _ _
  | succ n ih =>
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr (combI_igusaX_mem (n + 1)))
      fun x hx ↦ ?_
    set a := combI_igusaX (n + 1) with ha_def
    set F' := IntermediateField.adjoin 𝔽 {a} with hF'
    have haF : a ∈ F' := IntermediateField.mem_adjoin_simple_self 𝔽 a
    have hBF : algebraMap 𝔽 Ω modTwoBeta ∈ F' := IntermediateField.algebraMap_mem _ _
    have ha0 : a ≠ 0 := combI_igusaX_ne_zero (n + 1)
    have hbF : combI_igusaX n ∈ F' := by
      have hr := combI_igusaX_rec n
      have e : combI_igusaX n = (a ^ 2 + algebraMap 𝔽 Ω modTwoBeta ^ (2 ^ (n + 2))) / a := by
        rw [eq_div_iff ha0]
        linear_combination hr - (a ^ 2 + algebraMap 𝔽 Ω modTwoBeta ^ (2 ^ (n + 2))) * h2
      rw [e]
      exact div_mem (add_mem (pow_mem haF 2) (pow_mem hBF _)) haF
    have hLn : thetaTowerField modTwoS n ≤ F' :=
      ih ▸ IntermediateField.adjoin_simple_le_iff.mpr hbF
    have hg2 := artTower_gen_succ_ne_zero (n + 1)
    have hg1 := artTower_gen_succ_ne_zero n
    have hS := combI_gen_add_ne_zero (n + 1)
    have hp := combI_igusaX_pow_gen n
    rw [← ha_def] at hp
    set g₂ := thetaTowerGen (n + 2)
    set g₁ := thetaTowerGen (n + 1)
    have hG : g₂ / (g₂ + g₁) ∈ F' := by
      have hB := pow_ne_zero (2 * 4 ^ n) artTowerC3_beta_ne_zero
      have e : g₂ / (g₂ + g₁) = a ^ (2 ^ n) / algebraMap 𝔽 Ω modTwoBeta ^ (2 * 4 ^ n) := by
        rw [hp]; field_simp
      rw [e]
      exact div_mem (pow_mem haF _) (pow_mem hBF _)
    have hw : artTower_w n ∈ F' := by
      have e : artTower_w n = (g₂ / (g₂ + g₁)) / (1 + g₂ / (g₂ + g₁)) := by
        show g₂ / g₁ = _
        have h1 : 1 + g₂ / (g₂ + g₁) = g₁ / (g₂ + g₁) := by
          field_simp
          linear_combination g₂ * h2
        rw [h1]
        field_simp
      rw [e]
      exact div_mem hG (add_mem (one_mem _) hG)
    obtain ⟨α, hα, β', hβ', rfl⟩ := artTower_repr n x hx
    exact add_mem (hLn hα) (mul_mem (hLn hβ') hw)


/-! ## Realising a Kummer sequence by compatible torsion points -/

section Chain

variable {K : Type*} [Field K] [IsAlgClosed K] [CharP K 2] [DecidableEq K]

/-- A point `P = (u, v)` of `E_x` with `u^{2^{k+2}} = t` (`P` has Kummer coordinate `t` at
level `m = k + 2`). -/
def combI_igusaGood (x : K) (k : ℕ) (t : K) (P : (combI_igusaCurve x).toAffine.Point) : Prop :=
  ∃ (u v : K) (h : (combI_igusaCurve x).toAffine.Nonsingular u v),
    P = .some u v h ∧ u ^ 2 ^ (k + 2) = t

omit [DecidableEq K] in
/-- Over an algebraically closed field, every `u` is the first coordinate of a point of `E_x`
(`x ≠ 0`). -/
theorem combI_igusa_point_exists {x : K} (hx : x ≠ 0) (u : K) :
    ∃ v : K, (combI_igusaCurve x).toAffine.Nonsingular u v := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root
    (Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X +
      Polynomial.C (-(u ^ 3 + x))) (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
  refine ⟨v, (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (by rw [combI_igusa_Δ]; exact hx)).mp (combI_igusa_equation.mpr ?_)⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at hv
  linear_combination hv

/-- **Lifting along the Kummer recurrence.** If `t'² + t t' + x^{2^{k+2}} = 0`, `t' ≠ 0`, and
`P` has Kummer coordinate `t` at level `k + 2`, then some `P'` with `[2]P' = P` has Kummer
coordinate `t'` at level `k + 3`. -/
theorem combI_igusa_lift {x : K} (hx : x ≠ 0) {k : ℕ} {t t' : K} (ht' : t' ≠ 0)
    (hrec : t' ^ 2 + t * t' + x ^ 2 ^ (k + 2) = 0) {P : (combI_igusaCurve x).toAffine.Point}
    (hP : combI_igusaGood x k t P) :
    ∃ P', combI_igusaGood x (k + 1) t' P' ∧ 2 • P' = P := by
  obtain ⟨u, v, h, rfl, hu⟩ := hP
  obtain ⟨u', hu'⟩ := IsAlgClosed.exists_pow_nat_eq t' (pow_pos two_pos (k + 1 + 2))
  have hu'0 : u' ≠ 0 := by rintro rfl; rw [zero_pow (by positivity)] at hu'; exact ht' hu'.symm
  obtain ⟨v', h'⟩ := combI_igusa_point_exists hx u'
  obtain ⟨u₁, v₁, h₁, hd, hu₁⟩ := combI_igusa_double h' hu'0
  have huu : u₁ = u := by
    have e1 : u₁ ^ 2 ^ (k + 2) = t' + x ^ 2 ^ (k + 2) / t' := by
      rw [hu₁, add_pow_char_pow, div_pow, ← pow_mul,
        show 2 * 2 ^ (k + 2) = 2 ^ (k + 1 + 2) by ring, hu']
    have e2 : u ^ 2 ^ (k + 2) = t' + x ^ 2 ^ (k + 2) / t' := by
      rw [hu]
      field_simp
      linear_combination hrec - (t' ^ 2 + x ^ 2 ^ (k + 2)) * combI_igusa_two K
    have e3 : (u₁ - u) ^ 2 ^ (k + 2) = 0 := by rw [sub_pow_char_pow, e1, e2, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ two_ne_zero) |>.mp e3)
  rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h₁) (h₂ := h)).mp huu with he | he
  · refine ⟨.some u' v' h', ⟨u', v', h', rfl, hu'⟩, ?_⟩
    rw [two_nsmul, hd, he]
  · refine ⟨-(.some u' v' h'), ⟨u', _, _, WeierstrassCurve.Affine.Point.neg_some h', hu'⟩, ?_⟩
    rw [smul_neg, two_nsmul, hd, he, neg_neg]

/-- **The base point.** A point `P` with `X(P)⁴ = x` satisfies `[2]P ≠ 0`, `[4]P = 0`. -/
theorem combI_igusa_base {x : K} (hx : x ≠ 0) :
    ∃ P, combI_igusaGood x 0 x P ∧ 2 • P ≠ 0 ∧ 2 • (2 • P) = 0 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < 2 ^ (0 + 2) by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow (by norm_num)] at hu; exact hx hu.symm
  obtain ⟨v, h⟩ := combI_igusa_point_exists hx u
  obtain ⟨u₁, v₁, h₁, hd, hu₁⟩ := combI_igusa_double h hu0
  have hu₁0 : u₁ = 0 := by
    have e : u₁ ^ 2 = 0 := by
      rw [hu₁, add_sq, div_pow, ← pow_mul, show (2 : ℕ) * 2 = 2 ^ (0 + 2) by norm_num, hu]
      field_simp
      linear_combination (2 * x) * combI_igusa_two K
    exact pow_eq_zero_iff two_ne_zero |>.mp e
  refine ⟨.some u v h, ⟨u, v, h, rfl, hu⟩, ?_, ?_⟩
  · rw [two_nsmul, hd]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  · rw [two_nsmul (WeierstrassCurve.Affine.Point.some u v h), hd, two_nsmul]
    exact (combI_igusa_two_torsion h₁).mpr hu₁0

/-- The chain of lifts, built by recursion from a base point and a lifting function. -/
noncomputable def combI_igusaSeq {x : K} (T : ℕ → K) (P₀ : (combI_igusaCurve x).toAffine.Point)
    (hP₀ : combI_igusaGood x 0 (T 0) P₀)
    (hlift : ∀ k (P : (combI_igusaCurve x).toAffine.Point), combI_igusaGood x k (T k) P →
      ∃ P', combI_igusaGood x (k + 1) (T (k + 1)) P' ∧ 2 • P' = P) :
    (k : ℕ) → {P // combI_igusaGood x k (T k) P}
  | 0 => ⟨P₀, hP₀⟩
  | k + 1 =>
    ⟨Classical.choose (hlift k (combI_igusaSeq T P₀ hP₀ hlift k).1
        (combI_igusaSeq T P₀ hP₀ hlift k).2),
      (Classical.choose_spec (hlift k (combI_igusaSeq T P₀ hP₀ hlift k).1
        (combI_igusaSeq T P₀ hP₀ hlift k).2)).1⟩

omit [IsAlgClosed K] [CharP K 2] in
/-- Consecutive terms of the chain: `[2]P_{k+1} = P_k`. -/
theorem combI_igusaSeq_step {x : K} (T : ℕ → K) (P₀ : (combI_igusaCurve x).toAffine.Point)
    (hP₀ : combI_igusaGood x 0 (T 0) P₀)
    (hlift : ∀ k (P : (combI_igusaCurve x).toAffine.Point), combI_igusaGood x k (T k) P →
      ∃ P', combI_igusaGood x (k + 1) (T (k + 1)) P' ∧ 2 • P' = P) (k : ℕ) :
    2 • (combI_igusaSeq T P₀ hP₀ hlift (k + 1)).1 = (combI_igusaSeq T P₀ hP₀ hlift k).1 := by
  rw [combI_igusaSeq]
  exact (Classical.choose_spec (hlift k (combI_igusaSeq T P₀ hP₀ hlift k).1
    (combI_igusaSeq T P₀ hP₀ hlift k).2)).2

/-- **Every Kummer sequence is realised by a compatible chain of torsion points.** Over an
algebraically closed field of characteristic two, if `T_2 = x ≠ 0`, `T_m ≠ 0` and
`T_{m+1}² + T_m T_{m+1} + x^{2^m} = 0` (indices `m = k + 2`), then there are points `P_m` of
`E_x` with `[2]P_{m+1} = P_m`, `P_m` of exact order `2^m`, and `X(P_m)^{2^m} = T_m`. -/
theorem combI_igusa_chain {x : K} (hx : x ≠ 0) (T : ℕ → K) (hT0 : T 0 = x)
    (hT : ∀ k, T k ≠ 0) (hrec : ∀ k, T (k + 1) ^ 2 + T k * T (k + 1) + x ^ 2 ^ (k + 2) = 0) :
    ∃ P : ℕ → (combI_igusaCurve x).toAffine.Point, (∀ k, 2 • P (k + 1) = P k) ∧
      (∀ k, addOrderOf (P k) = 2 ^ (k + 2)) ∧
      ∀ k, ∃ (u v : K) (h : (combI_igusaCurve x).toAffine.Nonsingular u v),
        P k = .some u v h ∧ u ^ 2 ^ (k + 2) = T k := by
  obtain ⟨P₀, hP₀, h2, h4⟩ := combI_igusa_base hx
  have hP₀' : combI_igusaGood x 0 (T 0) P₀ := by rw [hT0]; exact hP₀
  have hlift : ∀ k (P : (combI_igusaCurve x).toAffine.Point), combI_igusaGood x k (T k) P →
      ∃ P', combI_igusaGood x (k + 1) (T (k + 1)) P' ∧ 2 • P' = P :=
    fun k P hP ↦ combI_igusa_lift hx (hT (k + 1)) (hrec k) hP
  have hstep := combI_igusaSeq_step T P₀ hP₀' hlift
  have hpow : ∀ k, 2 ^ k • (combI_igusaSeq T P₀ hP₀' hlift k).1 = P₀ := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_smul, combI_igusaSeq]
    | succ k ih => rw [pow_succ', mul_nsmul, hstep, ih]
  refine ⟨fun k ↦ (combI_igusaSeq T P₀ hP₀' hlift k).1, hstep, fun k ↦ ?_,
    fun k ↦ (combI_igusaSeq T P₀ hP₀' hlift k).2⟩
  refine addOrderOf_eq_prime_pow (p := 2) (n := k + 1) ?_ ?_
  · show ¬ 2 ^ (k + 1) • (combI_igusaSeq T P₀ hP₀' hlift k).1 = 0
    rw [pow_succ, mul_nsmul, hpow]; exact h2
  · show 2 ^ (k + 1 + 1) • (combI_igusaSeq T P₀ hP₀' hlift k).1 = 0
    rw [pow_succ, pow_succ, mul_nsmul, mul_nsmul, hpow]; exact h4

end Chain

/-! ## The identification -/

local notation "Ω̄" => AlgebraicClosure (LaurentSeries (ZMod 2))

open Classical in
/-- **Identification with Igusa's Kummer tower** (Appendix D.3, after the base change
`x = β(z)`). Over the algebraic closure of `F₂((z))`, Igusa's curve `E_β : Y² + XY = X³ + β`
(`j = β⁻¹`) has points `P_m` (`P k = P_{k+2}`) with `[2]P_{m+1} = P_m`, `P_m` of exact order
`2^m`, and Kummer coordinates `T_m = X(P_m)^{2^m}` equal to the theta elements `X_m`; hence
`F₂(z)(T_m)` is the image of the theta field `L_{m-2}`. -/
theorem combI_igusa_identification :
    ∃ P : ℕ → (combI_igusaCurve (algebraMap Ω Ω̄ (algebraMap 𝔽 Ω modTwoBeta))).toAffine.Point,
      (∀ k, 2 • P (k + 1) = P k) ∧ (∀ k, addOrderOf (P k) = 2 ^ (k + 2)) ∧
      (∀ k, ∃ (u v : Ω̄) (h : (combI_igusaCurve (algebraMap Ω Ω̄
          (algebraMap 𝔽 Ω modTwoBeta))).toAffine.Nonsingular u v),
        P k = .some u v h ∧ u ^ 2 ^ (k + 2) = algebraMap Ω Ω̄ (combI_igusaX k)) ∧
      ∀ k, IntermediateField.adjoin 𝔽 {algebraMap Ω Ω̄ (combI_igusaX k)} =
        (thetaTowerField modTwoS k).map (IsScalarTower.toAlgHom 𝔽 Ω Ω̄) := by
  have := modTwo_laurent_charP
  have hK : CharP Ω̄ 2 := charP_of_injective_algebraMap (algebraMap Ω Ω̄).injective 2
  have hx : algebraMap Ω Ω̄ (algebraMap 𝔽 Ω modTwoBeta) ≠ 0 :=
    (map_ne_zero _).mpr artTowerC3_beta_ne_zero
  obtain ⟨P, h1, h2, h3⟩ := combI_igusa_chain hx (fun k ↦ algebraMap Ω Ω̄ (combI_igusaX k))
    (by simp only [combI_igusaX_zero]) (fun k ↦ (map_ne_zero _).mpr (combI_igusaX_ne_zero k))
    (fun k ↦ by
      have := congrArg (algebraMap Ω Ω̄) (combI_igusaX_rec k)
      simpa only [map_add, map_mul, map_pow, map_zero] using this)
  refine ⟨P, h1, h2, h3, fun k ↦ ?_⟩
  rw [← combI_igusaX_field k, IntermediateField.adjoin_map, Set.image_singleton]
  rfl

end Ising3D
