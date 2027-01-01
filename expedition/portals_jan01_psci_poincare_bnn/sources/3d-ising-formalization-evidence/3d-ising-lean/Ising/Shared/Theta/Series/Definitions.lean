import Ising.Shared.Theta.HasseDerivatives.Definitions
import Ising.Shared.Lattice.Periods.CubicPhiMain

/-!
# The characteristic-two field theorem: definitions

Definitions for the characteristic-two part of the proof that the partition function per site of
the three-dimensional Ising model is not D-finite (Sections 4.5-7 of
`partition_nonholonomicity_proved.tex`, repaired and re-routed as in `REPORT_tower.txt`).

Ambient field `Ω = F₂((z)) = LaurentSeries (ZMod 2)`, base field `k = F₂(z) = RatFunc (ZMod 2)`
(algebra `hasseObsLaurentAlgebra 2`), exactly as in the library's `hasseObsJetBar`.
`q`-series (theta functions, Euler products) live in `F₂[[q]]` and are moved to `Ω` by
substituting `q ↦ s(z)` (the `b`-point) or `q ↦ s(z)³` (the `a`-point), where `s(z)` is the
compositional inverse of `z(s) = s (E(s³)/E(s))¹²` (Mathlib's `substInvOfIsUnit`).

* Stage A0: Euler-type products `thetaTowerProd`, the theta series `thetaTowerJacobi`,
  `thetaTowerTheta`, `thetaTowerLevelTheta`, the products `thetaTowerK`, `thetaTowerT` and the
  gauge series `thetaTowerV` with its exponents `thetaTowerA`, `thetaTowerS`, `thetaTowerMu`.
* Stage B: the bridge hypothesis `modTwoBridgeHyp` (Proposition 4.1 of the report, in integral
  denominator-free form; the only hypothesis of the final theorem), the coordinate `modTwoZ`,
  its compositional inverse `modTwoS`, and the actual series `modTwoJ`, `modTwoJz`.
* Stage C: normalised jets `modTwoJet`, their generating series `modTwoNormTaylor`, the jet
  fields `modTwoJetField`, `modTwoJetField4` and truncated membership `modTwoCoeffsIn`.
* Stage D: `modTwoBeta`, the theta ratios `thetaTowerU`, the theta fields `thetaTowerField`,
  `thetaTowerField4`, and the Artin–Schreier generators `thetaTowerGen`.
* Stage E: `thetaTowerY`, `thetaTowerYa`.

The statements are in the stage files `ThetaTowerProd` (A0), `ThetaTowerJtp` (A1),
`ThetaTowerEta` (A2-A3), `ThetaTowerTheta` (A4-A5), `ThetaTowerLucas` (A6), `ThetaTowerDecomp`
(A7), `ThetaTowerGauge` (A8), `ModTwoBridge` (B), `ModTwoTaylor` (C1-C2), `ModTwoCoeffs` (C3),
`ModTwoField` (D1, D2, D4, D7, D8), `ModTwoClosure` (generic tools for D4-D6),
`ThetaTowerField` (D3-D6), `ModTwoJets` (E1), `ModTwoGauge` (E2-E3) and `ModTwoMain` (E4-E5 and
the final theorem).
-/

noncomputable section

open PowerSeries

namespace Ising3D

/-! ## Stage A0: Euler-type products and theta series -/

/-- `∏_{n ≥ 1} (1 - qⁿ)^{a n}`, defined coefficientwise: the factor of index `n` is `≡ 1` modulo
`qⁿ`, so the coefficient of `q^N` is that of the finite product over `n ≤ N`. -/
def thetaTowerProd {R : Type*} [CommRing R] (a : ℕ → ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun N ↦ coeff N (∏ n ∈ Finset.range N, (1 - X ^ (n + 1) : R⟦X⟧) ^ a (n + 1))

/-- Composition `f ∘ g = f(g(X))` of power series over `F₂` (`PowerSeries.subst`, typed as a
power series so that it can be composed again). -/
def modTwoComp (f g : (ZMod 2)⟦X⟧) : (ZMod 2)⟦X⟧ := PowerSeries.subst g f

/-- Euler's product `E(q) = ∏ (1 - qⁿ)` over `ℤ`. -/
def modTwoEtaInt : ℤ⟦X⟧ := thetaTowerProd fun _ ↦ 1

/-- `D(q) = ∏ (1 - qⁿ)^{n²}` over `ℤ`. -/
def modTwoDInt : ℤ⟦X⟧ := thetaTowerProd fun n ↦ n ^ 2

/-- `E(q)` modulo two. -/
def modTwoEta : (ZMod 2)⟦X⟧ := thetaTowerProd fun _ ↦ 1

/-- `D(q)` modulo two. -/
def modTwoD : (ZMod 2)⟦X⟧ := thetaTowerProd fun n ↦ n ^ 2

open Classical in
/-- `Θ(q) = Σ_{k ≥ 0} q^{k(k+1)/2} = Σ_{n > 0 odd} q^{(n²-1)/8}` over `F₂`. -/
def thetaTowerJacobi : (ZMod 2)⟦X⟧ :=
  PowerSeries.mk fun e ↦ if ∃ n : ℕ, n ^ 2 = 8 * e + 1 then 1 else 0

open Classical in
/-- `θ_{M,r}(q) = Σ_{n > 0, n ≡ ±r (mod M)} q^{(n²-1)/8}` over `F₂` (only odd `n` contribute). -/
def thetaTowerTheta (M : ℕ) (r : ℤ) : (ZMod 2)⟦X⟧ :=
  PowerSeries.mk fun e ↦
    if ∃ n : ℕ, n ^ 2 = 8 * e + 1 ∧ ((n : ZMod M) = r ∨ (n : ZMod M) = -r) then 1 else 0

/-- Level `n` (`d = 2ⁿ`, modulus `4d = 2^{n+2}`): `θ_{n,r} = θ_{2^{n+2}, r}`. The report's
`u_{m,r}` with `m = n + 2` is `θ_{n,r}/Θ`. -/
def thetaTowerLevelTheta (n : ℕ) (r : ℤ) : (ZMod 2)⟦X⟧ := thetaTowerTheta (2 ^ (n + 2)) r

/-- The `d = 2ⁿ` odd representatives `1, 3, …, 2d - 1`. -/
def thetaTowerOdd (n : ℕ) : Finset ℕ := (Finset.range (2 ^ (n + 1))).filter Odd

/-- `K_r = ∏_{m ≡ ±r (mod 4d)} (1 - q^m)` at level `n`. -/
def thetaTowerK (n : ℕ) (r : ℤ) : (ZMod 2)⟦X⟧ :=
  thetaTowerProd fun m ↦
    if (m : ZMod (2 ^ (n + 2))) = r ∨ (m : ZMod (2 ^ (n + 2))) = -r then 1 else 0

/-- The representative `ρ(m) ∈ [0, 2d]` of `±m` modulo `4d`. -/
def thetaTowerRep (n m : ℕ) : ℕ :=
  if m % 2 ^ (n + 2) ≤ 2 ^ (n + 1) then m % 2 ^ (n + 2) else 2 ^ (n + 2) - m % 2 ^ (n + 2)

/-- `T_d = ∏_{m odd} (1 - q^m)^{(m² - ρ(m)²)/(8d)}`. -/
def thetaTowerT (n : ℕ) : (ZMod 2)⟦X⟧ :=
  thetaTowerProd fun m ↦ if m % 2 = 1 then (m ^ 2 - thetaTowerRep n m ^ 2) / (8 * 2 ^ n) else 0

/-- `A_d = d(d²-1)(2d²-3)/30 = Σ_r r² ((2d-r)²-1)/8`. -/
def thetaTowerA (n : ℕ) : ℕ := 2 ^ n * (4 ^ n - 1) * (2 * 4 ^ n - 3) / 30

/-- `S_d = Σ_r r² = d(4d²-1)/3`. -/
def thetaTowerS (n : ℕ) : ℕ := 2 ^ n * (4 * 4 ^ n - 1) / 3

/-- `μ_d = (56d⁴ - 20d² - 21)/15` (odd; `μ_d = -3λ_d` in the report's notation). -/
def thetaTowerMu (n : ℕ) : ℕ := (56 * 16 ^ n - 20 * 4 ^ n - 21) / 15

/-- The gauge series `V_d = D⁷ E^{-μ_d} T_d^{8d}` (an explicit power series; no root is taken). -/
def thetaTowerV (n : ℕ) : (ZMod 2)⟦X⟧ :=
  modTwoD ^ 7 * modTwoEta⁻¹ ^ thetaTowerMu n * thetaTowerT n ^ (8 * 2 ^ n)

/-! ## Stage B: the modular bridge modulo two and the coordinate `z` -/

/-- **Bridge hypothesis** (Proposition 4.1 of the report, integral denominator-free form): with
`ν (E(s⁴)E(s⁶))⁶ = (E(s²)E(s¹²))⁶`, `v = sν`, `w = v/(1+v²)`,
`(1+v²) Φ(w) D(s²)⁴ D(s⁶)¹² = ν D(s⁴)⁸ D(s¹²)²⁴` in `ℤ[[s]]`; equivalently
`κΦ(1/κ) = s⁻¹ D(s⁴)⁸D(s¹²)²⁴/(D(s²)⁴D(s⁶)¹²)`, `κ = v + 1/v`. -/
def modTwoBridgeHyp : Prop :=
  ∀ ν : ℤ⟦X⟧,
    ν * (expand 4 four_ne_zero modTwoEtaInt * expand 6 (by norm_num) modTwoEtaInt) ^ 6 =
        (expand 2 two_ne_zero modTwoEtaInt * expand 12 (by norm_num) modTwoEtaInt) ^ 6 →
      (1 + (X * ν) ^ 2) *
          (cubicPhi.subst ((X * ν) * PowerSeries.invOfUnit (1 + (X * ν) ^ 2) 1) : ℤ⟦X⟧) *
          expand 2 two_ne_zero modTwoDInt ^ 4 * expand 6 (by norm_num) modTwoDInt ^ 12 =
        ν * expand 4 four_ne_zero modTwoDInt ^ 8 * expand 12 (by norm_num) modTwoDInt ^ 24

/-- `z(s) = s (E(s³)/E(s))¹²`, the reduction of `v`. -/
def modTwoZ : (ZMod 2)⟦X⟧ := X * (expand 3 three_ne_zero modTwoEta * modTwoEta⁻¹) ^ 12

/-- `s(z)`, the compositional inverse of `z(s)`. -/
def modTwoS : (ZMod 2)⟦X⟧ :=
  if h : IsUnit (coeff 1 modTwoZ) then modTwoZ.substInvOfIsUnit h else X

/-- `J(s) = E(s)⁻⁶ E(s³)³ D(s)³ D(s³)⁹` modulo two. -/
def modTwoJ : (ZMod 2)⟦X⟧ :=
  modTwoEta⁻¹ ^ 6 * expand 3 three_ne_zero modTwoEta ^ 3 * modTwoD ^ 3 *
    expand 3 three_ne_zero modTwoD ^ 9

/-- The actual series in the coordinate `z`: `𝔍(z) = J(s(z))`. -/
def modTwoJz : (ZMod 2)⟦X⟧ := modTwoComp modTwoJ modTwoS

/-! ## Stage C: Taylor calculus over `F₂` -/

/-- Normalised jets `∂^{[j]} f / f ∈ F₂((z))` of a power series. -/
def modTwoJet (f : (ZMod 2)⟦X⟧) (j : ℕ) : LaurentSeries (ZMod 2) :=
  ((hasseObsDeriv j f : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) / (f : LaurentSeries (ZMod 2))

/-- The normalised Taylor series `f(z+t)/f(z) = Σ_j (∂^{[j]}f/f) t^j ∈ Ω[[t]]`. -/
def modTwoNormTaylor (f : (ZMod 2)⟦X⟧) : PowerSeries (LaurentSeries (ZMod 2)) :=
  PowerSeries.mk (modTwoJet f)

/-- Fields generated by the first `N` normalised jets. -/
def modTwoJetField (f : (ZMod 2)⟦X⟧) (N : ℕ) :
    IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) :=
  IntermediateField.adjoin (RatFunc (ZMod 2)) (modTwoJet f '' Set.Iio N)

/-- Fields generated by the fourth powers of the first `N` normalised jets. -/
def modTwoJetField4 (f : (ZMod 2)⟦X⟧) (N : ℕ) :
    IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) :=
  IntermediateField.adjoin (RatFunc (ZMod 2)) ((fun j ↦ modTwoJet f j ^ 4) '' Set.Iio N)

/-- "The first `N` coefficients lie in `M`" for series over `Ω` (truncated membership). -/
def modTwoCoeffsIn (M : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) (N : ℕ)
    (F : PowerSeries (LaurentSeries (ZMod 2))) : Prop :=
  ∀ i < N, coeff i F ∈ M

/-! ## Stage D: field theory in `Ω` over `k = F₂(z)` -/

/-- `β = z/(1+z)⁴`, the coordinate `x = Δ(s)` of the theta tower, as a rational function of `z`. -/
def modTwoBeta : RatFunc (ZMod 2) := RatFunc.X / (1 + RatFunc.X) ^ 4

/-- The theta ratios `u_{n,r} = θ_{n,r}(g)/Θ(g) ∈ Ω` at the point `q = g(z)`. -/
def thetaTowerU (g : (ZMod 2)⟦X⟧) (n : ℕ) (r : ℤ) : LaurentSeries (ZMod 2) :=
  ((modTwoComp (thetaTowerLevelTheta n r) g : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
    ((modTwoComp thetaTowerJacobi g : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2))

/-- All theta ratios of levels `≤ n`. -/
def thetaTowerGens (g : (ZMod 2)⟦X⟧) (n : ℕ) : Set (LaurentSeries (ZMod 2)) :=
  {u | ∃ l ≤ n, ∃ r ∈ thetaTowerOdd l, u = thetaTowerU g l r}

/-- The theta field `L_d = F₂(z)(u_{l,r} : l ≤ n)` at the point `g` (`d = 2ⁿ`). -/
def thetaTowerField (g : (ZMod 2)⟦X⟧) (n : ℕ) :
    IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) :=
  IntermediateField.adjoin (RatFunc (ZMod 2)) (thetaTowerGens g n)

/-- The Frobenius-twisted theta field `F₂(z)(u⁴_{l,r} : l ≤ n)`. -/
def thetaTowerField4 (g : (ZMod 2)⟦X⟧) (n : ℕ) :
    IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) :=
  IntermediateField.adjoin (RatFunc (ZMod 2)) ((fun u ↦ u ^ 4) '' thetaTowerGens g n)

/-- The Artin–Schreier generators `b₀ = 0`, `b_{n+1} = u_{n,1}` at the `b`-point. -/
def thetaTowerGen (n : ℕ) : LaurentSeries (ZMod 2) :=
  if n = 0 then 0 else thetaTowerU modTwoS (n - 1) 1

/-! ## Stage E: jet extraction -/

/-- `Y = Θ(s(z)) = E(s(z))³`. -/
def thetaTowerY : (ZMod 2)⟦X⟧ := modTwoComp thetaTowerJacobi modTwoS

/-- `Y_a = Θ(s(z)³) = E(s(z)³)³`. -/
def thetaTowerYa : (ZMod 2)⟦X⟧ := modTwoComp thetaTowerJacobi (modTwoS ^ 3)

end Ising3D
