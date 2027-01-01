import Ising.Shared.Lattice.Periods.LatticePeriodMain
import Ising.Shared.ModularForms.Ramanujan.Main
import Ising.Shared.Lattice.Periods.CubicPhiMain

/-!
# The level-six Euler-product bridge: definitions

Proposition 4.1 ("modular Euler-product bridge") identifies the lattice return product `Φ` of
the simple cubic lattice, evaluated at an eta quotient of level six, with a quotient of the
Euler products `D(q) = ∏ (1 - qⁿ)^{n²}`. This file contains the definitions of the route that
proves it without modular forms; the variable `X` plays the role of `s`, of `q = s²`, or of the
Hauptmodul `h`, as indicated.

* generic: the Euler operator `bridgeTheta`, the substitution `bridgeExpand d` (`F ↦ F(X^d)`),
  the Euler products `bridgeEulerProd R e = ∏ (1 - X^k)^{e k}` over a commutative ring `R`
  (`bridgeEta R`, `bridgeDq R`), and the solution `bridgeLogSol L` of `θG = L G`;
* variable `q`: `bridgePhiEven` (`Φ(t) = Φ₁(t²)`), `bridgeWq`, `bridgeG`, `bridgeXq`,
  `bridgeRHSq`;
* variable `s`: `bridgePhi`, `bridgeW`, `bridgeV`, `bridgeRHS`;
* variable `h`: `bridgeP = (1 - h)(1 - 9h)`, `bridgeWh = P u²` (`u = latticePeriodU`), the
  mirror map `bridgeMirror` (`W θq = q`), the pull-back `bridgePull` (`F ↦ F(q(h))`),
  `bridgeEh`, `bridgeAh`, `bridgeXh`, `bridgeGh`, the twelve polynomials `bridgeAlpha`,
  `bridgeBeta`, `bridgeGamma`, the candidate `bridgeZ2 d` for `E₂(q^d)`, the system
  `bridgeRamSys`, the third-order operator `bridgeM` and the common logarithmic derivative
  `bridgeLD`.

The Apéry-like series `u`, the lattice period `𝒫` and the Eisenstein series are the library's
`latticePeriodU`, `latticePeriodP`, `ramSysE2`, `ramSysE4`, `ramSysE6`.
-/

open PowerSeries

namespace Ising3D

noncomputable section

/-! ### Operators and generic series -/

/-- The Euler operator `θ = X · d/dX` on `ℚ⟦X⟧` (the rational instance of
`latticePeriodTheta`). -/
def bridgeTheta (F : ℚ⟦X⟧) : ℚ⟦X⟧ := X * derivative F

/-- The substitution `F ↦ F(X^d)` for `d ≥ 1`, as an algebra endomorphism: Mathlib's
`PowerSeries.expand`, the hypothesis `d ≠ 0` being supplied by type-class inference. -/
abbrev bridgeExpand {R : Type*} [CommRing R] (d : ℕ) [NeZero d] : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  PowerSeries.expand d (NeZero.ne d)

/-- The Euler product `∏_{k ≥ 1} (1 - X^k)^{e k}` over a commutative ring `R`, defined
coefficientwise by the finite products: the coefficient of `Xⁿ` is that of
`∏_{k = 1}^{n} (1 - X^k)^{e k}` (the factors with `k > n` do not affect it). -/
def bridgeEulerProd (R : Type*) [CommRing R] (e : ℕ → ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff n (∏ k ∈ Finset.range n, ((1 : R⟦X⟧) - X ^ (k + 1)) ^ e (k + 1))

/-- Euler's product `E(q) = ∏_{n ≥ 1} (1 - qⁿ)` over a commutative ring `R`. -/
def bridgeEta (R : Type*) [CommRing R] : R⟦X⟧ := bridgeEulerProd R fun _ ↦ 1

/-- The product `D(q) = ∏_{n ≥ 1} (1 - qⁿ)^{n²}` over a commutative ring `R`. -/
def bridgeDq (R : Type*) [CommRing R] : R⟦X⟧ := bridgeEulerProd R fun k ↦ k ^ 2

/-- The coefficients of the solution of `θG = L G`, `G(0) = 1` (for `L(0) = 0`), given by the
recursion `(n + 1) G_{n+1} = ∑_{i ≤ n} L_{i+1} G_{n-i}`. -/
def bridgeLogSolCoeff (L : ℚ⟦X⟧) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), coeff (i + 1) L * bridgeLogSolCoeff L (n - i)) / (n + 1)

/-- The power series with coefficients `bridgeLogSolCoeff L`: the solution of `θG = L G` with
`G(0) = 1`, i.e. `G = exp (∫ L / X)`. -/
def bridgeLogSol (L : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk (bridgeLogSolCoeff L)

/-! ### The objects of Proposition 4.1 -/

/-- The lattice return product `Φ` of the simple cubic lattice over `ℚ`: the image of
`cubicPhi`. -/
def bridgePhi : ℚ⟦X⟧ := PowerSeries.map (Int.castRingHom ℚ) cubicPhi

/-- The even part `Φ₁` of the lattice return product, `Φ(t) = Φ₁(t²)`. -/
def bridgePhiEven : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ ((coeff (2 * n) cubicPhi : ℤ) : ℚ)

/-- `w(s) = (E(s²) E(s¹²) / (E(s⁴) E(s⁶)))⁶` (variable `s`). -/
def bridgeW : ℚ⟦X⟧ :=
  (bridgeExpand 2 (bridgeEta ℚ) * bridgeExpand 12 (bridgeEta ℚ) *
    (bridgeExpand 4 (bridgeEta ℚ) * bridgeExpand 6 (bridgeEta ℚ))⁻¹) ^ 6

/-- `v(s) = s · w(s) = s (E(s²) E(s¹²) / (E(s⁴) E(s⁶)))⁶`. -/
def bridgeV : ℚ⟦X⟧ := X * bridgeW

/-- `D(s⁴)⁸ D(s¹²)²⁴ / (D(s²)⁴ D(s⁶)¹²)` (variable `s`). -/
def bridgeRHS : ℚ⟦X⟧ :=
  bridgeExpand 4 (bridgeDq ℚ) ^ 8 * bridgeExpand 12 (bridgeDq ℚ) ^ 24 *
    (bridgeExpand 2 (bridgeDq ℚ) ^ 4 * bridgeExpand 6 (bridgeDq ℚ) ^ 12)⁻¹

/-- `w̃(q) = (E(q) E(q⁶) / (E(q²) E(q³)))⁶` (variable `q`), so that `w(s) = w̃(s²)`. -/
def bridgeWq : ℚ⟦X⟧ :=
  (bridgeEta ℚ * bridgeExpand 6 (bridgeEta ℚ) *
    (bridgeExpand 2 (bridgeEta ℚ) * bridgeExpand 3 (bridgeEta ℚ))⁻¹) ^ 6

/-- The eta quotient `g(q) = q (E(q) E(q⁶) / (E(q²) E(q³)))¹²`, so that `g(s²) = v(s)²`. -/
def bridgeG : ℚ⟦X⟧ := X * bridgeWq ^ 2

/-- `x(q) = g / (1 + g)² = 1/κ²`. -/
def bridgeXq : ℚ⟦X⟧ := bridgeG * ((1 + bridgeG) ^ 2)⁻¹

/-- `D(q²)⁸ D(q⁶)²⁴ / (D(q)⁴ D(q³)¹²)` (variable `q`). -/
def bridgeRHSq : ℚ⟦X⟧ :=
  bridgeExpand 2 (bridgeDq ℚ) ^ 8 * bridgeExpand 6 (bridgeDq ℚ) ^ 24 *
    (bridgeDq ℚ ^ 4 * bridgeExpand 3 (bridgeDq ℚ) ^ 12)⁻¹

/-! ### The Apéry side (variable `h`) -/

/-- `P(h) = (1 - h)(1 - 9h)`. -/
def bridgeP : ℚ⟦X⟧ := (1 - X) * (1 - 9 * X)

/-- `W = P u² = 1/ω`, where `u = ∑ aₙ hⁿ` is the Apéry-like series `latticePeriodU` and
`ω = θ_h log q` for the mirror map `q(h)`. -/
def bridgeWh : ℚ⟦X⟧ := bridgeP * latticePeriodU ^ 2

/-- The mirror map `q(h) = h + O(h²)`, the solution of `W θ_h q = q`. -/
def bridgeMirror : ℚ⟦X⟧ := X * bridgeLogSol (bridgeWh⁻¹ - 1)

/-- The mirror map has no constant term. -/
theorem bridge_mirror_constantCoeff : constantCoeff bridgeMirror = 0 := by
  simp [bridgeMirror]

/-- The mirror map may be substituted into power series. -/
theorem bridge_mirror_hasSubst : HasSubst bridgeMirror :=
  HasSubst.of_constantCoeff_zero' bridge_mirror_constantCoeff

/-- The pull-back `F ↦ F(q(h))` along the mirror map, as an algebra homomorphism. -/
def bridgePull : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := PowerSeries.substAlgHom bridge_mirror_hasSubst

/-- `E = 1 - 9h²`. -/
def bridgeEh : ℚ⟦X⟧ := 1 - 9 * X ^ 2

/-- `A = (1 - 18h + 9h²)(1 - 2h + 9h²) = 1 - 20h + 54h² - 180h³ + 81h⁴`. -/
def bridgeAh : ℚ⟦X⟧ := (1 - 18 * X + 9 * X ^ 2) * (1 - 2 * X + 9 * X ^ 2)

/-- `x(h) = h (1 - h)(1 - 9h) / (1 - 9h²)²`. -/
def bridgeXh : ℚ⟦X⟧ := X * bridgeP * (bridgeEh ^ 2)⁻¹

/-- `g(h) = h (1 - 9h) / (1 - h)`. -/
def bridgeGh : ℚ⟦X⟧ := X * (1 - 9 * X) * (1 - X)⁻¹

/-- The polynomials `α_d` (`d = 1, 2, 3, 6`; zero otherwise):
`E₂(q^d) = (12/d) P u θu + α_d u²`. -/
def bridgeAlpha : ℕ → ℚ⟦X⟧
  | 1 => 1 - 66 * X + 81 * X ^ 2
  | 2 => 1 - 24 * X + 27 * X ^ 2
  | 3 => 1 - 18 * X + 33 * X ^ 2
  | 6 => 1 - 12 * X + 15 * X ^ 2
  | _ => 0

/-- The polynomials `β_d` (`d = 1, 2, 3, 6`; zero otherwise): `E₄(q^d) = β_d u⁴`. -/
def bridgeBeta : ℕ → ℚ⟦X⟧
  | 1 => 1 + 228 * X + 270 * X ^ 2 - 972 * X ^ 3 + 729 * X ^ 4
  | 2 => 1 - 12 * X + 270 * X ^ 2 - 972 * X ^ 3 + 729 * X ^ 4
  | 3 => 1 - 12 * X + 30 * X ^ 2 + 228 * X ^ 3 + 9 * X ^ 4
  | 6 => 1 - 12 * X + 30 * X ^ 2 - 12 * X ^ 3 + 9 * X ^ 4
  | _ => 0

/-- The polynomials `γ_d` (`d = 1, 2, 3, 6`; zero otherwise): `E₆(q^d) = γ_d u⁶`. -/
def bridgeGamma : ℕ → ℚ⟦X⟧
  | 1 => 1 - 522 * X - 9477 * X ^ 2 + 18468 * X ^ 3 - 24057 * X ^ 4 + 39366 * X ^ 5 -
      19683 * X ^ 6
  | 2 => 1 - 18 * X - 405 * X ^ 2 + 4860 * X ^ 3 - 24057 * X ^ 4 + 39366 * X ^ 5 -
      19683 * X ^ 6
  | 3 => 1 - 18 * X + 99 * X ^ 2 - 684 * X ^ 3 + 3159 * X ^ 4 + 1566 * X ^ 5 - 27 * X ^ 6
  | 6 => 1 - 18 * X + 99 * X ^ 2 - 180 * X ^ 3 + 135 * X ^ 4 + 54 * X ^ 5 - 27 * X ^ 6
  | _ => 0

/-- The candidate for `E₂(q(h)^d)`: `(12/d) P u θu + α_d u²`. -/
def bridgeZ2 (d : ℕ) : ℚ⟦X⟧ :=
  ((12 : ℚ) / d) • (bridgeP * latticePeriodU * bridgeTheta latticePeriodU) +
    bridgeAlpha d * latticePeriodU ^ 2

/-- The `d`-scaled Ramanujan system pulled back to the variable `h` and multiplied by
`W = 1/ω`: `12 W θA = d (A² - B)`, `3 W θB = d (A B - C)`, `2 W θC = d (A C - B²)`. -/
def bridgeRamSys (W : ℚ⟦X⟧) (d : ℕ) (A B C : ℚ⟦X⟧) : Prop :=
  12 * W * bridgeTheta A = (d : ℚ⟦X⟧) * (A ^ 2 - B) ∧
  3 * W * bridgeTheta B = (d : ℚ⟦X⟧) * (A * B - C) ∧
  2 * W * bridgeTheta C = (d : ℚ⟦X⟧) * (A * C - B ^ 2)

/-- The third-order operator `M = m₃ θ³ + m₂ θ² + m₁ θ + m₀` in `θ = θ_h` annihilating
`(1 - 9h²) u²` (the symmetric square of the `u`-equation, with gauge `1 - 9h²`):
`m₃ = P² E³`, `m₂ = -6h P E² (45h² - 18h + 5)`,
`m₁ = -2h E (8019h⁶ - 20250h⁵ + 18549h⁴ - 10188h³ + 2061h² - 250h + 11)`,
`m₀ = -6h A (81h⁴ - 162h³ + 162h² - 18h + 1)`. -/
def bridgeM (F : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  bridgeP ^ 2 * bridgeEh ^ 3 * bridgeTheta (bridgeTheta (bridgeTheta F)) -
  6 * X * bridgeP * bridgeEh ^ 2 * (45 * X ^ 2 - 18 * X + 5) * bridgeTheta (bridgeTheta F) -
  2 * X * bridgeEh * (8019 * X ^ 6 - 20250 * X ^ 5 + 18549 * X ^ 4 - 10188 * X ^ 3 +
    2061 * X ^ 2 - 250 * X + 11) * bridgeTheta F -
  6 * X * (1 - 18 * X + 9 * X ^ 2) * (1 - 2 * X + 9 * X ^ 2) *
    (81 * X ^ 4 - 162 * X ^ 3 + 162 * X ^ 2 - 18 * X + 1) * F

/-- The common logarithmic derivative (times `P`) of the two sides of Proposition 4.1 pulled
back to `h`: `½ (1 - 18h + 9h²) - ½ A u²`. -/
def bridgeLD : ℚ⟦X⟧ :=
  (1 / 2 : ℚ) • ((1 - 18 * X + 9 * X ^ 2) - bridgeAh * latticePeriodU ^ 2)

end

end Ising3D
