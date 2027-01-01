import Ising.Shared.Criticality.WalkBounds.Definitions
import Ising.Shared.Anisotropic.DifferentialEquations.Definitions

/-!
# The low-temperature obstruction: definitions

Upstream target LT-ISING-ODE-001 (handoff `low-temperature-obstruction-formalization-2026-11-30`,
contract `LT-ISING-FORMALIZATION-001`). Zero-field Ising model on `ℤ³` with plus spins outside the
cube `Λ_L = [0, L)³`, couplings `K_x` and `K_y = K_z = K_⊥`, `q = e^{-4K_x}`, `u = e^{-4K_⊥}`.

* `lowT_bdry i S`: the direction-`i` bonds `{v, v + e_i}` of `ℤ³` with exactly one end in `S`,
  encoded by their lower end `v`; `lowT_A S = |∂_x S|/2`, `lowT_B S = (|∂_y S| + |∂_z S|)/2`.
* `lowT_d m = ⌊m²/4⌋`.
* `lowT_Xi L = Σ_{S ⊆ Λ_L} q^{A(S)} u^{B(S)} ∈ ℤ[q, u]`, its formal logarithm `lowT_logXi L`, and
  the formal reduced pressure `lowT_freeEnergy`, the limit of `L^{-3} log Ξ_L` coefficientwise.
* `lowT_Z L K_x K_⊥`: the plus-boundary partition function (with the bonds meeting `Λ_L`).
* `lowT_SatisfiesADEu G`: `G(q, u)` satisfies an algebraic differential equation in `u` alone,
  over `ℂ(q, u)` (`q` held constant): a nonzero polynomial with coefficients in `ℂ[q, u]`
  vanishes on `G, δG, δ²G, …`, `δ = u ∂/∂u`. `lowT_SatisfiesADEuOrd`: the same with `∂/∂u`.
* Planar notions: `lowT_pbdry`, `lowT_pB` (half the planar edge boundary), rectangles.
-/

open Filter Topology

namespace Ising3D

/-- The direction-`i` bonds `{v, v + e_i}` with exactly one end in `S`, encoded by the lower end
`v` (bonds to sites outside a box are included). -/
def lowT_bdry (i : Fin 3) (S : Finset Site) : Finset Site :=
  (S ∪ S.image (· - unitVec i)).filter fun v ↦ (v ∈ S) ≠ (v + unitVec i ∈ S)

/-- `A(S) = |∂_x S| / 2`. -/
def lowT_A (S : Finset Site) : ℕ := (lowT_bdry 0 S).card / 2

/-- `B(S) = (|∂_y S| + |∂_z S|) / 2`. -/
def lowT_B (S : Finset Site) : ℕ := ((lowT_bdry 1 S).card + (lowT_bdry 2 S).card) / 2

/-- `d(m) = ⌊m² / 4⌋`. -/
def lowT_d (m : ℕ) : ℕ := m ^ 2 / 4

/-- The cube `Λ_L = [0, L)³`. -/
def lowT_cube (L : ℕ) : Finset Site := box fun _ ↦ L

/-- `Ξ_L(q, u) = Σ_{S ⊆ Λ_L} q^{A(S)} u^{B(S)}`, variable `0` is `q`, variable `1` is `u`. -/
noncomputable def lowT_Xi (L : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ S ∈ (lowT_cube L).powerset, MvPolynomial.X 0 ^ lowT_A S * MvPolynomial.X 1 ^ lowT_B S

/-- The formal logarithm `log Ξ_L = Σ_{k ≥ 1} (-1)^{k+1} (Ξ_L - 1)^k / k ∈ ℚ[[q, u]]`. -/
noncomputable def lowT_logXi (L : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  (PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) (lowT_Xi L) : MvPowerSeries (Fin 2) ℚ) - 1)

/-- The formal reduced pressure `f(q, u)`: the coefficientwise limit of `L^{-3} log Ξ_L`. -/
noncomputable def lowT_freeEnergy : MvPowerSeries (Fin 2) ℚ := fun e ↦
  limUnder atTop fun L : ℕ ↦ MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3

/-- The exponent of the monomial `q^a u^m`. -/
noncomputable def lowT_mono (a m : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 m

/-- The plus-boundary partition function of `Λ_L` with couplings `(K_x, K_⊥, K_⊥)`: free spins on
`Λ_L`, plus spins outside, and every bond meeting `Λ_L` counted once. -/
noncomputable def lowT_Z (L : ℕ) (Kx Kp : ℝ) : ℝ :=
  quickEvalHt_sum (lowT_cube L) (quickEvalHt_plusBonds (lowT_cube L)) ![Kx, Kp, Kp] fun _ ↦ 1

/-- `G(q, u)` satisfies an algebraic differential equation in `u` alone over `ℂ(q, u)`: a nonzero
polynomial with coefficients in `ℂ[q, u]` vanishes on the jets `δ^a G`, `δ = u ∂/∂u`
(`mixedJet G a 0`). Denominators in `ℂ(q, u)` can be cleared, so this is the general case. -/
def lowT_SatisfiesADEu (G : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧
    MvPolynomial.aeval (fun a : ℕ ↦ mixedJet G a 0) P = 0

/-- The same with the ordinary derivative `∂/∂u` in place of `δ`. -/
def lowT_SatisfiesADEuOrd (G : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧
    MvPolynomial.aeval (fun a : ℕ ↦ (⇑(MvPowerSeries.pderiv 1))^[a] G) P = 0

/-! ## Planar notions -/

/-- The planar bonds `{v, v + e}` with exactly one end in `T`, encoded by the lower end. -/
def lowT_pbdry (e : ℤ × ℤ) (T : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (T ∪ T.image (· - e)).filter fun v ↦ (v ∈ T) ≠ (v + e ∈ T)

/-- `b(T)`: half the cardinality of the complete nearest-neighbour edge boundary of `T ⊆ ℤ²`. -/
def lowT_pB (T : Finset (ℤ × ℤ)) : ℕ :=
  ((lowT_pbdry (1, 0) T).card + (lowT_pbdry (0, 1) T).card) / 2

/-- `a` and `b` are balanced with sum `n`: `{a, b} = {⌊n/2⌋, ⌈n/2⌉}`. -/
def lowT_Balanced (n a b : ℕ) : Prop :=
  (a = n / 2 ∧ b = n - n / 2) ∨ (b = n / 2 ∧ a = n - n / 2)

/-- The filled rectangle `[y₀, y₀ + a) × [z₀, z₀ + b) ⊆ ℤ²`. -/
def lowT_rect (y₀ z₀ : ℤ) (a b : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico y₀ (y₀ + a) ×ˢ Finset.Ico z₀ (z₀ + b)

/-- The filled rectangle `{x₀} × [y₀, y₀ + a) × [z₀, z₀ + b) ⊆ ℤ³` in the plane `x = x₀`. -/
def lowT_prect (x₀ y₀ z₀ : ℤ) (a b : ℕ) : Finset Site :=
  (lowT_rect y₀ z₀ a b).image fun p ↦ ![x₀, p.1, p.2]

end Ising3D
