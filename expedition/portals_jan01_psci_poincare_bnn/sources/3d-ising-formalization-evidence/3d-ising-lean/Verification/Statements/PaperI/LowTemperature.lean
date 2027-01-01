import Verification.Statements.PaperI.MixedJets
import Verification.Statements.PaperI.PlusBoundary

noncomputable section

namespace Ising3D

/-! ## The formal low-temperature series

At low temperature `q` and `u` now stand for exponentials of the couplings.
Count bonds crossing the boundary of the minus-spin set, group configurations
by their exponents `(A,B)` and take the logarithm of `Ξ_L`. The formal part of
Theorem 3.1 proves convergence of each coefficient after division by `L³`.
-/

section
open Filter Topology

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

end

end Ising3D
