import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.Theta.Series.Definitions

/-!
# Theorem 1.3 of the article on the cubic Ising model: definitions

Definitions for Theorem 1.3 ("algebraic independence of the thermodynamic jets") of the article
"Non-Holonomicity, Algebraic Independence, and Transcendence in the Three-Dimensional Ising
Model". The variable is `z = tanh K`; the library's series `p = isotropicSeries` is in `t = z²`,
so `F(z) = p(z²)` and `G = exp F = E(z²)` with `E = exp p ∈ 1 + tℤ⟦t⟧`.

* The germs `artIndepF`, `artIndepFQ`, `artIndepH`, `artIndepHQ`, `artIndepG`, `artIndepP` and
  `artIndepEnergy`.
* The logarithmic derivative `artIndepLogDeriv`, the jet family `artIndepJetFamily` and the
  weighted spans `artIndepWeightSpan` of Sections 6-7.

The statements are in `ArtTowerGrowth` (Theorem 6.4, with `ArtTower*.lean`), `ArtIndepDescent`
(Lemma 7.1 and generic transcendence tools), `ArtIndepHilbert` and `ArtIndepWeight` (Lemma 7.2),
`ArtIndepLog` (Lemmas 8.1-8.2) and `ArtIndepMain` (Proposition 7.3 and Theorem 1.3).
-/

noncomputable section

open PowerSeries

namespace Ising3D

/-- The reduced free energy `F(z) = p(z²)` in `ℂ⟦z⟧`. -/
def artIndepF : ℂ⟦X⟧ := map (algebraMap ℚ ℂ) (expand 2 two_ne_zero isotropicSeries)

/-- The same germ with rational coefficients, `F(z) = p(z²) ∈ ℚ⟦z⟧`. -/
def artIndepFQ : ℚ⟦X⟧ := expand 2 two_ne_zero isotropicSeries

/-- `H = F'` (internal energy up to an affine change), with rational coefficients. -/
def artIndepHQ : ℚ⟦X⟧ := PowerSeries.derivative artIndepFQ

/-- `H = F'` in `ℂ⟦z⟧`. -/
def artIndepH : ℂ⟦X⟧ := PowerSeries.derivative artIndepF

/-- The normalised unit `G = exp F`, i.e. `G(z) = E(z²)` with `E = exp p`. -/
def artIndepG : ℂ⟦X⟧ :=
  map (algebraMap ℚ ℂ)
    (expand 2 two_ne_zero ((PowerSeries.exp ℚ).subst isotropicSeries : ℚ⟦X⟧))

/-- The pressure `P = log 2 - (3/2) log(1 - z²) + F`; the middle term is
`Σ_{n ≥ 2, n even} (3/n) zⁿ`. -/
def artIndepP : ℂ⟦X⟧ :=
  C (Real.log 2 : ℂ) + mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) + artIndepF

/-- The energy per site `u = -J (3z + (1 - z²) H)` for a coupling `J`. -/
def artIndepEnergy (J : ℂ) : ℂ⟦X⟧ := -(C J * (3 * X + (1 - X ^ 2) * artIndepH))

/-- The logarithmic derivative `h = g'/g` of a rational power series. -/
def artIndepLogDeriv (g : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.derivative g * g⁻¹

/-- The family `(z, h, h', …, h^{(r)})` of `r + 2` series. -/
def artIndepJetFamily (h : ℚ⟦X⟧) (r : ℕ) : Fin (r + 2) → ℚ⟦X⟧ :=
  fun i ↦ if (i : ℕ) = 0 then X else (fun f : ℚ⟦X⟧ ↦ PowerSeries.derivative f)^[(i : ℕ) - 1] h

/-- The weighted polynomial span `𝒲_f(N) ⊆ F₂⸨z⸩`: the `F₂`-span of the monomials
`z^k Π_j a_j(f)^{e_j}` of weight `k + Σ_j j e_j ≤ N`, `a_j(f) = ∂^{[j]} f / f` (Section 6). -/
def artIndepWeightSpan (f : (ZMod 2)⟦X⟧) (N : ℕ) :
    Submodule (ZMod 2) (LaurentSeries (ZMod 2)) :=
  Submodule.span (ZMod 2) {w | ∃ (k : ℕ) (e : ℕ →₀ ℕ), k + e.sum (fun j m ↦ j * m) ≤ N ∧
    w = ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k * e.prod (fun j m ↦ modTwoJet f j ^ m)}

end Ising3D
