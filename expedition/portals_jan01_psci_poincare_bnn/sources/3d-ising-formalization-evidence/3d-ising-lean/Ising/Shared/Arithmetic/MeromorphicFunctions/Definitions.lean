import Ising.Shared.Foundations.PressureSeries

/-!
# Theorem 1.4 of the article: definitions

Definitions for Theorem 1.4 of the article "Non-Holonomicity, Algebraic Independence, and
Transcendence in the Three-Dimensional Ising Model": the thermodynamic germs `F, H, G, P, u` in
the variable `z = tanh K`, the sum of a complex power series, and transcendence of a germ over
the field `Mer(ℂ)` of functions meromorphic on `ℂ`.

The library's series `p = isotropicSeries` is in `t = z²`, so `F(z) = p(z²)` and
`G = exp F = E(z²)` with `E = exp p ∈ 1 + tℤ⟦t⟧`. The germs carry the prefix `artMer` (they are
the germs `artIndepF, …` of the skeleton of Theorems 1.3-1.4, which belong to the files of
Theorem 1.3; the definitions are identical).

Transcendence over `Mer(ℂ)` (`artMerTranscendental`) is stated without a field structure on
`Mer(ℂ)`: no relation `Σ_{i ≤ n} c_i(z) h(z)^i = 0` near `0` with meromorphic `c_i` on `ℂ` not
all identically zero near `0`.
-/

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial

namespace Ising3D

/-! ## The thermodynamic germs in the variable `z` -/

/-- The reduced free energy `F(z) = p(z²)` in `ℂ⟦z⟧`. -/
def artMerF : ℂ⟦X⟧ := map (algebraMap ℚ ℂ) (expand 2 two_ne_zero isotropicSeries)

/-- The same germ with rational coefficients, `F(z) = p(z²) ∈ ℚ⟦z⟧`. -/
def artMerFQ : ℚ⟦X⟧ := expand 2 two_ne_zero isotropicSeries

/-- `H = F'` (internal energy up to an affine change), with rational coefficients. -/
def artMerHQ : ℚ⟦X⟧ := PowerSeries.derivative artMerFQ

/-- `H = F'` in `ℂ⟦z⟧`. -/
def artMerH : ℂ⟦X⟧ := PowerSeries.derivative artMerF

/-- The normalised unit `G = exp F`, i.e. `G(z) = E(z²)` with `E = exp p`. -/
def artMerG : ℂ⟦X⟧ :=
  map (algebraMap ℚ ℂ)
    (expand 2 two_ne_zero ((PowerSeries.exp ℚ).subst isotropicSeries : ℚ⟦X⟧))

/-- The pressure `P = log 2 - (3/2) log(1 - z²) + F`; the middle term is
`Σ_{n ≥ 2, n even} (3/n) zⁿ`. -/
def artMerP : ℂ⟦X⟧ :=
  C (Real.log 2 : ℂ) + mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) + artMerF

/-- The energy per site `u = -J (3z + (1 - z²) H)` for a coupling `J`. -/
def artMerEnergy (J : ℂ) : ℂ⟦X⟧ := -(C J * (3 * X + (1 - X ^ 2) * artMerH))

/-! ## Transcendence over `Mer(ℂ)` -/

/-- The sum `h(z) = Σ hₙ zⁿ` of a complex power series (meaningful on its disc of convergence). -/
def artMerSum (h : ℂ⟦X⟧) (z : ℂ) : ℂ := ∑' n, coeff n h * z ^ n

/-- `h` is transcendental over `Mer(ℂ)` (embedded in `ℂ⸨z⸩` by Laurent expansion at `0`): for
meromorphic `c_0, …, c_n` on `ℂ`, not all identically zero near `0`, the germ
`Σ_i c_i(z) h(z)^i` is not identically zero on a punctured neighbourhood of `0`. -/
def artMerTranscendental (h : ℂ⟦X⟧) : Prop :=
  ∀ (n : ℕ) (c : Fin (n + 1) → ℂ → ℂ), (∀ i, MeromorphicOn (c i) Set.univ) →
    (∃ i, ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), c i z = 0) →
      ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∑ i, c i z * artMerSum h z ^ (i : ℕ) = 0

end Ising3D
