import Ising.Shared.Arithmetic.Algebraization.Main

/-!
# Theorem 1.4 of the article: transcendence over `Mer(ℂ)`

`artMer_main`: the germs `F, H, G, P`, the energy `u` (`J ≠ 0`) and every `𝒵` with
`𝒵² (1 - z²)³ = 4 G²` are transcendental over the field `Mer(ℂ)` of functions meromorphic on
`ℂ` (embedded in `ℂ⸨z⸩` by Laurent expansion at `0`).

The proof combines the conditional form `artMer_main_of_algebraization` (`ArtMerCond.lean`) with
the arithmetic algebraisation theorem, Proposition 9.3 of the article, proved in
`ArtAlg*.lean` (`artAlg_algebraization`) by plane complex analysis: holomorphic local roots off a
discrete set, chains of overlapping discs, a mean-value comparison of Harnack type from the
Poisson–Jensen formula, Jensen's formula for the norm over all roots, and Siegel's lemma.
-/

open PowerSeries Filter Topology
open scoped Polynomial

namespace Ising3D

/-- **Arithmetic algebraisation (Proposition 9.3).** A convergent power series with rational
coefficients and denominators `d_N ≤ D^{N+1}` that is algebraic over `Mer(ℂ)` is algebraic over
`ℂ(z)`. -/
theorem artMer_algebraization (f : ℚ⟦X⟧) (D : ℕ) (hD : 1 ≤ D)
    (hden : ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ^ (N + 1) ∧
      ∀ n ≤ N, ∃ a : ℤ, (d : ℚ) * coeff n f = a)
    (ρ : ℝ) (hρ : 0 < ρ) (hconv : Summable fun n ↦ |((coeff n f : ℚ) : ℝ)| * ρ ^ n)
    (halg : ¬ artMerTranscendental (map (algebraMap ℚ ℂ) f)) :
    IsAlgebraic ℂ[X] (map (algebraMap ℚ ℂ) f) :=
  artAlg_algebraization f D hD hden ρ hρ hconv halg

/-- **Transcendence over `Mer(ℂ)` (Theorem 1.4).** `F, H, G, P, u` (`J ≠ 0`) and the
partition function per site `𝒵` (any `𝒵` with `𝒵²(1 - z²)³ = 4G²`) are transcendental over
`Mer(ℂ)`. -/
theorem artMer_main :
    artMerTranscendental artMerF ∧ artMerTranscendental artMerH ∧
      artMerTranscendental artMerG ∧ artMerTranscendental artMerP ∧
      (∀ J : ℂ, J ≠ 0 → artMerTranscendental (artMerEnergy J)) ∧
      ∀ Zs : ℂ⟦X⟧, Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerG ^ 2 → artMerTranscendental Zs :=
  artMer_main_of_algebraization artAlg_algebraization

end Ising3D
