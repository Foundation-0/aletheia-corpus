import Ising.Shared.Theta.Growth.GrowthAndTransport
import Ising.Shared.Arithmetic.Independence.Conditional

/-!
# Theorem 6.4 of the article from stages C0-C5: the growth statement

The growth statement `artIndep_growthStatement` (`ArtIndepCond.lean`), the only hypothesis of the
conditional Theorem 1.3 `artIndep_main_of_growth`, follows from the stage C5 statements
`artIndep_superquadratic_U` (`dim 𝒲_U(N)/N²` unbounded) and `artIndep_weight_transport`
(`dim 𝒲_U(N) ≤ dim 𝒲_Ḡ(16N)`): `C (16N + 1)² ≤ 256 C (N + 1)² < dim 𝒲_U(N) ≤ dim 𝒲_Ḡ(16N)`.
The weighted span `artTower_WeightSpan` of stage C5 is the skeleton's `artIndepWeightSpan`
(`artTowerC5_weightSpan_eq`, by definition).
-/

open PowerSeries

namespace Ising3D

/-- The weighted span of stage C5 is the weighted span `𝒲_f(N)` of the skeleton (both are the
`F₂`-span of the monomials `z^k Π_j a_j(f)^{e_j}` of weight `≤ N`). -/
theorem artTowerC5_weightSpan_eq (f : (ZMod 2)⟦X⟧) (N : ℕ) :
    artTower_WeightSpan f N = artIndepWeightSpan f N :=
  rfl

/-- **Theorem 6.4 (superquadratic growth).** For every `E ∈ 1 + tℤ⟦t⟧` with `exp p = E` and
`G(z) = E(z²)`, `dim_{F₂} 𝒲_{Ḡ}(N) / N²` is unbounded: this is the growth statement, the
hypothesis of the conditional form `artIndep_main_of_growth` of Theorem 1.3. -/
theorem artTower_growthStatement_holds : artIndep_growthStatement := by
  intro E hE1 hE C
  obtain ⟨N, hN⟩ := artIndep_superquadratic_U (256 * C)
  refine ⟨16 * N, ?_⟩
  rw [← artTowerC5_weightSpan_eq]
  calc C * (16 * N + 1) ^ 2 ≤ 256 * C * (N + 1) ^ 2 := by
        have h : (16 * N + 1) ^ 2 ≤ 256 * (N + 1) ^ 2 := by
          have h1 : (16 * N + 1) ^ 2 ≤ (16 * (N + 1)) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          rwa [mul_pow, show (16 : ℕ) ^ 2 = 256 by norm_num] at h1
        calc C * (16 * N + 1) ^ 2 ≤ C * (256 * (N + 1) ^ 2) := Nat.mul_le_mul_left _ h
          _ = 256 * C * (N + 1) ^ 2 := by ring
    _ < _ := hN
    _ ≤ _ := artIndep_weight_transport E hE1 hE N

end Ising3D
