import Ising.Shared.Arithmetic.MeromorphicFunctions.Borel
import Ising.Shared.Arithmetic.MeromorphicFunctions.NotAlg
import Ising.Shared.Arithmetic.MeromorphicFunctions.Transfer

/-!
# Theorem 1.4 of the research article, conditional on Proposition 9.3

`artMer_algebraizationStatement` is Proposition 9.3 of `Ising_Research_Article.tex` (arithmetic
algebraisation) as a proposition: a convergent rational series with denominators
`d_N ≤ D^{N+1}` that is algebraic over `Mer(ℂ)` is algebraic over `ℂ(z)`.
`artMer_main_of_algebraization` derives Theorem 1.4 from it: `F, H, G, P`, the energy `u`
(`J ≠ 0`) and the partition function per site are transcendental over `Mer(ℂ)`. The inputs are
Stage M0 (denominators and growth, `ArtMerSeries.lean`), the non-algebraicity over `ℂ(z)` from
Theorem 1.2 (`artMer_not_algebraic`) and the transfers (`artMer_transfer`). The degree-one case of
Proposition 9.3 (`artMer_rational_of_meromorphic`) is proved in `ArtMerBorel.lean`.
-/

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial

namespace Ising3D

/-- Proposition 9.3 of the article (arithmetic algebraisation) as a proposition. -/
def artMer_algebraizationStatement : Prop :=
  ∀ (f : ℚ⟦X⟧) (D : ℕ), 1 ≤ D →
    (∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ^ (N + 1) ∧ ∀ n ≤ N, ∃ a : ℤ, (d : ℚ) * coeff n f = a) →
    ∀ ρ : ℝ, 0 < ρ → (Summable fun n ↦ |((coeff n f : ℚ) : ℝ)| * ρ ^ n) →
    ¬ artMerTranscendental (map (algebraMap ℚ ℂ) f) →
    IsAlgebraic ℂ[X] (map (algebraMap ℚ ℂ) f)

/-- Integer coefficients: the common denominator `1 ≤ 1^{N+1}`. -/
theorem artMer_den_of_int (f : ℚ⟦X⟧) (hf : ∀ n, ∃ a : ℤ, coeff n f = a) :
    ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ 1 ^ (N + 1) ∧ ∀ n ≤ N, ∃ a : ℤ, (d : ℚ) * coeff n f = a :=
  fun _ ↦ ⟨1, one_pos, by rw [one_pow], fun n _ ↦ by
    obtain ⟨a, ha⟩ := hf n
    exact ⟨a, by rw [Nat.cast_one, one_mul, ha]⟩⟩


/-- **Theorem 1.4, conditional on Proposition 9.3.** -/
theorem artMer_main_of_algebraization (h93 : artMer_algebraizationStatement) :
    artMerTranscendental artMerF ∧ artMerTranscendental artMerH ∧
      artMerTranscendental artMerG ∧ artMerTranscendental artMerP ∧
      (∀ J : ℂ, J ≠ 0 → artMerTranscendental (artMerEnergy J)) ∧
      ∀ Zs : ℂ⟦X⟧, Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerG ^ 2 → artMerTranscendental Zs := by
  have key : ∀ (f : ℚ⟦X⟧) (D : ℕ), 1 ≤ D →
      (∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ^ (N + 1) ∧ ∀ n ≤ N, ∃ a : ℤ, (d : ℚ) * coeff n f = a) →
      ∀ {K B : ℝ}, 0 < B → (∀ n, |((coeff n f : ℚ) : ℝ)| ≤ K * B ^ n) →
      ¬ IsAlgebraic ℂ[X] (map (algebraMap ℚ ℂ) f) →
      artMerTranscendental (map (algebraMap ℚ ℂ) f) := by
    intro f D hD hden K B hB hbound hna
    by_contra halg
    exact hna (h93 f D hD hden (2 * B)⁻¹ (by positivity)
      (artMer_summable_of_rat_bound hB hbound) halg)
  obtain ⟨hFna, hHna, hGna, hPna⟩ := artMer_not_algebraic
  obtain ⟨hTu, hTZ, hTP⟩ := artMer_transfer
  have hF : artMerTranscendental artMerF := by
    obtain ⟨D, hD, hden⟩ := artMer_FQ_den
    obtain ⟨K, hK1, hK⟩ := artMer_FQ_bound
    rw [← artMer_map_FQ] at hFna ⊢
    exact key _ D hD hden (by linarith) hK hFna
  have hH : artMerTranscendental artMerH := by
    obtain ⟨K, B, hB, hK⟩ := artMer_HQ_bound
    rw [← artMer_map_HQ] at hHna ⊢
    exact key _ 1 le_rfl (artMer_den_of_int _ artMer_HQ_int) hB hK hHna
  have hG : artMerTranscendental artMerG := by
    obtain ⟨K, B, hB, hK⟩ := artMer_GQ_bound
    rw [← artMer_map_GQ] at hGna ⊢
    exact key _ 1 le_rfl (artMer_den_of_int _ artMer_GQ_int) hB hK hGna
  have hP : artMerTranscendental (artMerP - C (Real.log 2 : ℂ)) := by
    obtain ⟨D, hD, hden⟩ := artMer_PQ_den
    obtain ⟨K, B, hB, hK⟩ := artMer_PQ_bound
    rw [← artMer_map_PQ] at hPna ⊢
    exact key _ D hD hden hB hK hPna
  exact ⟨hF, hH, hG, hTP hP, hTu hH, hTZ hG⟩

end Ising3D
