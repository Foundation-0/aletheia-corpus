module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.CharacterFactorization
public import AbcConjecture.Foundations.WittJets.WittPolynomials.MonomialCount
import AbcConjecture.Foundations.WittJets.WittPolynomials.WittDistributions.LowDegree

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open WittDistributions in
theorem exists_dist {c : ℕ → ℕ} (hc : IsArtinHasseCoeff p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, Dist p dep K π (ePt p dep c K) := by
  classical
  choose π₀ hmap htr using fun (N : ℝ) (hN : N ≤ p) => exists_level (dep := dep) (K := K) hc hN
  have hge : ∀ N hN τ γ, (blockDegreeGE p dep K τ γ).map (π₀ N hN) = ann p dep K N (weightedDegreeLT p dep K τ γ) := fun N hN τ γ => by
    simpa only [blockDegreeGE, weightedDegreeLT, blockDeg_eq_wdeg_btw, deg_eq_wdeg_tw, not_le] using hmap N hN fun w => γ ≤ weightedTowerDegree p dep τ w
  have hle : ∀ N hN τ γ, (blockDegreeLE p dep K τ γ).map (π₀ N hN) = ann p dep K N (weightedDegreeGT p dep K τ γ) := fun N hN τ γ => by
    simpa only [blockDegreeLE, weightedDegreeGT, blockDeg_eq_wdeg_btw, deg_eq_wdeg_tw, not_le] using hmap N hN fun w => weightedTowerDegree p dep τ w ≤ γ
  have hlt : ∀ N hN, (blockDegreeLT p dep K 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← ann_dGe]
    simpa only [blockDegreeLT, weightedDegreeGE, blockDeg_eq_wdeg_btw, deg_eq_wdeg_tw, not_lt] using hmap N hN fun w => weightedTowerDegree p dep 1 w < N
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, fun N hN => ?_, fun N hN => ?_, constantCoeff_ePt hc.zero,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;> simp only [dite_eq_left hN]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · exact ker_eq_bGe _ (hlt N hN) ((hge N hN 1 N).trans ann_dLt)
  · exact htr N hN z _ _ (hle N hN _ θ)
  · exact hge N hN τ γ

end AbcFoundations.WittJets.WittPolynomials
