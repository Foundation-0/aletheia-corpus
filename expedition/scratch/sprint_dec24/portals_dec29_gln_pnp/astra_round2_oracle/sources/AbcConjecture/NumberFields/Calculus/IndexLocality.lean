import AbcConjecture.NumberFields.Calculus.IndexLocalityStatement
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

omit [Fintype ι] in
theorem indicator_le_of_subset {T T' : Finset ι} (h : T ⊆ T') (l : ι) : towerIndicator T l ≤ towerIndicator T' l := by
  unfold towerIndicator
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem indGt_le_of_weights {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    indGt dep K y ω θ ≤ indGt dep K y ω' θ :=
  fun _ hQ => mem_dGt.2 fun a ha => lt_of_lt_of_le (mem_dGt.1 hQ a ha) (deg_mono h a)

theorem indexGt_integerPoint_congr [CharP K p] {dep : ι → ℕ} {y y' : ι → ℤ} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) :
    indGt dep K (auxiliaryPoint p K y) (towerIndicator T) θ = indGt dep K (auxiliaryPoint p K y') (towerIndicator T) θ := by
  refine indGt_congr fun l hl => truncate_integerPoint_eq_of_modEq ?_
  have hT : l ∈ T := by
    by_contra h'
    exact hl (by simp [towerIndicator, h'])
  exact h l hT
end

theorem c1f : C1f := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [indexGt_integerPoint_congr h]
  exact indGt_le_of_weights (indicator_le_of_subset hT)

end AbcNumberFields.BlockC
