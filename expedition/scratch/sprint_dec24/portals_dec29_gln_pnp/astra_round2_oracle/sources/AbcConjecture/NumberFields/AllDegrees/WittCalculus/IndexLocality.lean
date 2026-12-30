import AbcConjecture.NumberFields.AllDegrees.WittCalculus.RelativeDimensionStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace IndexLocal

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem indicatorWeight_le_of_subset {T T' : Finset ι} (h : T ⊆ T') (l : ι) : towerIndicator T l ≤ towerIndicator T' l := by
  unfold towerIndicator
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem indGt_le_of_weights {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    indGt dep K y ω θ ≤ indGt dep K y ω' θ :=
  fun _ hQ => mem_dGt.2 fun a ha => lt_of_lt_of_le (mem_dGt.1 hQ a ha) (deg_mono h a)

theorem indexGt_indicatorWeight_congr [Fintype ι] {dep : ι → ℕ} {y y' : Pt p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    indGt dep K y (towerIndicator T) θ = indGt dep K y' (towerIndicator T) θ := by
  refine indGt_congr fun l hl => WittTaylor.truncate_eq_iff.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [towerIndicator, h'])

end IndexLocal

open IndexLocal in
theorem indexLocal : IndexLocal := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [indexGt_indicatorWeight_congr h]
  exact indGt_le_of_weights (indicatorWeight_le_of_subset hT)

end AbcNumberFields.DegreeFree.Calc
