import AbcConjecture.NumberFields.LiouvilleRule.Statements

noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights

theorem machine_of_holdsAlongSequences (h : ∀ T : Template, T.IsWellFormedTemplate → HoldsAlongSequences T) : Machine := by
  intro T hT
  by_contra hne
  have key : ∀ i : ℕ, ∃ (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ),
      ((i : ℕ) : ℝ) ≤ J ∧ T.Val i J y ∧ M ≠ 0 ∧ lp M ≤ T.k * J ∧ ¬ HoldsAt T J y M := by
    intro i
    have hi : ¬ T.Holds i i := fun hh => hne ⟨i, i, hh⟩
    simp only [Template.Holds, not_forall, exists_prop] at hi
    obtain ⟨J, hJ, y, hy, M, hM, hlp, hc⟩ := hi
    exact ⟨J, y, M, hJ, hy, hM, hlp, hc⟩
  choose J y M hJ using key
  obtain ⟨i, hi⟩ := h T hT J y M fun i => ⟨(hJ i).1, (hJ i).2.1, (hJ i).2.2.1, (hJ i).2.2.2.1⟩
  exact (hJ i).2.2.2.2 hi

theorem machine_of_parts (hD : LengthDimensionComparison WittJets.ExactX) (hL : TowerLimitExists WittJets.ExactX) (hA : LengthsOfLengthDimensionComparison WittJets.ExactX)
    (hR : LiouvilleRule WittJets.ExactX) (hB : HoldsAlongSequencesOf WittJets.ExactX) : Machine :=
  machine_of_holdsAlongSequences (hB hL (hA hD) hR)

theorem machine_of_parts_setups (hP : ∀ R : Regime, 0 < R.n → Nonempty (WittJets.Plus WittJets.ExactX R))
    (hD : LengthDimensionComparison WittJets.ExactX) (hW : TowerLimitOfExactSystems WittJets.ExactX) (hA : LengthsOfLengthDimensionComparison WittJets.ExactX)
    (hR : LiouvilleRule WittJets.ExactX) (hB : HoldsAlongSequencesOf WittJets.ExactX) : Machine :=
  machine_of_parts hD (hW hP) hA hR hB

end AbcNumberFields.G
