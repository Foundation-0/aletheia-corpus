import AbcConjecture.Foundations.WittJets.LiouvillePoints.ExactSystems
import AbcConjecture.Foundations.WittJets.Definitions.Exact
import AbcConjecture.Foundations.Models.FiltrationModel
import AbcConjecture.Foundations.WittJets.ExactJets.Existence

namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.WittJets AbcFoundations.Heights

theorem exists_plus (h : ModelExists) (R : Regime) : Nonempty (Plus ExactX R) := by
  obtain ⟨m⟩ := h
  obtain ⟨A⟩ := arith_of_model m
  obtain ⟨d⟩ := nonempty_degree A
  obtain ⟨C, hA⟩ := d.exists_heightLaws
  obtain ⟨S, -, -, hS⟩ := exists_setup_exact d hA (θ := 1 / 2) le_rfl one_half_lt_one R
  exact ⟨⟨S, hS, hS.mono fun _ hp => hp.normal⟩⟩

end AbcNumberFields.G
