import Motives.AbelianVarieties.MainTheorems
open scoped FiniteCoverTheory.Flags

namespace AbelianMotives
open ShtukaTheory

def Shtukas : Prop := ∃ (_ : NoisesExist) (B : Base) (S : ModelOverPrimes.Sites B.zones.D) (W : HeightedPlaceSystem), Nonempty (W.In S) ∧
  Scaling.TheoremC W ∧ Statement.RepresentationHasShtuka W ∧ LangTheoremOverIntegers W ∧ ∀ m : Positive.Motive, m.IsPositive W

theorem shtukas : Shtukas := by
  obtain ⟨B⟩ := base_exists
  obtain ⟨S, W, I, -, _, c, -⟩ := B.exists_placeSystem_scaling_counts (P := fun _ => True) (.of_forall fun _ => trivial)
  exact ⟨inferInstance, B, S, W, ⟨I⟩, c, Shtuka.theoremD W, Lang.theoremE Count.countTheorem,
    fun m => Positive.isPositive_of (Positive.periodsExist W Count.countTheorem) (Positive.Cover.covered B I m)⟩

end AbelianMotives
