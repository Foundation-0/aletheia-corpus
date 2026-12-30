import GaussianModel.FormsAsCovers.Correspondence.Defs
import GaussianModel.FormsAsCovers.Correspondence.GraphAverage

namespace FormsAsCovers.Close

open GaussianFoundations LanglandsGroupTheory
open GaussianFoundations.Ideles (Place)
open FormsOfAllRanks.Statement (Eigenform)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

noncomputable def imagPart (f : Eigenform n F) (v : Place F) : ℝ := (∑ i, f.α v i).im

def Geometry (f : Eigenform n F) : Prop := ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L), Equipped L →
  (∀ (L' : Lin) [World L'] [Integers.Large L'] (Θ' : Integers.Theta L'), SameGroup Θ Θ' → Uncorrelated Θ' (realPart f) ∧ Uncorrelated Θ' (imagPart f)) →
    ¬Persists (realPart f ^ 2)

end FormsAsCovers.Close
