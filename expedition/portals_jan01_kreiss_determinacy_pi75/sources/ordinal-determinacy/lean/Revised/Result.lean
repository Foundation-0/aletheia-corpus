import Expanded.Result
import Revised.Added
import Revised.Extras
import Revised.Category
import Revised.Probability
import Revised.Measures
import Revised.Rows
import Revised.Zero

/-! The previous joint result with its witnesses untouched. We add the
binary separation, old alphabets with new strategies, explicit inner
game and measure consequences, and the optional rank-zero specialization. -/
namespace UniversalDet.Revised
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
open Integration Unified Expanded
variable {Ω : Cardinal.{0}} {D K W : Z}

def Interpretation (D : Z) :=
  (∀ I ∈ D, ∀ U, IsMeasure D I U ↔
    ∃! F, Probability.BinaryProbability D I F ∧ Probability.events D I F = U) ∧
  (∀ X ∈ D, ∀ S ∈ powers D (CountableIn D X),
    IsPayoff D (CountableIn D X) (Measures.against D X S) ∧
    (S ∈ quasi D X ↔ Weak.Can D (CountableIn D X) (Measures.against D X S) .second)) ∧
  ¬ Meager D (Cantor D) ∧
  ∀ X ∈ D, ∀ B ∈ CountableIn D X, ∀ w : Weak.Program D X, ∀ b,
    ∃ s : Strategy (Letter X), strategyZ s ∈ D ∧
      ∀ x, playZ x ∈ D → Follows b s x → (∀ n, turn n ≠ b → (x n).val ∈ B) →
        ∃ r, playZ r ∈ D ∧ w.Transcript b x r

theorem interpretation (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    Interpretation D :=
  ⟨fun _ h _ => Probability.equivalence m h,fun _ h _ => Measures.second_target m dc ta h,
    Category.cantor m,fun _ h _ k => Extras.eliminate m dc h k⟩

theorem paper (v : Vopenka Ω) :
    ∃ D K W, Joint Ω D K W ∧ ParameterGames D W ∧ SequenceGames D W ∧
      MartinPart D ∧ Stronger.ExampleOnReals D ∧ ¬ RealUA D ∧ UnboundedExtendibles D ∧
      MitchellChoice.Results D W ∧
      (∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
        Approx.Property W D δ ∧ ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η) ∧
      EveryGap W D ∧ Intrinsic.Results D ∧ Cutoffs.Results D ∧ Expanded.Binary D ∧
      OrdinalUA D ∧ ¬ OrdinalUA W ∧ TA.UA D ∧ ¬ TA.UA W ∧
      Games.Agreement D W ∧ Games.Added D W ∧ Interpretation D ∧
      ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a ∧
        ∀ κ : Ord, Cutoffs.Measurable W κ → Zero.At a κ := by
  obtain ⟨D,K,W,j,p,q,m,e,n,u,r,t,b,i,c,x,y,z,l,k,G,a,o⟩ := Expanded.paper v
  exact ⟨D,K,W,j,p,q,m,e,n,u,r,t,b,i,c,x,y,z,l,k,
    Games.agreement j,Games.added j,interpretation j.zf j.dc j.ta,
    G,a,o,fun _ => Zero.from_outside j.zfc o⟩

end
end UniversalDet.Revised
