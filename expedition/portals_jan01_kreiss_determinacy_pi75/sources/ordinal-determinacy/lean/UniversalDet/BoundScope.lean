import UniversalDet.GlobalScope
import UniversalDet.BoundGeneric
import UniversalDet.BoundReindex

/-!
# One pair covering all orders up to a prescribed size

All cardinality comparisons are internal to the ground, via a
surjection from the chosen ordinal onto the set of conditions.
The original orders need not have a greatest element.
-/
namespace UniversalDet.Bound
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration Construction Companion
variable {M D W E X Y P R A : Z} {μ : Ord} {N : Z → Expanded} {L : Language}
  {Ω : Cardinal.{0}}

def SmallExtension (M : Z) (μ : Ord) (E : Z) :=
  ∃ P R, GroundOrder M P R ∧ (∃ f ∈ M, Onto μ.toZFSet P f) ∧
    ∃ g, Generic M P R g ∧ Evaluates M E g

def Uniform (D M : Z) :=
  ∀ μ : Ord, μ.toZFSet ∈ M → HasPairs D M (SmallExtension M μ)

theorem common_order (m : ModelsZFC M) (hμ : μ.toZFSet ∈ M) :
    Includes M (Lottery.sum M μ.toZFSet) (Lottery.relation M μ.toZFSet)
      (SmallExtension M μ) := by
  rintro E ⟨P,R,o,⟨f,hf,k⟩,g⟩
  obtain ⟨S,a,b⟩ := reindex m o hμ hf k g
  exact Lottery.includes m.1 a b

theorem uniform (m : ModelsZFC M) (g : PairsAtEveryOrder D M) : Uniform D M := by
  intro μ hμ X hx ne A ha
  have h := g _ _ _ (Lottery.order m.1 hμ) (Lottery.top M μ.toZFSet) _ hx ne _ ha
  obtain ⟨γ,ν,hγ,hν,t,ht,r,k⟩ := h
  exact ⟨γ,ν,hγ,hν,t,ht,r,fun E e => k E (common_order m hμ E e)⟩

theorem high (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (b : Canonical M N L) (h : PaperHigh M N L) : Uniform (N M).carrier M :=
  fun _ hμ => pair_high m cnt b h (Lottery.order m.1 hμ) (Lottery.top _ _) (common_order m hμ)

theorem games (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (b : Canonical M N L) (p : PaperHigh M N L) (n : Disjunctions M) :
    Uniform (N M).carrier M ∧ AllGroundGames (N M).carrier M ∧
      Comparisons (N M).carrier M ∧ Tests (N M).carrier M := by
  have a := external_high m cnt b p n
  exact ⟨high m cnt b p,a,fun _ hx nx _ hy _ _ _ u v =>
    comparison m.1 b.zf b.describes.sub (inner_old b.toInner) a hx nx hy u.1 v.1,
    cofinal_tests m cnt b p n⟩

theorem od (w : Witness D W) (hμ : μ.toZFSet ∈ W) (hx : X ∈ D) (ne : X.Nonempty)
    (ha : IsPayoff W X A) (o : OD W A) : AbsolutePair W X A (SmallExtension W μ) := by
  have f : Reflecting D W := by
    obtain ⟨U,G,P,R,_,u,cuts,rfl⟩ := w.presentation
    exact u.reflect cuts
  have h := payoff_capture w.world.1.1 w.ground w.sub w.ordinals w.plays f hx ha o
  exact uniform w.world.1 w.pairs _ hμ X hx ne A ⟨h,ha.2⟩

def AllOrdinalPairs (W : Z) :=
  ∀ μ : Ord, μ.toZFSet ∈ W → ∀ lam : Ord, lam.toZFSet ∈ W → 0 < lam →
    ∀ A, IsPayoff W lam.toZFSet A → OD W A → AbsolutePair W lam.toZFSet A (SmallExtension W μ)

theorem ordinal_pairs (w : Witness D W) : AllOrdinalPairs W := by
  intro μ hμ lam hl p A h o
  exact od w hμ (w.ordinals _ hl) ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr p⟩ h o

theorem final (berkeley : BerkeleyInput) (sol : SolovayInput) (n : NeemanAtExtendibles)
    (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ Uniform D W ∧ AllOrdinalPairs W ∧
      ModelsZFC W ∧ UnboundedExtendibles W ∧ UniversalOD W ∧ HOD.Every W := by
  obtain ⟨N,L,lit⟩ := berkeley
  obtain ⟨D,K,W,g,_⟩ := simultaneous v lit sol n
  have w := g.witness
  exact ⟨D,K,W,g,uniform w.world.1 w.pairs,ordinal_pairs w,
    w.world.1,w.world.2.1,w.world.2.2,g.normal⟩

theorem canonical (v : Vopenka Ω) (lit : Successor.Literature N L) (sol : SolovayInput)
    (n : NeemanAtExtendibles) (detect : ClubGame.Detection N) (measures : Measure.Literature N) :
    ∃ K W, Global (N W).carrier K W ∧ Uniform (N W).carrier W ∧ AllOrdinalPairs W := by
  obtain ⟨K,W,g⟩ := global_canonical v lit sol n detect measures
  exact ⟨K,W,g,uniform g.witness.world.1 g.witness.pairs,ordinal_pairs g.witness⟩

end
end UniversalDet.Bound
