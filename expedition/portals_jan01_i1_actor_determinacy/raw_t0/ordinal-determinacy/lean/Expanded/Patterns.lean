import Expanded.Lift
import Expanded.Strict.Grid
import Expanded.Named.Evaluation

/-! One fixed sequence per regular uncountable cardinal. The parameters,
families and patterns are quantified after the stage and square bijection. -/
namespace UniversalDet.Expanded
noncomputable section
open ZFSet Forcing Iteration Search.Code TA Boundary MitchellChoice MitchellChoice.Tri
open Stages
variable {D K W G A M B U F g : Z} {Ω : Cardinal.{0}} {κ i : Ord}

def Tests (a : Actual D W G) (κ i : Ord) (M g A : Z) :=
  let I := κ.toZFSet
  let B := pre D G i
  AtRow a i κ M g ∧ CardinalIn B κ ∧ RegularBound B κ ∧ RegularBound M κ ∧
  ∃ F ∈ B, ∃ d ∈ B, Indexing.Coordinates I F d ∧ A = lines W I F (word I g) ∧
    ∀ u ∈ I, ∀ v ∈ I, ∀ X, pair u X ∈ A → (v ∈ X ↔ ev d (pair u v) ∈ word I g)

def AllFamilies (D M W I A : Z) :=
  Named.Consequences D M W I A ∧
  (∀ B, B.Nonempty → Named.Defines M W B →
     (∀ U ∈ B, Named.Uniform W I U) → Named.Sectioned W I A B) ∧
  (∀ L R, Blocks.Split W I L R → ∀ B, B.Nonempty → Named.Defines M W B →
     (∀ U ∈ B, Named.Uniform W I U) → Blocks.Prescribed W I L A B) ∧
  ∃ L R, Blocks.Split W I L R ∧ ∀ B, B.Nonempty → Named.Defines M W B →
     (∀ U ∈ B, Named.Uniform W I U) → Blocks.Prescribed W I L A B

theorem all_patterns (a : Actual D W G) (c : CardinalIn W κ)
    (big : Ordinal.omega0 < κ) (reg : RegularBound W κ) :
    ∃ i ≤ κ, ∃ M g, ∃ A ∈ W, IsFunc κ.toZFSet (powers W κ.toZFSet) A ∧
      Tests a κ i M g A ∧ AllFamilies D M W κ.toZFSet A := by
  obtain ⟨i,s,M,g,r⟩ := strandstage a c reg big
  have t := r.1
  have w := a.zfc
  have bm := r.2.1
  have dm := r.2.2.1
  have sub := r.2.2.2.1
  have mw : M ⊆ W := fun _ h => t.inside (r.2.2.2.2.1 h)
  have bc : CardinalIn (pre D G i) κ :=
    ⟨dm (a.ords _ c.1), fun j lt ⟨f,h,e⟩ => t.card.2 j lt ⟨f,sub h,e⟩⟩
  have mr : RegularBound M κ := fun j l f h => reg j l f (mw h)
  have br : RegularBound (pre D G i) κ := fun j l f h => mr j l f (sub h)
  obtain ⟨F,hF,d,hd,q⟩ := Indexing.bijection bm bc.1 big.le
  have f := sub hF
  have o := isOrdinal_toZFSet κ
  obtain ⟨ha,seq⟩ := lines_mem w.1 c.1 (mw f) (t.inside (word_mem t.model o t.card.1 t.gen))
  let A := lines W κ.toZFSet F (word κ.toZFSet g)
  refine ⟨i,s,M,g,A,ha,seq,⟨r,bc,br,mr,F,hF,d,hd,q,rfl,
    fun _ u _ v _ p => q.tests o u v p⟩,?_⟩
  have all : ∀ B ∈ W, B.Nonempty → NamedFamily M W B →
      TailFamily W κ.toZFSet B → Patterns W κ.toZFSet A B := by
    intro B hb ne name fam
    have x := a.transport (Relabel.all_lifts a) big i M g t F f q.1 B hb name fam
    have h := all_of_transfer t.model w.1 t.card big.le reg f q.1 t.gen t.inside t.all hb ne fam x
    exact ⟨h, section_of_verdicts w c.1 ha hb h⟩
  have ords : ∀ j ∈ W, j.IsOrdinal → j ∈ D := by
    intro j hj o
    exact o.toZFSet_rank_eq ▸ a.ords _ (o.toZFSet_rank_eq.symm ▸ hj)
  have p := Named.consequences w.1 c big reg t.below ords ha all
  obtain ⟨L,R,h,l⟩ := Blocks.simultaneous w.1 c.1 big.le
  exact ⟨p,(Named.applies_iff w.1 c.1 ha seq).mp p.1,
    fun _ _ z _ n d u => Blocks.many w.1 z (p.1 _ n d u),
    L,R,h,fun _ n d u => l _ _ (p.1 _ n d u)⟩

theorem patterns (j : Integration.Joint Ω D K W) (a : Actual D W G) (c : CardinalIn W κ)
    (big : Ordinal.omega0 < κ) (reg : RegularBound W κ) :
    ∃ i ≤ κ, ∃ M g, ∃ A ∈ W, IsFunc κ.toZFSet (powers W κ.toZFSet) A ∧
      Tests a κ i M g A ∧ Named.OneSequence W κ.toZFSet A ∧
      AllFamilies D M W κ.toZFSet A := by
  obtain ⟨i,l,M,g,A,ha,t,x,b⟩ := all_patterns a c big reg
  exact ⟨i,l,M,g,A,ha,t,x,(Named.one_sequence_iff j c.1).mpr ⟨t,b.1.2.1⟩,b⟩

end
end UniversalDet.Expanded
