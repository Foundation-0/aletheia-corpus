import Continuum.ShiftPassage

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Limit.Packing
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F N V D : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j k γ δ ε : Ord} {t : P}

theorem Passage.complete {bit : Prop} (p : Passage M N γ δ) (q : Passage N V δ ε)
    (s : TwoStep V D γ (flag bit ε)) :
    Arithmetic.Last V γ ε bit D ∧ Arithmetic.Outcome M D γ δ ε bit := by
  have w := p.double q
  have a := s.last w.second.tgt w.arithmetic.1 w.second.level
  refine ⟨a,?_⟩
  obtain ⟨G,g,rfl⟩ := p.row
  obtain ⟨K,h,rfl⟩ := q.row
  exact (Arithmetic.single_block p.model p.count p.level p.high p.permit g q.high q.permit h a).2

theorem Passage.decode {bit : Prop} {W : Z} (p : Passage M N γ δ) (q : Passage N V δ ε)
    (s : TwoStep V D γ (flag bit ε)) (tail : Arithmetic.ShortLists D W ε) :
    Arithmetic.RealizedBlock W γ ε bit := by
  have a := (p.complete q s).1
  obtain ⟨G,g,rfl⟩ := p.row
  obtain ⟨K,h,rfl⟩ := q.row
  exact ⟨M,δ,G,K,D,p.model,p.count,p.level,p.high,p.permit,g,q.high,q.permit,h,a,tail⟩

def Chosen (M : Z) (S : Stages.Series) (z : Z) (i : Ord) :=
  Seed.Chosen M (S i).P (S i).R z (S i).γ.toZFSet (S i).δ.toZFSet

structure Pair (M : Z) (S : Stages.Series) (z : Z) (i : Ord) : Prop where
  left : Chosen M S z i
  right : Chosen M S z (i+1)
  glue : (S (i+1)).γ = (S i).δ

structure Triple (M : Z) (S : Stages.Series) (z : Z) (i : Ord) (bit : Prop) : Prop
    extends Pair M S z i where
  low : (S (i+1+1)).γ = (S i).γ
  tag : (S (i+1+1)).δ = flag bit (S (i+1)).δ

namespace Staged
variable (d : Staged a S H) (e : Levels C S) (top : ∀ i < T.endPt, T.read t i = ∅)
include d e top
local notation "X" => front M S G T.endPt

theorem pair_factors (gen : GenericOver a M G) (hi : i + 1 < T.endPt)
    (x : Pair M S (C.code t) i) :
    Passage (X i) (X (i+1)) (S i).γ (S i).δ ∧
    Passage (X (i+1)) (X (i+1+1)) (S i).δ (S (i+1)).δ := by
  have v := d.passage e top gen hi x.right
  rw [x.glue] at v
  exact ⟨d.passage e top gen ((lt_succ i).trans hi) x.left,v⟩

theorem factors {bit : Prop} (gen : GenericOver a M G) (hi : i + 1 + 1 < T.endPt)
    (x : Triple M S (C.code t) i bit) :
    Passage (X i) (X (i+1)) (S i).γ (S i).δ ∧
    Passage (X (i+1)) (X (i+1+1)) (S i).δ (S (i+1)).δ ∧
    TwoStep (X (i+1+1)) (X (i+1+1+1)) (S i).γ (flag bit (S (i+1)).δ) := by
  obtain ⟨p,q⟩ := d.pair_factors e top gen ((lt_succ _).trans hi) x.toPair
  have s := d.pieces e gen hi
  rw [x.low,x.tag] at s
  exact ⟨p,q,s⟩

theorem block {bit : Prop} (gen : GenericOver a M G) (hi : i + 1 + 1 < T.endPt)
    (x : Triple M S (C.code t) i bit) :
    Arithmetic.Outcome (X i) (X (i+1+1+1)) (S i).γ (S i).δ (S (i+1)).δ bit := by
  obtain ⟨p,q,s⟩ := d.factors e top gen hi x
  exact (p.complete q s).2

end Staged

end
end CanonicalContinuum.Flat.Shift
