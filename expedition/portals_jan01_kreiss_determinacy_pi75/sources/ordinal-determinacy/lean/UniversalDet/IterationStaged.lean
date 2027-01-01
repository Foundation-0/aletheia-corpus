import UniversalDet.StageData
import UniversalDet.IterationProjection
import UniversalDet.IterationLimitLevel

/-! The structural and inductive inputs are separate. The first
identifies the named rows and the second records only facts about
strictly earlier stages and the tests for a direct cut. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j : Ord} {g : Set P}

structure Staged (a : Alphabet C) (S : Stages.Series) (H : Z) : Prop where
  pres : T.Presentation
  ctx : Stages.Background M S T.endPt
  table : Stages.Table M S T.endPt H
  earlier : ∀ i < T.endPt, a.earlier i = (S i).P
  order : ∀ i < T.endPt, prefixOrd a i = (S i).R
  worlds : T.worlds = {g | ∃ G, Generic M C.poset a.relation G ∧
    g = Alphabet.fromWorld (C := C) G}
  projection : ∀ i < T.endPt, Projection C.poset a.relation (S i).P (S i).R
  token : ∀ i < T.endPt, ∀ x y, (x,y) ∈ T.tokens i ↔
    x ∈ UniversalDet.Row.slot (S i).γ (S i).δ ∧ y ∈ (S i).U
  bound : ∀ i < T.endPt, ∀ x y, (x,y) ∈ T.tokens i → pair x y ∈ a.U
  values : ∀ i < T.endPt, ∀ G, Generic M C.poset a.relation G →
    ∀ y ∈ (S i).U, T.value i (Alphabet.fromWorld (C := C) G) y = val (G ∩ (S i).P) y
  allowed : ∀ i < T.endPt, ∀ G, Generic M C.poset a.relation G →
    T.allowed i (Alphabet.fromWorld (C := C) G) =
      ValuesAt (extension M (G ∩ (S i).P)) (S i).γ (S i).δ
  small : ∀ i < T.endPt, ∀ G, Generic M C.poset a.relation G → ∀ X,
    X ∈ T.small i (Alphabet.fromWorld (C := C) G) ↔
      SmallDomain (extension M (G ∩ (S i).P)) (S i).γ X
  tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅
  top : ∀ i < T.endPt, IsTop (S i).P (S i).R ∅
  reservoir : ∀ i < T.endPt, UniversalDet.Row.Reservoir M (S i).P (S i).R ∅
    (S i).δ.toZFSet (S i).U

structure Levels (C : Coding M T) (S : Stages.Series) : Prop where
  level : ∀ i < T.endPt, ∀ F, Generic M (S i).P (S i).R F → Rows.Level (extension M F) (S i).γ
  increasing : ∀ i j, i ≤ j → j < T.endPt → (S i).γ ≤ (S j).γ
  rank : ∀ h ∈ C.cuts, ∀ i < h, (S i).P.rank < h
  smaller : ∀ h ∈ C.cuts, ∀ i < h, (S i).γ < h

end
end UniversalDet.Iteration.Frame
