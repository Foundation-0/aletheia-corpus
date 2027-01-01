import Foundations.LocalAlphabet

/-! Construct a local bridge from the already proved preservation
and descent theorems for a small countably closed order. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
variable {s : OrdinaryTower D δ} {u : OrdinaryTower V δ}

def Functions :=
  ∀ D : Z, ModelsZFC D → (D : Set Z).Countable → UnboundedSupercompacts D → Cross.Supply D

def ClosedStep (D W : Z) (δ : Ord) :=
  ∃ P R t g, Forcing.Base D P R ∧ IsTop P R t ∧ LiteralClosed D P R ∧
    max P.rank R.rank < δ ∧ Generic D P R g ∧ W = extension D g

def Covered (D V : Z) (δ : Ord) :=
  ∀ A ∈ V, A.rank < δ → ∃ W, W ⊆ V ∧ OldPlays W V ∧ StationaryBelow W V δ ∧
    A ∈ W ∧ ClosedStep D W δ

theorem total_bridge (d : ModelsZFC D) (cnt : (D : Set Z).Countable)
    (sc : SupercompactIn D δ) (r : RepresentsAll s)
    (fix : ∀ Y ∈ D, Y.IsOrdinal → Fixed s Y) (b : Forcing.Base D P R)
    (ht : IsTop P R t) (cl : Persist.Total D P R) (lt : P.rank < δ)
    (gen : Generic D P R g) (w : OrdinaryTower (extension D g) δ) (t' : RepresentsAll w) :
    Bridge D (extension D g) δ s w := by
  have lim := sc.2.1.limit d.1 sc.1.le
  have hd := sc.2.1.1
  have v := b.zfc gen d.2
  have cv := extension_countable cnt g
  have old := cl.old b gen
  have st := Persist.stable d cnt lim hd s r b ht cl lt gen w t'
  refine ⟨v,cv,b.ground gen,old,st,?_,?_,?_⟩
  · intro Y hy _ _ a eq
    have ra : RepresentsAll a.tower := by rwa [eq]
    let c : Board D Y δ (extension D g) :=
      ⟨d.1,v,cv,b.ground gen,old,lim,hy,a.ordinal,a.inhabited,w⟩
    exact Persist.least_upper a c hd ra b ht cl lt gen
  · intro Y hy o
    exact Persist.image d cnt v cv (b.ground gen) old (fun _ => old_ordinal b)
      lim hd r st ⟨hy,fun _ a => o.mem a⟩ (fix Y hy o)
  · intro S hs f
    exact Persist.descent d cnt lim hd s r b ht cl lt gen w st hs
      (w.common_old cv hs.1 hs.2 f)

theorem Covered.localize (h : Covered D V δ) (supply : Functions)
    (d : ModelsZFC D) (cnt : (D : Set Z).Countable) (ds : UnboundedSupercompacts D)
    (sc : SupercompactIn D δ) (r : RepresentsAll s) (fix : ∀ Y ∈ D, Y.IsOrdinal → Fixed s Y) :
    Local s V := by
  intro A ha k
  obtain ⟨_,sub,old,stat,hw,P,R,t,g,b,ht,cl,lt,gen,rfl⟩ := h A ha k
  have v := b.zfc gen d.2
  have cv := extension_countable cnt g
  obtain ⟨w,l⟩ := supply _ v cv (unbounded_preserved b gen ds) δ
    (supercompact_preserved b gen ds sc lt)
  exact ⟨_,sub,old,stat,hw,w,total_bridge d cnt sc r fix b ht (Persist.Total.closed d b cl)
    (max_lt_iff.mp lt).1 gen w l.reps⟩

end
end UniversalDet.Foundations.Sealing
