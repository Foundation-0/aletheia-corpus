import Foundations.ClosedLayers

/-! Local projection and a closed quotient give the stationary
correct intermediate covers required for the alphabet calculation. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}

theorem Layers.plays (d : ModelsZFC D) (cnt : (D : Set Z).Countable)
    (ds : UnboundedSupercompacts D)
    (high : ∀ A ∈ V, ∃ δ > A.rank, Layers D V δ) : OldPlays D V := by
  intro X hx p hp
  obtain ⟨δ,l,a⟩ := high _ hp
  obtain ⟨W,_,hw,s,_⟩ := a _ hp l
  exact (s.forget.facts d ds cnt).2.1 _ hx p hw

theorem Layers.cover (a : Layers D V δ) (supply : Functions)
    (d : ModelsZFC D) (v : ModelsZFC V) (cnt : (D : Set Z).Countable)
    (ds : UnboundedSupercompacts D) (sv : SupercompactIn V δ) (old : OldPlays D V) :
    Covered D V δ := by
  intro A ha l
  obtain ⟨W,sub,hw,s,U,q,e⟩ := a _ ha l
  obtain ⟨dw,_,w,ws,cw,o⟩ := s.forget.facts d ds cnt
  refine ⟨W,sub,old_above v w dw sub o old,?_,hw,s⟩
  intro X hx k B hb inc g
  apply q.correct supply w ws cw hx hb inc
  have z := Magidor.cut v.1 sv
  have xt := rankIn_iff.mpr ⟨sub hx,k⟩
  have t := (Cross.on_club z xt).mpr g
  rw [← e] at z xt t
  exact (Cross.on_club z xt).mp t

theorem Covered.correct (h : Covered D V δ) (supply : Functions)
    (d : ModelsZFC D) (cnt : (D : Set Z).Countable) (ds : UnboundedSupercompacts D)
    (sub : D ⊆ V) : StationaryBelow D V δ := by
  intro X hx k A ha inc g
  obtain ⟨W,_,_,sw,_,step⟩ := h _ (sub hx) k
  obtain ⟨dw,old,_⟩ := step.forget.facts d ds cnt
  exact step.forget.correct supply d ds cnt hx ha inc (sw _ (dw hx) k _ (dw ha)
    (by rw [same_countable d.1 dw old hx]; exact inc) g)

end
end UniversalDet.Foundations.Sealing
