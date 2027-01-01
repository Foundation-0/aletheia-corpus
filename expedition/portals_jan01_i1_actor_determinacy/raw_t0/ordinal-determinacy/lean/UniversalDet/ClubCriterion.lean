import UniversalDet.ClubBounded

/-!
§8 only. The reverse implication of Berkeley 2.3(2), 2.7 and
2.13(2), for the same actual tower as in SuccessorLedger.
The input is external, from the 28 December 2026 edition identified
in SearchLedger. It makes no assertion at all about the diagonal.
-/
namespace UniversalDet.ClubGame
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Successor Companion Order
variable {s : Presentation} {D U G H P R Y S W : Z} {δ : Ord} {N : Z → Expanded}
    {L : Language}

def Detects (u : OrdinaryTower W δ) (N : Z → Expanded) :=
  ∀ S, OrdSet W S → Successor.Fixed u S → S ∈ (N W).carrier

def Detection (N : Z → Expanded) :=
  ∀ W, ModelsZFC W → (W : Set Z).Countable → UnboundedExtendibles W →
  ∀ δ, ExtendibleIn W δ → ∃ u : OrdinaryTower W δ, CanonicalAt u N ∧ Detects u N

theorem detecting (c : Joint s U D P R G H) (tag : Tag s U D P R δ)
    (sp : Splices s D P R) (high : Limit.CommonCuts s U D P R)
    (hy : Y ∈ D) (ord : Y.IsOrdinal) (ne : Y.Nonempty) (lt : Y.rank < δ)
    (lit : Successor.Literature N L) (detect : Detection N) :
    ∃ a : Side s U D P R G H Y δ N L, Detects a.base.tower N := by
  have large := large_of_common c.left high
  obtain ⟨inner,input,_⟩ := lit _ c.model c.small large
  obtain ⟨u,h,test⟩ := detect _ c.model c.small large _ (tag.large c.left.generic)
  let b : Board D Y δ (extension D G) :=
    ⟨c.left.union.model,c.model,c.small,c.left.sub,c.left.old c.dc c.cuts,
      tag.limit,hy,ord,ne,u⟩
  have stages (i : LocalIndex s D P R δ) :
      ∃ w : Board D Y δ (i.val.stage G H), Persists b.tower w.tower N := by
    obtain ⟨v,k⟩ := h.small _ _ _ _ (c.base i.val) i.val.cut.top (c.closed i.val)
      i.property.2 (c.generic i.val)
    exact ⟨⟨b.ground,c.lifted i.val,c.countable i.val,c.ground i.val,c.old i.val,tag.limit,
      hy,ord,ne,v⟩,k⟩
  choose w k using stages
  exact ⟨⟨c,tag,sp,high,lt,inner.canonical.toInner,input,b,h,w,k⟩,test⟩

end
end UniversalDet.ClubGame
