import Foundations.Ranking

/-! Ranks on an ordinary relation. The empty sets of terminal and
existential vertices make a certificate descend on every edge. -/
namespace UniversalDet.Foundations.Arena
noncomputable section
open ZFSet Search.Code.Listing
variable {M B R x a : Z}

theorem descend (hx : x ∈ B) (ha : a ∈ M) (h : Mark M B R ∅ ∅ x a) :
    ∀ y ∈ B, pair x y ∈ R → ∃ b ∈ a, Mark M B R ∅ ∅ y b := by
  obtain ⟨F,hf,v,p⟩ := h
  have s := ((v _ hx _ ha p).2.resolve_left (by simp)).2 (by simp)
  intro y hy e
  obtain ⟨b,hb,k⟩ := s _ hy e
  exact ⟨_,hb,F,hf,v,k⟩

theorem ascend (m : ModelsZF M) (hb : B ∈ M) (hr : R ∈ M) (hx : x ∈ B)
    (ha : a ∈ M) (o : a.IsOrdinal)
    (h : ∀ y ∈ B, pair x y ∈ R → ∃ b ∈ a, Mark M B R ∅ ∅ y b) :
    Mark M B R ∅ ∅ x a := by
  obtain ⟨F,hf,u⟩ := graph m hb hr m.empty m.empty
  have f : Ranks M B R ∅ ∅ F := u
  have step : Step B R ∅ ∅ x a F := by
    refine .inr ⟨by simp,fun _ y hy e => ?_⟩
    obtain ⟨b,bb,k⟩ := h _ hy e
    have bm := m.trans _ ha bb
    obtain ⟨c,⟨hc,l⟩,_⟩ := minimum m (mem_sep.mpr ⟨hy,b,bm,k⟩ : y ∈ region M B R ∅ ∅)
    refine ⟨_,?_,(f _ _).mpr ⟨hy,hc,l⟩⟩
    rcases l.le hy hc bm k with lt|rfl
    · exact o.isTransitive _ bb lt
    · exact bb
  refine ⟨_,m.adjoin (m.ordered (m.trans _ hb hx) ha) hf,?_,mem_insert _ _⟩
  intro y hy b bm e
  suffices OrdinalTest b ∧ Step B R ∅ ∅ y b F from
    ⟨this.1,this.2.map (fun _ _ ⟨c,hc,k⟩ => ⟨c,hc,mem_insert_of_mem _ k⟩)⟩
  rcases mem_insert_iff.mp e with e|e
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨ordinal_iff.mpr o,step⟩
  · exact f.valid m _ hy _ bm e

end
end UniversalDet.Foundations.Arena
