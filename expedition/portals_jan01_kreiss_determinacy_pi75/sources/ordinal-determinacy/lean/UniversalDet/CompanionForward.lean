import UniversalDet.CompanionWithin

/-! A global continuous reduction restricts on a club of countable
traces, including its entire restricted graph in W. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {D W X Y A B a F : Z}

def TraceWadge (W X Y A B a : Z) :=
  (X ∩ a).Nonempty ∧ (Y ∩ a).Nonempty ∧ Wadge W (X ∩ a) (Y ∩ a) A B

theorem narrow_wadge (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W) (ha : a ∈ W)
    (fn : MapsIn W X Y F) (c : ContinuousOnPlays X Y F) (k : Pulls X Y A B F)
    (preserve : ∀ x : Play (Letter X), ∀ y : Play (Letter Y), pair (playZ x) (playZ y) ∈ F →
      Within a x → Within a y) : Wadge W (X ∩ a) (Y ∩ a) A B := by
  refine ⟨_,narrow_maps m hx hy ha fn preserve,?_,?_⟩
  · intro x y e n
    obtain ⟨l,h⟩ := c (widenPlay x) (widenPlay y) (mem_inter.mp e).1 n
    refine ⟨l,?_⟩
    intro x' y' e' p
    exact to_wide.mp (h (widenPlay x') (widenPlay y') (mem_inter.mp e').1
      (fun j hj => to_wide.mpr (p j hj)))
  intro x y e
  exact k (widenPlay x) (widenPlay y) (mem_inter.mp e).1

theorem preserved_by_reports (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W)
    (hx : X ∈ W) (hy : Y ∈ D) (u : Letter X) (fn : MapsIn W X Y F)
    (c : ContinuousOnPlays X Y F)
    (ha : a ∈ supports W X Y (packets D Y) (strategyZ (announce d hy W F u)))
    (x : Play (Letter X)) (y : Play (Letter Y)) (e : pair (playZ x) (playZ y) ∈ F)
    (h : Within a x) : Within a y := by
  obtain ⟨_,_,g,_,cl,marks,builds⟩ := (mem_sep.mp ha).2
  have hh := sub (packets_in d hy)
  have t := m.product hx hh
  obtain ⟨z,_,r⟩ := run_exists m hx t (feed_mem m hx hh d) .second
    (announce_mem m d sub hx hy fn.1 u) (fn.dom e).1
  have k : Within g z := by
    apply reached m t cl r.1
    intro i
    rw [r.2 i]
    exact (builds _ (x i).property (h i)).1
  exact within_output k marks (announce_sends d hy u fn c r.1 (by rw [feed_reads r];exact e))

theorem wadge_club (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W) (high : Towers W)
    (hx : X ∈ W) (nx : X.Nonempty) (hy : Y ∈ D) (ny : Y.Nonempty) (w : Wadge W X Y A B) :
    ClubMany W (X ∪ Y) (TraceWadge W X Y A B) := by
  obtain ⟨x,h⟩ := nx
  let u : Letter X := ⟨x,h⟩
  obtain ⟨F,fn,c,k⟩ := w
  obtain ⟨C,hc,t⟩ := support_club m d sub high hx ⟨x,h⟩ hy ny
    (announce_mem m d sub hx hy fn.1 u)
  refine ⟨C,hc,?_⟩
  intro a ha
  obtain ⟨⟨b,hb,g⟩,⟨q,hq,r⟩,_⟩ := (mem_sep.mp (t ha)).2
  exact ⟨⟨_,mem_inter.mpr ⟨hb,g⟩⟩,⟨_,mem_inter.mpr ⟨hq,r⟩⟩,
    narrow_wadge m hx (sub hy) (countable_parts (hc.domain ha)).1 fn c k
      (preserved_by_reports m d sub hx hy u fn c (t ha))⟩

end
end UniversalDet.Companion
