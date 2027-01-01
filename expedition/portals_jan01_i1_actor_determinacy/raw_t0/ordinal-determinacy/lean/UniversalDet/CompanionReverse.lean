import UniversalDet.CompanionPackets

/-! A win for I rules out a reduction on each supported trace. A
hypothetical local graph would supply a strategy on the original game
whose actual play stays within the supported moves. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {D W X Y A B a F : Z}

theorem wide_graph (f : MapsIn W (X ∩ a) (Y ∩ a) F) :
    F ⊆ prod (sequences W X) (sequences W Y) := by
  intro z hz
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp (f.2.1 hz)
  exact pair_mem_prod.mpr ⟨wide_seq hp,wide_seq hq⟩

theorem no_trace (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W) (hx : X ∈ W) (hy : Y ∈ D)
    {s : Strategy (Letter (prod X (packets D Y)))} (hs : strategyZ s ∈ W)
    (win : ∀ z, playZ z ∈ W → Follows .first s z → ¬ Matches W Y A B z)
    (ha : a ∈ supports W X Y (packets D Y) (strategyZ s)) :
    ¬ Wadge W (X ∩ a) (Y ∩ a) A B := by
  obtain ⟨⟨x,hx',q⟩,_,g,_,cl,marks,builds⟩ := (mem_sep.mp ha).2
  rintro ⟨F,f,c,b⟩
  let u : Letter X := ⟨x,hx'⟩
  let t := announce d hy W F u
  let z := against s t
  have hh := sub (packets_in d hy)
  have ht := m.product hx hh
  have hz : playZ z ∈ W := Match.internal m ht hs (announce_mem m d sub hx hy f.1 u)
  have k : Within g z := by
    apply reached m ht cl (against_first s t)
    intro i
    change (against s t (playerIndex .second i)).val ∈ g
    rw [against_second s t _ (player_turn _ _)]
    exact announce_in d hy u q builds f _
  have p := within_input k marks
  obtain ⟨y,hy',e⟩ := f.image (x := narrow p) (input_mem m hx hh hz)
  have eq : pair (playZ (input z)) (playZ (widenPlay y)) ∈ F := e
  have hpl : playZ (widenPlay y) ∈ W := hy'
  have out := announce_sends_sub d hy u (wide_graph f) (continuous_trace f c)
    (z := z) (y := widenPlay y) (against_second s t) eq
  have same : playZ (input z) ∈ A ↔ playZ (widenPlay y) ∈ B :=
    b (narrow p) y e
  exact win z hz (against_first s t) ⟨widenPlay y,hpl,out,same⟩

theorem reverse_club (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W) (high : Towers W)
    (hx : X ∈ W) (nx : X.Nonempty) (hy : Y ∈ D) (ny : Y.Nonempty)
    (w : IWins W X Y (packets D Y) A B) :
    ClubMany W (X ∪ Y) (fun a => ¬ Wadge W (X ∩ a) (Y ∩ a) A B) := by
  obtain ⟨s,hs,h⟩ := w
  obtain ⟨C,hc,t⟩ := support_club m d sub high hx nx hy ny hs
  exact ⟨C,hc,fun _ ha => no_trace m d sub hx hy hs h (t ha)⟩

theorem wadge_often (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W) (high : Towers W)
    (hx : X ∈ D) (nx : X.Nonempty) (hy : Y ∈ D) (ny : Y.Nonempty)
    (game : CompareGame W X Y (packets D Y) A B)
    (traces : Often W (X ∪ Y) (TraceWadge W X Y A B)) : Wadge W X Y A B := by
  rcases game with h|h
  · obtain ⟨C,hc,r⟩ := reverse_club m d sub high (sub hx) nx hy ny h
    obtain ⟨a,ha,_,_,e⟩ := traces C hc
    exact (r _ ha e).elim
  exact ii_forward m d sub hx hy (Scope.mono h fun _ _ => not_not.mp)

end
end UniversalDet.Companion
