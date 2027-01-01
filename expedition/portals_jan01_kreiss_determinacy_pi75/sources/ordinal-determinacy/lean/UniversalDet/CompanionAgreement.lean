import UniversalDet.CompanionTable

/-! On countable old alphabets every continuous map in W already has
its actual graph in D. The full finite-history strategy graph agrees
as well. No determinacy hypothesis is used in these comparisons. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {D W X Y A B F a U : Z}

theorem graph_old (m : ModelsZF W) (cnt : (W : Set Z).Countable) (high : Towers W)
    (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W) (hx : X ∈ D) (hy : Y ∈ D)
    (px : Pointwise W X) (py : Pointwise W Y) (fn : MapsIn W X Y F)
    (c : ContinuousOnPlays X Y F) : F ∈ D := by
  have p := (px.positions m).prod m ((pointwise_nat m).prod m py)
  have hp := positions_eq m d hx px.mem
  have t : prod (Positions W X) (prod omegaZ Y) ∈ D := by
    rw [hp]
    exact d.product (positions_in d hx) (d.product d.omega_mem hy)
  have h : decidedTable W X Y F ∈ D := by
    apply p.old_set m cnt high d sub old t (decided_in m px.mem py.mem fn.1)
    intro z hz
    obtain ⟨_,u,_,v,rfl,_⟩ := mem_pairSep.mp hz
    exact pair_mem_prod.mpr ⟨u,v⟩
  rw [← restored_graph m px.mem fn c]
  exact (show restore W X Y (decidedTable W X Y F) ∈ D from by
    unfold restore
    rw [hp,play_spaces sub old hx,play_spaces sub old hy]
    exact restore_in d hx hy h)

theorem wadge_agrees (m : ModelsZF W) (cnt : (W : Set Z).Countable) (high : Towers W)
    (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W) (hx : X ∈ D) (hy : Y ∈ D)
    (px : Pointwise W X) (py : Pointwise W Y) : Wadge W X Y A B ↔ Wadge D X Y A B := by
  constructor
  · rintro ⟨F,fn,c,k⟩
    refine ⟨F,⟨graph_old m cnt high d sub old hx hy px py fn c,?_⟩,c,k⟩
    rw [← play_spaces sub old hx,← play_spaces sub old hy]
    exact fn.2
  rintro ⟨F,fn,c,k⟩
  refine ⟨F,⟨sub fn.1,?_⟩,c,k⟩
  rw [play_spaces sub old hx,play_spaces sub old hy]
  exact fn.2

theorem strategy_old (m : ModelsZF W) (cnt : (W : Set Z).Countable) (high : Towers W)
    (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W) (hx : X ∈ D)
    (px : Pointwise W X) {s : Strategy (Letter X)} (hs : strategyZ s ∈ W) :
    strategyZ s ∈ D := by
  have h : prod (Positions W X) X ∈ D := by
    rw [positions_eq m d hx px.mem]
    exact d.product (positions_in d hx) hx
  apply ((px.positions m).prod m px).old_set m cnt high d sub old h hs
  intro z hz
  obtain ⟨l,rfl⟩ := mem_range.mp hz
  exact pair_mem_prod.mpr ⟨position m px.mem l,(s l).property⟩

theorem wins_agrees (m : ModelsZF W) (cnt : (W : Set Z).Countable) (high : Towers W)
    (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W) (hx : X ∈ D)
    (px : Pointwise W X) (i : Seat) : Wins W X A i ↔ Wins D X A i := by
  constructor
  · rintro ⟨s,hs,k⟩
    exact ⟨s,strategy_old m cnt high d sub old hx px hs,fun _ h => k _ (sub h)⟩
  rintro ⟨s,hs,k⟩
  exact ⟨s,sub hs,fun x h => k x (old _ hx x h)⟩

theorem subalphabet_agrees (m : ModelsZF W) (cnt : (W : Set Z).Countable) (high : Towers W)
    (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W) (hx : X ∈ D)
    (ha : a ∈ CountableIn W X) (i : Seat) : Local W A i a ↔ Local D A i a := by
  have hd := (countable_parts (show a ∈ CountableIn D X by
    rw [← same_countable d sub old hx];exact ha)).1
  exact and_congr Iff.rfl (wins_agrees m cnt high d sub old hd (pointwise m ha) i)

theorem trace_agrees (m : ModelsZF W) (cnt : (W : Set Z).Countable) (high : Towers W)
    (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W) (hx : X ∈ D) (hy : Y ∈ D)
    (ha : a ∈ CountableIn W (X ∪ Y)) : TraceWadge W X Y A B a ↔ TraceWadge D X Y A B a := by
  have hd := (countable_parts (show a ∈ CountableIn D (X ∪ Y) by
    rw [← same_countable d sub old (d.un hx hy)];exact ha)).1
  have x := d.intersection hx hd
  have y := d.intersection hy hd
  have p := pointwise m ha
  exact and_congr Iff.rfl (and_congr Iff.rfl (wadge_agrees m cnt high d sub old x y
    (p.subset m (sub x) (fun _ k => (mem_inter.mp k).2))
    (p.subset m (sub y) (fun _ k => (mem_inter.mp k).2))))

end
end UniversalDet.Companion
