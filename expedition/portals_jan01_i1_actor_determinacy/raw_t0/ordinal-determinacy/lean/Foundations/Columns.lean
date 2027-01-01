import Foundations.MagidorBounds
import UniversalDet.Projection
import UniversalDet.SearchHomogeneity

/-! Bounded columns give precisely the earlier ranks at limit cuts.
The restriction of a full generic is a genuine initial-collapse generic. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Order Search.Code Search.Code.Collapse Forcing
variable {M X D G p q : Z} {α δ : Ord}

theorem finite_small (lim : IsSuccLimit α) (fin : finite p)
    (low : ∀ z ∈ p, z.rank < α) : p.rank < α := by
  obtain ⟨l,hl⟩ := fin
  have b : ∃ β < α, ∀ z ∈ l, z.rank < β := by
    simp only [hl] at low
    clear hl
    induction l with
    | nil => exact ⟨0,lim.pos,by simp⟩
    | cons z l ih =>
      obtain ⟨β,hβ,h⟩ := ih (fun y hy => low _ (List.mem_cons_of_mem _ hy))
      refine ⟨max (succ z.rank) β,max_lt (lim.succ_lt (low _ List.mem_cons_self)) hβ,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | k
      · exact (lt_succ _).trans_le (le_max_left _ _)
      exact (h _ k).trans_le (le_max_right _ _)
  obtain ⟨β,hβ,k⟩ := b
  exact (rank_le_iff.mpr (fun z hz => k z ((hl z).mp hz))).trans_lt hβ

theorem condition_rank (lim : IsSuccLimit α) (big : Ordinal.omega0 < α)
    (hp : p ∈ levy α) : p.rank < α := by
  have h := levy_mem.mp hp
  apply finite_small lim h.1
  intro z hz
  obtain ⟨n,hn,b,hb,y,hy,rfl⟩ := h.2.2 _ hz
  have rb := (rank_lt_of_mem hb).trans_eq (Ordinal.rank_toZFSet α)
  have rn := (rank_lt_of_mem hn).trans ((Ordinal.rank_toZFSet _).trans_lt big)
  exact pair_below lim (pair_below lim rn rb) ((rank_lt_of_mem hy).trans rb)

theorem levy_rank (lim : IsSuccLimit δ) (big : Ordinal.omega0 < δ) :
    (levy δ).rank ≤ δ :=
  rank_le_iff.mpr fun _ hp => condition_rank lim big hp

theorem levy_mono (le : α ≤ δ) : levy α ⊆ levy δ := by
  intro p hp
  obtain ⟨fin,u,c⟩ := levy_mem.mp hp
  refine levy_mem.mpr ⟨fin,u,?_⟩
  intro z hz
  obtain ⟨n,hn,b,hb,y,hy,rfl⟩ := c _ hz
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  exact ⟨n,hn,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (hi.trans_le le),y,hy,rfl⟩

theorem restrict_rank (hp : p ∈ levy δ) (l : p.rank < α) : p ∈ levy α := by
  obtain ⟨fin,u,c⟩ := levy_mem.mp hp
  refine levy_mem.mpr ⟨fin,u,?_⟩
  intro z hz
  obtain ⟨n,hn,b,hb,y,hy,rfl⟩ := c _ hz
  obtain ⟨i,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  have t := isTransitive_vonNeumann α
  have zlow := t _ (mem_vonNeumann.mpr l) hz
  have blow := snd_in t (fst_in t zlow)
  exact ⟨n,hn,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((Ordinal.rank_toZFSet i).symm.trans_lt (mem_vonNeumann.mp blow)),y,hy,rfl⟩

theorem cardinal_of_either (large : ExtendibleIn M δ ∨ SupercompactIn M δ) :
    Ordinal.omega0 < δ ∧ CardinalIn M δ :=
  large.elim (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)

theorem cut_dense (m : ModelsZF M) (large : ExtendibleIn M δ ∨ SupercompactIn M δ)
    (hx : X ∈ M) (small : X.rank < δ) (hd : D ∈ M)
    (dense : ∀ x ∈ X, ∀ p ∈ levy δ, ∃ q ∈ levy δ, p ⊆ q ∧ pair x q ∈ D) :
    ∃ α < δ, Ordinal.omega0 < α ∧ IsSuccLimit α ∧
      ∀ x ∈ X, ∀ p ∈ levy α, ∃ q ∈ levy α, p ⊆ q ∧ pair x q ∈ D := by
  have hq := levy_in m (cardinal_of_either large).2.1
  have card := cardinal_of_either large
  have bound := levy_rank (card.2.limit m card.1.le) card.1
  obtain ⟨α,hα,w,lim,rows⟩ := large.elim
    (fun h => reflect_dense m h hx small hq bound hd dense)
    (fun h => Magidor.dense m h hx small hq bound hd dense)
  refine ⟨α,hα,w,lim,?_⟩
  intro x hx' p hp
  have h := levy_mono hα.le hp
  obtain ⟨q,hq',hq'',sub,entry⟩ :=
    rows x hx' p (rankIn_iff.mpr ⟨m.trans _ hq h,condition_rank lim w hp⟩) h
  exact ⟨q,restrict_rank hq'' (rankIn_iff.mp hq').2,fun _ z => sub _ z,entry⟩

theorem finite_sub (sub : q ⊆ p) (hp : finite p) : finite q := by
  classical
  obtain ⟨l,h⟩ := hp
  refine ⟨l.filter (fun x => decide (x ∈ q)),fun z => ?_⟩
  simp only [List.mem_filter,decide_eq_true_eq,← h]
  exact ⟨fun k => ⟨sub k,k⟩,And.right⟩

theorem restrict_columns (hp : p ∈ levy δ) (sub : q ⊆ p)
    (rows : q ⊆ ambient α.toZFSet) : q ∈ levy α := by
  have h := levy_mem.mp hp
  refine levy_mem.mpr ⟨finite_sub sub h.1,fun _ _ _ a b => h.2.1 (sub a) (sub b),?_⟩
  intro z hz
  obtain ⟨n,hn,b,_,y,hy,rfl⟩ := h.2.2 _ (sub hz)
  exact ⟨n,hn,b,(pair_mem_prod.mp (pair_mem_prod.mp (rows hz)).1).2,y,hy,rfl⟩

theorem initial_projection (le : α ≤ δ) :
    Projection (levy δ) (reverse (levy δ)) (levy α) (reverse (levy α)) := by
  have sub := levy_mono le
  refine ⟨sub,fun _ h _ k r => reverse_mem.mpr ⟨sub h,sub k,(reverse_mem.mp r).2.2⟩,?_⟩
  intro p hp
  let a := p ∩ ambient α.toZFSet
  have ap : a ⊆ p := fun _ h => (mem_inter.mp h).1
  have ha := restrict_columns hp ap (fun _ h => (mem_inter.mp h).2)
  refine ⟨a,ha,reverse_mem.mpr ⟨hp,sub ha,ap⟩,?_,?_⟩
  · intro b hb r
    exact reverse_mem.mpr ⟨ha,hb,fun _ k => mem_inter.mpr
      ⟨(reverse_mem.mp r).2.2 k,levy_bound (levy_mem.mp hb) k⟩⟩
  intro b hb r
  have h := levy_mem.mp hp
  have k := levy_mem.mp (sub hb)
  have cross {i x y : Z} (px : pair i x ∈ p) (by' : pair i y ∈ b) : x = y := by
    obtain ⟨n,hn,c,_,z,hz,e⟩ := h.2.2 _ px
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    have hnc := (pair_mem_prod.mp (levy_bound (levy_mem.mp hb) by')).1
    exact k.2.1 ((reverse_mem.mp r).2.2 (mem_inter.mpr ⟨px,pair_mem_prod.mpr
      ⟨hnc,(isOrdinal_toZFSet α).mem_trans hz (pair_mem_prod.mp hnc).2⟩⟩)) by'
  have both : p ∪ b ∈ levy δ := by
    refine levy_mem.mpr ⟨finite_union h.1 k.1,?_,fun t ht =>
      (mem_union.mp ht).elim (h.2.2 t) (k.2.2 t)⟩
    intro i x y hx hy
    rcases mem_union.mp hx with u|u <;> rcases mem_union.mp hy with v|v
    · exact h.2.1 u v
    · exact cross u v
    · exact (cross v u).symm
    · exact k.2.1 u v
  exact ⟨_,both,reverse_mem.mpr ⟨both,hp,fun _ z => mem_union.mpr (.inl z)⟩,
    reverse_mem.mpr ⟨both,sub hb,fun _ z => mem_union.mpr (.inr z)⟩⟩

abbrev LevyGeneric (M : Z) (α : Ord) (G : Z) :=
  Generic M (levy α) (reverse (levy α)) G

theorem initial_generic (m : ModelsZF M) (hd : δ.toZFSet ∈ M)
    (gen : LevyGeneric M δ G) (le : α ≤ δ) : LevyGeneric M α (G ∩ levy α) :=
  (initial_projection le).generic m.trans m.sep (levy_order m hd).order (fun _ h => h) gen

end
end UniversalDet.Foundations
