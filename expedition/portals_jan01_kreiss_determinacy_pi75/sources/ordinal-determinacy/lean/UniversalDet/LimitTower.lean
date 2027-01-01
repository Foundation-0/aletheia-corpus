import UniversalDet.LimitTables

/-!
# Descending the full segment and its approximation tests

The source hierarchy has actual countable height θ. Neither inaccessibility
of θ in the exterior nor external countable closure of any source stage
is used. The approximation test is transported through a higher ambient
structure, and quantifies over the source stage's own subsets.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order

variable {M N T K : Z} {π : Z → Z} {a θ Θ : Ord} {E D : Ord → Z} {d g : Ord → Ord}

structure Tower (Θ : Ord) (E : Ord → Z) (g : Ord → Ord) : Prop where
  lim : IsSuccLimit Θ
  ords : ∀ a < Θ, ∀ i : Ord, i < Θ ↔ i.toZFSet ∈ E a
  small : ∀ a < Θ, g a < Θ
  segments : ∀ a < Θ, Segment (E 0) E g a

theorem Tower.zf (h : Tower Θ E g) (ha : a < Θ) : ModelsZF (E a) :=
  (h.segments a ha).model _ le_rfl

theorem Tower.approx (h : Tower Θ E g) (ha : a < Θ) :
    Approx.Property (E a) (E (a+1)) (g a) := by
  obtain ⟨_,W,sub,p⟩ := (h.segments _ (h.lim.succ_lt ha)).earlier a (lt_succ a)
  exact fun A hA => p A (sub hA)

theorem tower_of_ready {Ω : Cardinal.{0}} {φ : Rule}
    (hΩ : Ω.IsInaccessible) (b : ∀ i < Ω.ord, Build E φ i)
    (h : ∀ i < Ω.ord, Ready Ω E i) : Tower Ω.ord E (bound Ω E) := by
  have lim := Cardinal.isSuccLimit_ord hΩ.aleph0_lt.le
  exact ⟨lim,fun i hi => ((h i hi).stage i le_rfl).same,
    fun i hi => (bound_spec ((h _ (lim.succ_lt hi)).earlier i (lt_succ i))).1,
    fun i hi => (h i hi).segment (b i hi)⟩

structure Collapse (M N : Z) (π : Z → Z) (θ Θ : Ord)
    (D E : Ord → Z) (d g : Ord → Ord) (T : Z) : Prop extends Tables M N π θ Θ D E T where
  tower : Tower Θ E g
  small : ∀ i < θ, d i < θ
  bound : ∀ i < θ, up π (d i) = g (up π i)

theorem collapse_bounds (e : Tables M N π θ Θ D E T) (t : Tower Θ E g)
    (hc : Named M π (table Θ (fun i => (g i).toZFSet))) :
    ∃ d, Collapse M N π θ Θ D E d g T := by
  obtain ⟨A,U,r⟩ := tables_exist e.toHeight hc
  let d (i : Ord) := (A i).rank
  have eq (i : Ord) (hi : i < θ) : (d i).toZFSet = A i :=
    ((r.ordinal (r.inside i hi)).mpr (by rw [r.stage _ hi]; exact isOrdinal_toZFSet _)).toZFSet_rank_eq
  have hd (i : Ord) (hi : i < θ) : d i < θ := by
    rw [← Ordinal.toZFSet_mem_toZFSet_iff,eq i hi,e.elem.mem (r.inside i hi) e.top,
      r.stage i hi,e.image,Ordinal.toZFSet_mem_toZFSet_iff]
    exact t.small _ (e.below hi)
  refine ⟨d,e,t,hd,?_⟩
  intro i hi
  rw [up,eq i hi,r.stage i hi,Ordinal.rank_toZFSet]

namespace Collapse
variable (c : Collapse M N π θ Θ D E d g T)
include c

theorem limit : IsSuccLimit θ := c.toHeight.limit c.tower.lim

theorem zf (ha : a < θ) : ModelsZF (D a) :=
  c.model ha (c.tower.zf (c.below ha))

theorem ords (ha : a < θ) (i : Ord) : i < θ ↔ i.toZFSet ∈ D a :=
  c.same ha (c.tower.ords _ (c.below ha)) i

theorem height (ha : a < θ) (x : Z) (hx : x ∈ D a) : x.rank < θ :=
  (c.ords ha _).mpr ((c.zf ha).rankOrdinal hx)

theorem stage_count (ha : a < θ) : (D a : Set Z).Countable :=
  c.count.mono (fun _ hx => c.left _ (c.inside _ ha) hx)

theorem height_count : (θ.toZFSet : Set Z).Countable :=
  c.count.mono (fun _ hx => c.left _ c.top hx)

theorem estimate (ha : a < θ) : Approx.Property (D a) (D (a+1)) (d a) := by
  have h : a+1 < θ := c.limit.succ_lt ha
  have hm := c.inside _ h
  have bound := c.small a ha
  have he : π (d a).toZFSet = (g (up π a)).toZFSet :=
    (c.ord (c.mem bound)).trans (congrArg _ (c.bound a ha))
  have hn : ModelsZF (π (D (a+1))) := by
    rw [c.toTables.stage _ h]
    exact c.tower.zf (c.below h)
  apply (Test.transfer c.elem c.left c.right (c.inside _ ha) hm (c.mem bound) he
    (c.zf h) hn ((c.ords h _).mp bound)).mpr
  rw [c.toTables.stage _ ha,c.toTables.stage _ h,c.succ (c.mem h)]
  exact c.tower.approx (c.below ha)

theorem segment (ha : a < θ) : Segment (D 0) D d a where
  start := rfl
  descend := by
    intro i j hij hja
    have hj := hja.trans_lt ha
    have hi := hij.trans_lt hj
    apply c.descend hi hj
    apply (c.tower.segments _ (c.below hj)).descend _ le_rfl
    exact hij.eq_or_lt.elim (fun eq => eq ▸ le_rfl)
      (fun lt => ((c.lt (c.mem hi) (c.mem hj)).mp lt).le)
  model := fun _ h => c.zf (h.trans_lt ha)
  limit := by
    intro i hi lim
    have h := hi.trans_lt ha
    exact c.limit_iff h lim ((c.tower.segments _ (c.below h)).limit _ le_rfl ((c.lim (c.mem h)).mp lim))
  earlier := by
    intro i hi
    have h := hi.trans ha
    have hs := c.limit.succ_lt h
    exact ⟨fun β lt => (c.zf hs).rank_mem ((c.ords hs _).mp (lt.trans (c.small i h))),
      D i,fun _ hx => hx,c.estimate h⟩

theorem collapsed : Tower θ D d :=
  ⟨c.limit,fun _ ha => c.ords ha,c.small,fun _ ha => c.segment ha⟩

end Collapse

/-- Extra named parameters and one-predicate expansions can be kept in
the same hull as the two ordinal-indexed tables. -/
theorem countable_tower (t : Tower Θ E g) {a : Set Z} (ha : a.Countable)
    (P : ℕ → Z → Prop) :
    ∃ (M N : Z) (π : Z → Z) (θ : Ord) (D : Ord → Z) (d : Ord → Ord) (T : Z),
      Collapse M N π θ Θ D E d g T ∧ (∀ x ∈ a, Named M π x) ∧
      ∀ i, Expanded M N π (P i) := by
  let c := table Θ (fun i => (g i).toZFSet)
  have hc : (insert Θ.toZFSet (insert (table Θ E) (insert c a))).Countable :=
    ((ha.insert _).insert _).insert _
  obtain ⟨M,N,π,e,named,exp⟩ := high_map hc P
  obtain ⟨θ,h⟩ := height_of_named e (named _ (Or.inl rfl))
  obtain ⟨D,T,r⟩ := tables_exist h (named _ (Or.inr (Or.inl rfl)))
  obtain ⟨d,q⟩ := collapse_bounds r t (named _ (Or.inr (Or.inr (Or.inl rfl))))
  exact ⟨M,N,π,θ,D,d,T,q,fun x hx => named x (Or.inr (Or.inr (Or.inr hx))),exp⟩

end
end UniversalDet.Limit
