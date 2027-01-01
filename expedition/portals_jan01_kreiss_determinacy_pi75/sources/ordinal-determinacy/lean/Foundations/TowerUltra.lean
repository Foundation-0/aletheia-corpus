import Foundations.TowerFilter

/-! Every support occurs, every ground subset is decided, and the
decisions commute with restriction and include all ground clubs. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

namespace Run
variable (u : Run M κ g)
include u

theorem full (hx : X ∈ rankIn M κ) : pair X (CountableIn M X) ∈ g := by
  have m := u.model.1
  have d := Magidor.cut m u.card
  have hv := countable_in m (low hx)
  obtain ⟨p,hp⟩ := u.gen.nonempty
  obtain ⟨q,hq,w⟩ := u.hit (single m (m.ordered (low hx) hv)) hp (by
    intro r hr _
    obtain ⟨Y,hy,B,rfl,_⟩ := unpack m hr
    have xy := d.un hx hy
    have h := expand u.model u.card xy hr (fun _ e => mem_union.mpr (.inr e))
    have k := u.forcing.left h
    obtain ⟨_,z⟩ := positive_of_pair m k
    have l : X ⊆ X ∪ Y := fun _ e => mem_union.mpr (.inl e)
    have t (a) (ha : a ∈ Projection.pull (CountableIn M (X ∪ Y)) Y B) :=
      trace_count m (z.domain ha) (low hx)
    have j := (z.down u.model (low hx) (low xy) l hv (fun _ e => e) t).condition m u.card hx
    exact ⟨_,k,h,_,mem_singleton.mpr rfl,(below m k j).mpr ⟨l,t⟩⟩)
  exact mem_singleton.mp hq ▸ w

theorem split (h : pair X A ∈ g) (hb : B ∈ M) (hc : C ∈ M)
    (b : B ⊆ CountableIn M X) (c : C ⊆ CountableIn M X)
    (k : ∀ a ∈ A, a ∈ B ∨ a ∈ C) : pair X B ∈ g ∨ pair X C ∈ g := by
  have m := u.model.1
  have hx := (u.parts h).1
  have s := m.pair _ (m.ordered (low hx) hb) _ (m.ordered (low hx) hc)
  obtain ⟨p,hp,e⟩ := u.hit s h (by
    intro q hq r
    obtain ⟨Y,hy,D,rfl,t⟩ := unpack m hq
    obtain ⟨l,w⟩ := (below m hq (u.gen.cond _ h)).mp r
    let V := CountableIn M Y
    let cut := fun S => D ∩ Projection.pull V X S
    have left (S : Z) (hs : S ∈ M) : cut S ∈ M :=
      m.intersection t.member (Projection.pull_mem m (countable_in m (low hy)) (low hx) hs)
    have sub (S) : cut S ⊆ V := fun _ e => t.domain (mem_inter.mp e).1
    have go (S) (hs : S ∈ M) (d : S ⊆ CountableIn M X) (j : Positive M Y (cut S)) :
        ∃ r ∈ space M κ, relates (order M κ) r (pair Y D) ∧
          relates (order M κ) r (pair X S) := by
      have v := j.condition m u.card hy
      have f (a) (ha : a ∈ cut S) := (pull_iff (j.domain ha)).mp (mem_inter.mp ha).2
      have y := (j.down u.model (low hx) (low hy) l hs d f).condition m u.card hx
      exact ⟨_,v,thin_below m v hq (fun _ e => (mem_inter.mp e).1),(below m v y).mpr ⟨l,f⟩⟩
    have cover (a) (ha : a ∈ D) : a ∈ cut B ∨ a ∈ cut C :=
      (k _ (w _ ha)).imp (fun e => mem_inter.mpr ⟨ha,(pull_iff (t.domain ha)).mpr e⟩)
        (fun e => mem_inter.mpr ⟨ha,(pull_iff (t.domain ha)).mpr e⟩)
    rcases t.split u.model (low hy) (left _ hb) (left _ hc) (sub B) (sub C) cover with v|v
    · obtain ⟨r,z,x,y⟩ := go _ hb b v
      exact ⟨_,z,x,_,mem_insert _ _,y⟩
    obtain ⟨r,z,x,y⟩ := go _ hc c v
    exact ⟨_,z,x,_,mem_insert_of_mem _ (mem_singleton.mpr rfl),y⟩)
  simp only [mem_insert_iff,mem_singleton] at hp
  rcases hp with rfl|rfl
  · exact .inl e
  exact .inr e

theorem decides (hx : X ∈ rankIn M κ) (ha : A ∈ M) (d : A ⊆ CountableIn M X) :
    pair X (CountableIn M X \ A) ∈ g ↔ pair X A ∉ g := by
  constructor
  · intro h k
    obtain ⟨a,l,r⟩ := u.frequently h k
    exact (mem_sdiff.mp l).2 r
  intro n
  refine (u.split (u.full hx) ha (u.model.1.difference (countable_in u.model.1 (low hx)) ha)
    d (fun _ e => (mem_sdiff.mp e).1) ?_).resolve_left n
  exact fun _ e => or_iff_not_imp_left.mpr (fun w => mem_sdiff.mpr ⟨e,w⟩)

theorem club (hx : X ∈ rankIn M κ) (c : ClosedUnbounded M X C) : pair X C ∈ g := by
  by_contra n
  have h := (u.decides hx c.member c.domain).mpr n
  obtain ⟨a,l,r⟩ := (u.parts h).2.meets _ c
  exact (mem_sdiff.mp r).2 l

theorem coherent (hx : X ∈ rankIn M κ) (hy : Y ∈ rankIn M κ) (s : X ⊆ Y)
    (ha : A ∈ M) (d : A ⊆ CountableIn M X) :
    pair Y (Projection.pull (CountableIn M Y) X A) ∈ g ↔ pair X A ∈ g := by
  constructor
  · intro h
    exact u.pushes h hx s ha d (fun _ k => (pull_iff ((u.parts h).2.domain k)).mp k)
  intro h
  by_contra n
  have hb := Projection.pull_mem u.model.1 (countable_in u.model.1 (low hy)) (low hx) ha
  have l := (u.decides hy hb (by unfold Projection.pull; exact sep_subset)).mpr n
  obtain ⟨q,hq,k,t⟩ := u.gen.directed _ h _ l
  have v := u.gen.cond _ hq
  obtain ⟨U,hu,B,rfl,b⟩ := unpack u.model.1 v
  obtain ⟨a,w⟩ := b.exists u.model (low hu)
  have e := ((below u.model.1 v (u.gen.cond _ h)).mp k).2 _ w
  obtain ⟨j,p⟩ := mem_sdiff.mp (((below u.model.1 v (u.gen.cond _ l)).mp t).2 _ w)
  exact p ((pull_iff j).mpr (by rwa [trace_trace s]))

end Run
end
end UniversalDet.Foundations.Tower
