import UniversalDet.SuccessorNest

/-!
# Two chains of actual transitive models

A cut on the left uses the H-filter on a set order over the full G
restoration. Reversing G,H gives the other chain. Every member of one
chain occurs in the other, at an index above any prescribed cut.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {s : Presentation} {U D G H P R X : Z}

structure Index (s : Presentation) (D P R : Z) where
  level : Ord
  A : Z
  S : Z
  t : Z
  cut : CutOrder s D P R level A S t

def Index.stage (i : Index s D P R) (G H : Z) := extension (extension D G) (H ∩ i.A)

def Index.splices (i : Index s D P R) := Paste P R i.A i.S

structure Joint (s : Presentation) (U D P R G H : Z) : Prop where
  left : Presented s U D G P R
  right : Presented s U D H P R
  count : (U : Set Z).Countable
  dc : DC D
  uniform : UniformCuts s U D P R
  across : Across s D P R G H
  back : Across s D P R H G

namespace Joint

theorem exists_over (u : Presented s U D G P R) (count : (U : Set Z).Countable)
    (dc : DC D) (h : UniformCuts s U D P R) : ∃ H, Joint s U D P R G H := by
  obtain ⟨H,v,k⟩ := partner u count
  exact ⟨H,u,v,count,dc,h,k,k.symm u v (h.one u.generic) (h.one v.generic) count⟩

variable (c : Joint s U D P R G H) (i : Index s D P R)
include c

theorem swap : Joint s U D P R H G :=
  ⟨c.right,c.left,c.count,c.dc,c.uniform,c.back,c.across⟩

theorem cuts : CofinalCuts s D G P R := c.uniform.one c.left.generic

theorem model : ModelsZFC (extension D G) := c.left.model c.cuts

theorem small : (extension D G : Set Z).Countable :=
  extension_countable (c.count.mono (fun _ k => c.left.trans _ c.left.ground k)) _

theorem base : Base (extension D G) i.A i.S :=
  base_up ⟨c.left.union.model,i.cut.base⟩ c.model.1 c.left.sub

theorem closed : LiteralClosed (extension D G) i.A i.S :=
  closure_up (c.left.old c.dc c.cuts) i.cut.base.conditions i.cut.closed

theorem generic : Generic (extension D G) i.A i.S (H ∩ i.A) := c.across _ _ _ _ i.cut

theorem lifted : ModelsZFC (i.stage G H) := (c.base i).zfc (c.generic i) c.model.2

theorem sub : extension D G ⊆ i.stage G H := (c.base i).ground (c.generic i)

theorem ground : D ⊆ i.stage G H := fun _ h => c.sub i (c.left.sub h)

theorem old : OldPlays D (i.stage G H) :=
  old_trans c.left.sub (c.left.old c.dc c.cuts)
    ((c.base i).old (dc_zfc c.model) (c.closed i) (c.generic i) (eval_extension _ _))

theorem countable : (i.stage G H : Set Z).Countable := extension_countable c.small _

theorem filter : H ∩ i.A ∈ i.stage G H := (c.base i).generic_mem (c.generic i)

theorem cross (j : Index s D P R) (hx : X ∈ i.stage G H) :
    ∃ k : Index s D P R, j.level ≤ k.level ∧ X ∈ k.stage H G := by
  obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp hx
  obtain ⟨τ,hτ,rfl⟩ := (eval_extension _ _ _).mp hn
  have high : (max τ.rank j.level).toZFSet ∈ D := by
    rcases le_total τ.rank j.level with l|l
    · rw [max_eq_right l]
      exact j.cut.high
    rw [max_eq_left l]
    exact c.left.union.model.rankOrdinal hτ
  obtain ⟨d,lt,B,T,w,e,_⟩ := c.cuts _ high
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp lt
  let k : Index s D P R := ⟨d,B,T,w,e⟩
  have eq := val_restrict e.union.model.trans (c.left.restrict e) τ (rankIn_iff.mpr ⟨hτ,h₁⟩)
  refine ⟨k,h₂.le,?_⟩
  rw [← eq]
  have m := (c.swap.lifted k).1
  exact val_mem m (c.swap.sub k (filter_in c.right i.cut))
    (val_mem m (c.swap.filter k) (c.swap.ground k hτ))

theorem prior {j : Index s D P R} (le : i.level ≤ j.level) :
    H ∩ j.A ∩ i.A = H ∩ i.A := by
  have sub := nested c.left.union (Limit.laws c.left.order) i.cut j.cut le
  ext z
  simp only [mem_inter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,sub h.2⟩,h.2⟩⟩

theorem climbs {j : Index s D P R} (le : i.level ≤ j.level) :
    i.stage G H ⊆ j.stage G H := by
  intro x hx
  obtain ⟨τ,hτ,rfl⟩ := (eval_extension _ _ _).mp hx
  have m := (c.lifted j).1
  have pre : H ∩ i.A ∈ j.stage G H := by
    rw [← c.prior i le]
    exact m.intersection (c.filter j) (c.ground j i.cut.base.conditions)
  exact val_mem m pre (c.sub j hτ)

end Joint
end
end UniversalDet.Successor
