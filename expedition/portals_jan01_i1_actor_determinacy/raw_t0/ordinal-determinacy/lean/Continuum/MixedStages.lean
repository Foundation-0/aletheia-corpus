import Continuum.ActualPair
namespace CanonicalContinuum.Long
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Successor
variable {s₀ s₁ : Presentation} {U D G H P R Q T X A Y S : Z} {δ α β η : UniversalDet.Ord}
namespace Linked
variable (c : Linked s₀ s₁ U D G P R H Q T) (i : Successor.Index s₁ D Q T)
include c

theorem base : Base (extension D G) i.A i.S :=
  base_up ⟨c.left.present.union.model,i.cut.base⟩ c.left.zfc.1 c.left.present.sub

theorem closed : LiteralClosed (extension D G) i.A i.S :=
  closure_up (c.left.old) i.cut.base.conditions i.cut.closed

theorem generic : Generic (extension D G) i.A i.S (H ∩ i.A) := c.across _ _ _ _ i.cut

theorem lifted : ModelsZFC (i.stage G H) := (c.base i).zfc (c.generic i) c.left.zfc.2

theorem sub : extension D G ⊆ i.stage G H := (c.base i).ground (c.generic i)

theorem ground : D ⊆ i.stage G H := fun _ h => c.sub i (c.left.present.sub h)

theorem old : OldPlays D (i.stage G H) :=
  old_trans c.left.present.sub (c.left.old)
    ((c.base i).old (dc_zfc c.left.zfc) (c.closed i) (c.generic i) (eval_extension _ _))

theorem countable : (i.stage G H : Set Z).Countable := extension_countable (extension_countable c.left.count G) _

theorem filter : H ∩ i.A ∈ i.stage G H := (c.base i).generic_mem (c.generic i)

theorem cross (j : Successor.Index s₀ D P R) (hx : X ∈ i.stage G H) :
    ∃ k : Successor.Index s₀ D P R, j.level ≤ k.level ∧ X ∈ k.stage H G := by
  obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp hx
  obtain ⟨τ,hτ,rfl⟩ := (eval_extension _ _ _).mp hn
  have high : (max τ.rank j.level).toZFSet ∈ D := by
    rcases le_total τ.rank j.level with l|l
    · rw [max_eq_right l]
      exact j.cut.high
    rw [max_eq_left l]
    exact c.left.present.union.model.rankOrdinal hτ
  obtain ⟨d,lt,B,T,w,e,_⟩ := c.left.cuts _ high
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp lt
  let k : Successor.Index s₀ D P R := ⟨d,B,T,w,e⟩
  have eq := val_restrict e.union.model.trans (c.left.present.restrict e) τ (rankIn_iff.mpr ⟨hτ,h₁⟩)
  refine ⟨k,h₂.le,?_⟩
  rw [← eq]
  have m := (c.symm.lifted k).1
  exact val_mem m (c.symm.sub k (Successor.filter_in c.right.present i.cut))
    (val_mem m (c.symm.filter k) (c.symm.ground k hτ))

theorem prior {j : Successor.Index s₁ D Q T} (le : i.level ≤ j.level) :
    H ∩ j.A ∩ i.A = H ∩ i.A := by
  have sub := nested c.right.present.union (Limit.laws c.right.present.order) i.cut j.cut le
  ext z
  simp only [mem_inter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,sub h.2⟩,h.2⟩⟩

theorem climbs {j : Successor.Index s₁ D Q T} (le : i.level ≤ j.level) :
    i.stage G H ⊆ j.stage G H := by
  intro x hx
  obtain ⟨τ,hτ,rfl⟩ := (eval_extension _ _ _).mp hx
  have m := (c.lifted j).1
  have pre : H ∩ i.A ∈ j.stage G H := by
    rw [← c.prior i le]
    exact m.intersection (c.filter j) (c.ground j i.cut.base.conditions)
  exact val_mem m pre (c.sub j hτ)

variable (j : Successor.Index s₁ D Q T)

theorem same (hx : X ∈ D) :
    CountableIn (i.stage G H) X = CountableIn D X :=
  same_countable c.left.present.union.model (c.ground i) (c.old i) hx

theorem downward (le : i.level ≤ j.level) (sp : i.splices)
    (high : Towers (i.stage G H)) (hx : X ∈ D) (ha : A ∈ i.stage G H)
    (sub : A ⊆ CountableIn D X) (h : OnClub (j.stage G H) X A) :
    OnClub (i.stage G H) X A := by
  have l := Limit.laws c.right.present.order
  have π := projection c.right.present.union l i.cut j.cut le
  have paste := paste_project c.right.present.union l i.cut j.cut le sp
  have full := c.generic j
  have pre := c.generic i
  have eq := (c.prior i le).symm
  have q := tail_generic (c.base j) (c.base i) π full pre eq
  have closed := tail_closed c.left.zfc (c.base j) (c.base i) π paste (c.closed j) (c.closed i) pre
  have top := top_tail π full j.cut.top
  rw [← eq] at top
  apply reflect_club (c.lifted i) (c.countable i) high
    (tail_base (c.base j) (c.base i) pre) top closed q (c.ground i hx) ha
    ((c.same i hx) ▸ sub)
  unfold Successor.Index.stage
  rw [← quotient_world (c.base j) (c.base i) full pre eq]
  exact h

variable (k : Successor.Index s₀ D P R)

theorem transfer (sp : k.splices) (high : Towers (k.stage H G))
    (hx : X ∈ D) (ha : A ∈ k.stage H G) (sub : A ⊆ CountableIn D X)
    (h : OnClub (i.stage G H) X A) : OnClub (k.stage H G) X A := by
  obtain ⟨C,club,ck⟩ := h
  obtain ⟨l,le,mem⟩ := c.cross i k club.member
  exact c.symm.downward k l le sp high hx ha sub
    ⟨C,same_club c.left.present.union.model (c.ground i) (c.symm.ground l) (c.old i)
      (c.symm.old l) hx club mem,ck⟩

theorem club_iff
    (high : Towers (i.stage G H)) (high' : Towers (k.stage H G))
    (hx : X ∈ D) (ha : A ∈ i.stage G H) (hb : A ∈ k.stage H G)
    (sub : A ⊆ CountableIn D X) : OnClub (i.stage G H) X A ↔ OnClub (k.stage H G) X A :=
  ⟨c.transfer i k (c.left.joins _ _ _ _ k.cut) high' hx hb sub,
    c.symm.transfer k i (c.right.joins _ _ _ _ i.cut) high hx ha sub⟩

end Linked
end
end CanonicalContinuum.Long
