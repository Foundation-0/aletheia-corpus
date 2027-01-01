import UniversalDet.SeedAll
import UniversalDet.ForcingZFC

/-! First lift, through an arbitrary fixed small set forcing. The
second lift (SeedStep) is through the two different column orders. -/
namespace UniversalDet.Seed
open ZFSet Iteration Columns Search.Code.Collapse Forcing
noncomputable section
variable {M N P R g h : Z} {γ δ θ : Ord} {j : Z → Z}

structure Prepared (M N : Z) (δ θ : Ord) (j : Z → Z) : Prop where
  critical : Critical M N j δ
  inclusion : Elementary (fun _ => False) M N id
  height : j δ.toZFSet = θ.toZFSet
  small : ∀ x ∈ M, x.rank < θ
  graph : ∀ A ∈ M, graphOn A j ∈ N

namespace Prepared
variable (a : Prepared M N δ θ j)
include a

theorem sub : M ⊆ N := fun _ h => a.inclusion.maps h

theorem low (x : Z) (hx : x ∈ N) (lt : x.rank < δ) : x ∈ M := by
  have e := map_rankIn a.inclusion a.critical.source a.critical.target.trans a.critical.high
  simp only [id_eq,Ordinal.rank_toZFSet] at e
  have h := rankIn_iff.mpr ⟨hx,lt⟩
  rw [← e] at h
  exact (rankIn_iff.mp h).1

theorem base (b : Base M P R) : Base N P R :=
  ⟨a.critical.target,⟨a.sub b.order.conditions,a.sub b.order.order,
    b.order.domain,b.order.refl,b.order.trans⟩⟩

theorem lift (b : Base M P R) (hp : P.rank < δ) (hr : R.rank < δ)
    (gen : Generic N P R g) :
    ∃ l, Prepared (extension M g) (extension N g) δ θ l := by
  have c := a.critical
  have n := a.base b
  have eq := c.low a.low b.order.conditions hp
  have er := c.low a.low b.order.order hr
  have gg := down_generic a.sub gen
  have d : SetLift M N P R g g j := by
    refine ⟨c.elem,b,?_,gg,?_,?_⟩
    · rwa [eq,er]
    · rwa [eq,er]
    · intro p h
      have k := gen.cond _ h
      rw [c.low a.low (b.point k) ((rank_lt_of_mem k).trans hp)]
      exact h
  obtain ⟨l,e,com⟩ := d.lift
  have i := same_order a.inclusion b n gen
  have sub : extension M g ⊆ extension N g := fun _ h => i.maps h
  have w := n.zf gen
  have high := b.ground gg c.high
  have hd := d.ordinals com c.high
  refine ⟨l,⟨b.zf gg,w,e,high,?_,?_⟩,i,hd.trans a.height,?_,?_⟩
  · intro t lt
    exact (d.ordinals com (b.model.trans _ c.high
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))).trans (c.fixed _ lt)
  · rw [hd]; exact c.moved
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := (eval_extension _ _ _).mp hx
    exact (val_rank _ _).trans_lt (a.small t ht)
  · exact fun _ hx => lift_graph b.model w a.sub (n.ground gen) sub
      (n.generic_mem gen) (n.generic_mem gen) c.elem a.graph (eval_extension M g) e com hx

theorem step (lt : γ < δ) (level : Rows.Level M γ) : Step M N γ δ θ j := by
  have c := a.critical
  have high : θ.toZFSet ∈ N := a.height ▸ c.elem.maps c.high
  have moved : δ < θ := Ordinal.toZFSet_mem_toZFSet_iff.mp (a.height ▸ c.moved)
  have other := (Rows.elementary c.source c.target a.inclusion level.cardinal.1).mp level
  exact ⟨c,a.inclusion,a.height,a.small,a.graph,level.ready c.source c.high lt,
    other.ready c.target high (lt.trans moved)⟩

theorem next (count : (N : Set Z).Countable)
    (b : Base M P R) (hp : P.rank < δ) (hr : R.rank < δ)
    (gen : Generic N P R g) (lt : γ < δ) (level : Rows.Level (extension M g) γ) :
    CardinalIn (extension M g) δ ∧ RegularBound (extension M g) δ ∧
      ∀ h, Generic (extension M g) (order (extension M g) γ δ)
        (reverse (order (extension M g) γ δ)) h →
        Rows.Level (extension (extension M g) h) δ := by
  obtain ⟨l,d⟩ := a.lift b hp hr gen
  exact ⟨d.critical.cardinal,d.critical.regular,
    fun _ hh => (d.step lt level).all (extension_countable count _) hh⟩

end Prepared
end
end UniversalDet.Seed
