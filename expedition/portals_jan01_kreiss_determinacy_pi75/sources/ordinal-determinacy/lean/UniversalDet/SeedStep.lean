import UniversalDet.ColumnTransport
import UniversalDet.LimitLevel

/-! A reflected one-step collapse. The projection is a projection of
the two actual sets of conditions. Its generic hit supplies the lift.
We use no preservation of DC at the new length as an input. -/
namespace UniversalDet.Seed
open ZFSet Iteration Columns Search.Code.Collapse Forcing
noncomputable section
variable {M N g h p : Z} {γ δ θ : Ord} {j : Z → Z}

structure Step (M N : Z) (γ δ θ : Ord) (j : Z → Z) : Prop where
  critical : Critical M N j δ
  inclusion : Elementary (fun _ => False) M N id
  height : j δ.toZFSet = θ.toZFSet
  small : ∀ x ∈ M, x.rank < θ
  graph : ∀ A ∈ M, graphOn A j ∈ N
  lower : Ready M γ δ
  upper : Ready N γ θ

namespace Step
variable (s : Step M N γ δ θ j)
include s

theorem jump : δ < θ := Ordinal.toZFSet_mem_toZFSet_iff.mp (s.height ▸ s.critical.moved)

theorem sub : M ⊆ N := fun _ h => s.inclusion.maps h

theorem low (x : Z) (hx : x ∈ N) (lt : x.rank < δ) : x ∈ M := by
  have e := map_rankIn s.inclusion s.lower.model s.upper.model.trans s.lower.height
  simp only [id_eq,Ordinal.rank_toZFSet] at e
  have h := rankIn_iff.mpr ⟨hx,lt⟩
  rw [← e] at h
  exact (rankIn_iff.mp h).1

theorem fixed (hp : p ∈ order M γ δ) : j p = p :=
  s.critical.condition s.low
    (s.critical.cardinal.limit s.lower.model (s.lower.infinite.trans s.lower.below).le)
    s.lower.toGround s.lower.below hp

theorem maps : j (order M γ δ) = order N γ θ :=
  s.lower.map s.upper.toGround s.critical.elem
    (s.critical.fixed _ (s.lower.infinite.trans s.lower.below))
    (s.critical.fixed _ s.lower.below) s.height

theorem rel : j (reverse (order M γ δ)) = reverse (order N γ θ) := by
  rw [map_reverse s.lower.model s.upper.model s.critical.elem s.lower.internal,s.maps]

theorem project : Projection (order N γ θ) (reverse (order N γ θ))
    (order M γ δ) (reverse (order M γ δ)) := by
  have r : Ground N γ δ := ⟨s.upper.model,s.upper.row,s.sub s.lower.height⟩
  have eq : order M γ δ = order N γ δ := s.lower.map r s.inclusion rfl rfl rfl
  rw [eq]
  exact s.upper.projection r s.jump

theorem projected (gen : Generic N (order N γ θ) (reverse (order N γ θ)) h) :
    Generic M (order M γ δ) (reverse (order M γ δ)) (h ∩ order M γ δ) :=
  s.project.generic s.upper.model.trans s.upper.model.sep s.upper.base.order s.sub gen

theorem access (gen : Generic N (order N γ θ) (reverse (order N γ θ)) h) :
    Access M N (extension M (h ∩ order M γ δ)) (extension N h) (h ∩ order M γ δ) h γ := by
  have m := s.upper.base.zf gen
  have sub := s.upper.base.ground gen
  refine ⟨s.lower.model,s.upper.model,s.lower.base.prefixExtension (s.projected gen),
    s.upper.base.prefixExtension gen,s.sub,
    fun _ ha _ hx k => absolute_subsets s.lower.model s.upper.model s.inclusion ha hx k,?_,
    fun _ lt _ hf f => s.upper.old gen lt hf f,s.lower.row,
    m.intersection (s.upper.base.generic_mem gen) (sub (s.sub s.lower.internal))⟩
  intro A ha
  by_cases ne : A.Nonempty
  · obtain ⟨f,hf,k,c⟩ := s.upper.cover gen (rankIn_iff.mpr ⟨s.sub ha,s.small A ha⟩) ne
    exact ⟨_,sub s.upper.row,isOrdinal_toZFSet _,f,hf,isFunc_unique k,c⟩
  · exact ⟨_,sub s.upper.row,isOrdinal_toZFSet _,∅,m.empty,
      fun {_ _ _} e => (notMem_empty _ e).elim,fun x hx => (ne ⟨x,hx⟩).elim⟩

theorem data (gen : Generic N (order N γ θ) (reverse (order N γ θ)) h) :
    SetLift M N (order M γ δ) (reverse (order M γ δ)) (h ∩ order M γ δ) h j := by
  refine ⟨s.critical.elem,s.lower.base,?_,s.projected gen,?_,?_⟩
  · rw [s.maps,s.rel]
    exact s.upper.base
  · rw [s.maps,s.rel]
    exact gen
  · intro p hp
    rw [s.fixed (mem_inter.mp hp).2]
    exact (mem_inter.mp hp).1

theorem raised (gen : Generic N (order N γ θ) (reverse (order N γ θ)) h) :
    Rows.Level (extension M (h ∩ order M γ δ)) δ := by
  let g := h ∩ order M γ δ
  let V := extension M g
  let W := extension N h
  have d := s.data gen
  have a := s.access gen
  obtain ⟨l,el,com⟩ := d.lift
  have fixed (i : Ord) (lt : i < δ) : l i.toZFSet = i.toZFSet :=
    (d.ordinals com (s.lower.model.trans _ s.lower.height
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))).trans (s.critical.fixed _ lt)
  have c : Critical V W l δ :=
    ⟨a.first.model,a.second.model,el,a.first.ground s.lower.height,fixed,
      by rw [d.ordinals com s.lower.height]; exact s.critical.moved⟩
  have dc := a.reflect s.critical.elem s.graph el
    (fun _ le => fixed _ (le.trans_lt s.lower.below)) com
  refine ⟨s.lower.infinite.trans s.lower.below,c.cardinal,c.regular,?_⟩
  intro α lt
  have hm := s.lower.model.trans _ s.lower.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  rcases lt_or_ge α γ with hα|hα
  · exact dc.shorten a.first.model (a.first.ground s.lower.row) hα
  · have ne : α.toZFSet.Nonempty :=
      ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((Ordinal.omega0_pos.trans s.lower.infinite).trans_le hα)⟩
    obtain ⟨f,hf,q⟩ := s.lower.cover (s.projected gen)
      (rankIn_iff.mpr ⟨hm,(Ordinal.rank_toZFSet _).trans_lt lt⟩) ne
    exact dc.column a.first.model (a.first.ground s.lower.row) (a.first.ground hm) hf q
      (fun _ k => k)

end Step
end
end UniversalDet.Seed
