import UniversalDet.SeedPermit
import UniversalDet.LimitLift

/-! The supply used in the successor construction, independent of
any proposed iteration. The auxiliary prefix family below has empty
carrier throughout. It contributes no chain-condition assumption. -/
namespace UniversalDet.Seed
open ZFSet Iteration Limit
noncomputable section
variable {D M N P : Z} {δ θ : Ord} {j : Z → Z}

structure Link (D M N : Z) (δ θ : Ord) (j : Z → Z) : Prop where
  outer : ModelsZF D
  left : M ∈ D
  right : N ∈ D
  leftCut : Elementary (fun _ => False) M D id
  rightCut : Elementary (fun _ => False) N D id
  critical : Critical M N j δ
  height : j δ.toZFSet = θ.toZFSet
  small : ∀ x ∈ M, x.rank < θ
  graph : graphOn M j ∈ D

def Supply (D : Z) := ∀ b : Ord, b.toZFSet ∈ D →
  ∃ δ > b, ∃ M N θ j, Link D M N δ θ j

namespace Link
variable (a : Link D M N δ θ j)
include a

theorem low (hp : P ∈ D) (lt : P.rank < δ) : P ∈ M := by
  have e := map_rankIn a.leftCut a.critical.source a.outer.trans a.critical.high
  simp only [id_eq,Ordinal.rank_toZFSet] at e
  have h := rankIn_iff.mpr ⟨hp,lt⟩
  rw [← e] at h
  exact (rankIn_iff.mp h).1

theorem high : θ.toZFSet ∈ N := a.height ▸ a.critical.elem.maps a.critical.high

theorem nested : M ⊆ N := by
  have e := map_rankIn a.rightCut a.critical.target a.outer.trans a.high
  simp only [id_eq,Ordinal.rank_toZFSet] at e
  intro x hx
  have h := rankIn_iff.mpr ⟨a.outer.trans _ a.left hx,a.small _ hx⟩
  rw [← e] at h
  exact (rankIn_iff.mp h).1

theorem prepared : Prepared M N δ θ j := by
  have i : Elementary (fun _ => False) M N id :=
    ⟨fun _ h => a.nested h,fun n p v hv => (a.leftCut.2 n p v hv).trans
      (a.rightCut.2 n p v (fun k => a.nested (hv k))).symm⟩
  refine ⟨a.critical,i,a.height,a.small,?_⟩
  intro A ha
  have hg := a.outer.restrictGraph a.graph (a.outer.trans _ a.left ha)
    (a.critical.source.trans _ ha)
  apply absolute_subsets a.critical.target a.outer a.rightCut
    (a.critical.target.product (a.nested ha) (a.critical.elem.maps ha)) hg
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hp
  exact pair_mem_prod.mpr
    ⟨hx,(a.critical.elem.mem (a.critical.source.trans _ ha hx) ha).mp hx⟩

end Link

variable {Ω : Cardinal.{0}} {E : Ord → Z} {a : Ord} {φ : Rule}
  {A : ℕ → Ord → Z} {F : Ord → Ord} {U : Z → Prop} {i η ζ : Ord}

theorem of_map (h : GroundMap Ω E a A F U δ i η ζ j) (d : Stage Ω (E a)) :
    Link (E a) (rankIn (E a) i) (rankIn (E a) (up j i)) δ (up j δ) j := by
  have m := d.model
  have left := m.rank_mem (d.ords _ h.cut.upper)
  have right := m.rank_mem (d.ords _ h.target.upper)
  have lc := h.cut.reflect a le_rfl
  have rc := h.target.reflect a le_rfl
  obtain ⟨_,tag⟩ := h.tagged
  have big := tag.big.trans h.critical
  have high := h.padded.trans h.jump
  have height := tagged_ord tag tag.src
  have lt : i < up j i := by
    have k := (tag.elem.mem (tag.ordinal tag.src) (tag.ordinal h.padded)).mp
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr h.critical)
    rw [height,tagged_ord tag h.padded,Ordinal.toZFSet_mem_toZFSet_iff] at k
    exact high.trans k
  have source := Down.model lc (rankIn_trans m.trans _) m
    (rankIn_iff.mpr ⟨m.omega_mem,(Ordinal.rank_toZFSet _).trans_lt big⟩)
  have target := Down.model rc (rankIn_trans m.trans _) m
    (rankIn_iff.mpr ⟨m.omega_mem,(Ordinal.rank_toZFSet _).trans_lt (big.trans lt)⟩)
  have hd := rankIn_iff.mpr ⟨d.ords _ h.source.upper,(Ordinal.rank_toZFSet _).trans_lt h.critical⟩
  exact ⟨m,left,right,lc,rc,⟨source,target,h.elementary,hd,tag.jump.1,by
    rw [height]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (h.critical.trans high)⟩,
    height,fun _ hx => (rankIn_iff.mp hx).2.trans high,h.rank_graph d⟩

def aux (D : Z) (n : ℕ) (i : Ord) := if n = 2 then rankIn D i else ∅

theorem supply (v : Vopenka Ω) (r : Limit.Ready Ω E a) (ha : a < Ω.ord)
    (b : Build E φ a) (start : E 0 = vonNeumann Ω.ord) : Supply (E a) := by
  have d := r.stage a le_rfl
  let F : Ord → Ord := fun i => i
  let P : Z → Prop := fun _ => False
  have pre : Prefix Ω (aux (E a)) (Direct (E a)) := by
    have empty := d.small d.model.empty
    refine ⟨fun _ _ => empty,fun _ _ => empty,?_,?_,?_⟩
    · exact fun _ _ _ _ h => (notMem_empty _ h).elim
    · exact fun _ _ _ h => (notMem_empty _ h).elim
    · exact fun _ _ _ _ _ _ _ h => (notMem_empty _ h).elim
  intro t ht
  obtain ⟨δ,hδ,h⟩ := choose_cut v r ha pre P (F := F) (fun _ k => k) ((d.same _).mpr ht)
  obtain ⟨i,lt,k⟩ := choose_cut v r ha pre P (F := F) (fun _ k => k) h.1.upper
  obtain ⟨η,_,ζ,q,l⟩ := h.maps r b start pre (fun _ _ => rfl) k.1 lt k.1.upper
  exact ⟨δ,hδ,_,_,_,q,of_map l d⟩

end
end UniversalDet.Seed
