import Foundations.ResidualTransfer

/-! Decode a reflected answer in the initially given quotient.
Membership of a covered collapse condition follows from compatibility
with every member of the collapse filter. -/
namespace UniversalDet.Foundations.Residual
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion
variable {τ σ ν u v : Z}
open Double
variable {s : Z}

theorem covers_in (d : Ground M κ) (h : LevyGeneric M κ H)
    (hr : r ∈ Double.quotient M κ H) (hx : x ∈ levy κ) (k : Covers M κ x r) : x ∈ H := by
  have c : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∀ z ∈ v (some 0), z ∈ v none) := by firstOrder
  have m := d.collapse.order.conditions
  have y := c.sep d.model.1 m (fun _ => x) (fun _ => d.collapse.point hx)
  obtain ⟨_,a,b⟩ := revMeet d.model.1 m h y sep_subset (by
    intro u hu
    obtain ⟨t,j,l,o⟩ := (mem_sep.mp hr).2 _ hu
    obtain ⟨p,τ,rfl⟩ := Double.parts j
    obtain ⟨_,z,i⟩ := d.tower.through d.count (Double.node.mp j).1
    have f := (Double.node.mp j).2.2 _ z i
    obtain ⟨_,α,v,t⟩ := Partials.inside.mp f
    have e := (d.covers hx j).mp (d.monotone hx l k) _ z i
    have q := (d.covers (h.cond _ hu) j).mp o _ z i
    obtain ⟨_,w,b,s⟩ := together t e q
    exact ⟨_,mem_sep.mpr ⟨levy_mono v.le (t.cond _ w),fun _ r => b r⟩,s⟩)
  exact up h a hx (fun _ z => (mem_sep.mp b).2 _ z)

def tables (M : Z) (κ : Ord) := (prod (nodes M κ) (levy κ)).powerset ∩ M

theorem tables_mem (d : Ground M κ) : tables M κ ∈ M :=
  d.model.1.power _ (d.model.1.product d.nodes_mem d.collapse.order.conditions)

theorem named (d : Ground M κ) (h : LevyGeneric M κ H) (hd : D ∈ residualOpens M κ H) :
    ∃ T ∈ tables M κ, Names (nodes M κ) T H D := by
  obtain ⟨U,u,n,_⟩ := positive_table d.collapse h (openSets_iff.mp hd).1 d.nodes_mem
  have i := d.model.1.product d.nodes_mem d.collapse.order.conditions
  refine ⟨_,mem_inter.mpr ⟨mem_powerset.mpr (fun _ z => (mem_inter.mp z).2),
    d.model.1.intersection u i⟩,?_⟩
  intro t a
  rw [n _ a]
  exact ⟨fun ⟨_,b,c⟩ => ⟨_,b,mem_inter.mpr ⟨c,pair_mem_prod.mpr ⟨a,h.cond _ b⟩⟩⟩,
    fun ⟨_,b,c⟩ => ⟨_,b,(mem_inter.mp c).1⟩⟩

def Witness (M : Z) (κ : Ord) (T r t : Z) :=
  t ∈ nodes M κ ∧ ∃ x ∈ levy κ, pair t x ∈ T ∧ relates (steps M κ) r t ∧ Covers M κ x r

theorem lookup (d : Ground M κ) (h : LevyGeneric M κ H) (hd : D ∈ residualOpens M κ H)
    (n : Names (nodes M κ) T H D) (l : relates (relation M κ H) q r)
    (o : r ∈ Double.lift M κ T) (e : ∀ r ∈ answers M κ T, r ∈ S → ∃ t ∈ S, Witness M κ T r t)
    (s : r ∈ S) : ∃ t ∈ S, t ∈ D ∧ relates (relation M κ H) q t := by
  have b := d.residual_base h
  have a := b.right l
  have k := (mem_sep.mp o).2.resolve_right (fun u => u (d.below h a hd n))
  obtain ⟨_,i,j,_,x,v,w,y⟩ := e _ k s
  have t := d.upward a w
  exact ⟨_,i,(n _ j).mpr ⟨_,covers_in d h a x y,v⟩,
    b.chain l (relates_star (d.raw h) (Successor.imposed.mpr ⟨w,a,t⟩))⟩

end
end UniversalDet.Foundations.Residual
