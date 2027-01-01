import Foundations.ResidualBlocks

/-! All dense traces below a fixed height form an internally countable
list in the tower extension, regardless of the size of the family. -/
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

def traces (M : Z) (κ : Ord) (F S : Z) := (S.powerset ∩ M).sep fun Y =>
  ∃ D ∈ family M κ F S, D ∈ Double.requests M κ ∧ Restricts S D Y

theorem traces_iff (d : Ground M κ) (hs : S ∈ M) :
    Y ∈ traces M κ F S ↔ ∃ D ∈ family M κ F S, D ∈ Double.requests M κ ∧ Y = D ∩ S := by
  constructor
  · intro h
    obtain ⟨_,a,b,e⟩ := (mem_sep.mp h).2
    exact ⟨_,a,b,e.unique Tower.trace⟩
  rintro ⟨_,a,b,rfl⟩
  exact mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ h => (mem_inter.mp h).2),
    d.model.1.intersection (openSets_iff.mp b).1 hs⟩,_,a,b,Tower.trace⟩

theorem traces_small (d : Ground M κ) (f : Selector M κ F) (hs : S ∈ rankIn M κ) :
    traces M κ F S ∈ rankIn M κ := by
  have k := Magidor.cut d.model.1 d.card
  have h := Preserve.low hs
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ D ∈ v (some 0), D ∈ v (some 1) ∧ Restricts (v (some 2)) D (v none)) := by
    unfold Restricts
    firstOrder
  have t : traces M κ F S ∈ M := c.sep d.model.1 (d.model.1.power _ h)
    ![family M κ F S,Double.requests M κ,S]
    (by intro j; fin_cases j; exact family_mem d f h; exact d.requests_mem; exact h)
  apply Cross.subset_in (k.power _ hs) t
  intro Y y
  have i := mem_inter.mp (mem_sep.mp y).1
  exact mem_inter.mpr ⟨i.1,Cross.subset_in hs i.2 (mem_powerset.mp i.1)⟩

def Presents (g K Y G : Z) := ∃ p ∈ g, ∃ τ ∈ K, pair p τ ∈ Y ∧ G = val g τ

namespace Session
variable (w : Session M κ β F g)
include w

theorem dense (h : G ∈ block M κ (rankIn M β) g) (hd : Y ∈ traces M κ F (rankIn M β)) :
    ∃ J ∈ block M κ (rankIn M β) g, G ⊆ J ∧ Presents g (rankIn M κ) Y J := by
  obtain ⟨D,i,j,rfl⟩ := (traces_iff w.ground (Preserve.low w.cut.1)).mp hd
  unfold block Double.induced at h
  obtain ⟨_,p,a,τ,_,l,rfl⟩ := mem_sep.mp h
  obtain ⟨r,s⟩ := mem_inter.mp l
  obtain ⟨b,c⟩ := openSets_iff.mp (w.ground.project r j)
  obtain ⟨_,u,v⟩ := w.gen.meet _ b c
  obtain ⟨_,e,f,k⟩ := solution w.gen a u v
  obtain ⟨_,x,_,y,z,q,t⟩ := w.produce r s i ⟨_,u,_,e,_,f,rfl,k⟩
  exact ⟨_,q,t,_,x,_,y,z,rfl⟩

theorem realize_column (h : G ∈ block M κ (rankIn M β) g) (hx : x ∈ levy β)
    (j : J ∈ Body M κ g) (l : G ⊆ J) (e : x ∈ J) :
    ∃ H ∈ block M κ (rankIn M β) g, G ⊆ H ∧ x ∈ H := by
  have d := w.ground
  have y := levy_mono w.low.le hx
  unfold block Double.induced at h
  obtain ⟨_,p,a,τ,_,m,rfl⟩ := mem_sep.mp h
  obtain ⟨r,s⟩ := mem_inter.mp m
  obtain ⟨_,b,σ,t,rfl⟩ := d.represent w.gen j
  obtain ⟨_,c,u,_⟩ := d.extend w.gen a r b t l
  obtain ⟨_,k,z,o⟩ := d.realize w.gen c (d.base.left u) y e
  obtain ⟨_,f,_,_,q,i,n⟩ := w.produce r s (w.columns _ hx)
    ⟨_,k,_,(Double.node.mp t).2.1,_,mem_sep.mpr ⟨d.base.left z,o⟩,rfl,d.base.chain z u⟩
  obtain ⟨v,x⟩ := mem_sep.mp (mem_inter.mp q).1
  exact ⟨_,i,n,(d.covers y v).mp x _ w.gen f⟩

theorem hit (h : G ∈ block M κ (rankIn M β) g) (hd : D ∈ Partials.needs M β) :
    ∃ H ∈ block M κ (rankIn M β) g, G ⊆ H ∧ ∃ x ∈ H, x ∈ D := by
  obtain ⟨α,l,t⟩ := short w.ground w.limit h
  have i : G ∈ Body M κ g := by unfold block Double.induced at h; exact (mem_sep.mp h).1
  obtain ⟨_,k,_,j,s,e⟩ := Partials.hit (w.ground.run w.gen) w.ground.count l w.low.le
    w.limit w.high t (Partials.inside.mp i).1 hd
  obtain ⟨_,u,b,r⟩ := w.realize_column h ((openSets_iff.mp hd).2.1 _ k) j s e
  exact ⟨_,u,b,_,r,k⟩

end Session
end
end UniversalDet.Foundations.Residual
