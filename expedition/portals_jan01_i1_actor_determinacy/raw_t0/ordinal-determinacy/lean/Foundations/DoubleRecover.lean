import Foundations.DoubleCover

/-! Reading the tower filter and the full collapse filter from the
joined filter, and identifying the resulting extension exactly. -/
namespace UniversalDet.Foundations.Double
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

namespace Ground
variable (d : Ground M κ)
include d

theorem read (gen : Gen M κ g) (f : Second M κ g F) (hx : x ∈ levy κ) :
    x ∈ ⋃₀ F ↔ ∃ r ∈ joined M κ g F, Covers M κ x r := by
  constructor
  · intro i
    obtain ⟨_,h,u⟩ := mem_sUnion.mp i
    obtain ⟨p,hp,τ,k,rfl⟩ := d.represent gen (f.cond _ h)
    obtain ⟨q,l,j,e⟩ := d.realize gen hp k hx u
    exact ⟨_,join_iff.mpr ⟨d.base.left j,l,h⟩,e⟩
  rintro ⟨r,j,l⟩
  obtain ⟨_,_,rfl⟩ := parts (join_sub j)
  obtain ⟨h,i,k⟩ := join_iff.mp j
  exact mem_sUnion.mpr ⟨_,k,(d.covers hx h).mp l _ gen i⟩

theorem first (gen : Gen M κ g) (f : Second M κ g F) :
    g = (space M κ).sep fun p => pair p zeroName ∈ joined M κ g F := by
  ext p
  constructor
  · intro i
    have l := gen.cond _ i
    refine mem_sep.mpr ⟨l,join_iff.mpr ⟨d.zero l,i,?_⟩⟩
    rw [zeroName,val_check (d.top.member gen)]
    exact (Partials.top (d.run gen)).member f
  exact fun i => (join_iff.mp (mem_sep.mp i).2).2.1

theorem full (gen : Gen M κ g) (f : Second M κ g F) : LevyGeneric M κ (⋃₀ F) :=
  Partials.full (d.run gen) d.count f

theorem inside (gen : Gen M κ g) (f : Second M κ g F) :
    joined M κ g F ∈ extension (extension M g) F := by
  have b := Partials.base (d.run gen)
  have i : M ⊆ extension (extension M g) F :=
    fun _ l => b.ground f (d.tower.ground gen l)
  exact join_mem (b.zf f) (i d.nodes_mem) (i d.cap)
    (b.ground f (d.tower.generic_mem gen)) (b.generic_mem f)

theorem minimal (gen : Gen M κ g) (f : Second M κ g F) (v : ModelsZF V)
    (i : M ⊆ V) (j : joined M κ g F ∈ V) : extension (extension M g) F ⊆ V := by
  have h : g ∈ V := by
    have c : Expressible (fun _ (u : Option (Fin 2) → Z) =>
        pair (u none) (u (some 0)) ∈ u (some 1)) := by firstOrder
    have y := c.sep v (i d.tower.order.conditions) ![zeroName,joined M κ g F] (by
      intro a; fin_cases a; exact i (Preserve.low d.init); exact j)
    exact (d.first gen f).symm ▸ y
  apply Partials.both (d.run gen) d.count f v (extension_inside v i h)
  have l : ⋃₀ F = readSubset (levy κ) (table M κ) (joined M κ g F) := by
    ext x
    rw [readSubset,mem_sep]
    exact ⟨fun u => ⟨(d.full gen f).cond _ u,(d.read gen f ((d.full gen f).cond _ u)).mp u⟩,
      fun u => (d.read gen f u.1).mpr u.2⟩
  rw [l]
  exact read_mem v (i d.collapse.order.conditions) (i d.table_mem) j

theorem equal (gen : Gen M κ g) (f : Second M κ g F) :
    extension M (joined M κ g F) = extension (extension M g) F := by
  have b := Partials.base (d.run gen)
  have t := d.generic gen f
  exact ZFSet.ext fun _ => ⟨fun l => extension_inside (b.zf f)
      (fun _ h => b.ground f (d.tower.ground gen h)) (d.inside gen f) l,
    fun l => d.minimal gen f (d.base.zf t) (d.base.ground t) (d.base.generic_mem t) l⟩

end Ground
end
end UniversalDet.Foundations.Double
