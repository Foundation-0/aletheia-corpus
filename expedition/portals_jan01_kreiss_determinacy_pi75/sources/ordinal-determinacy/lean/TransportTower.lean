import SieveInventory
import TransportFormula

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

open Forcing Cutoffs Limit.Packing
variable {α β γ δ ν κ τ : Ord}
local notation "C" => CountableIn

theorem classTower (W : Z) : Sieve.E (Sieve.inside W) := by
  intro z d a
  have m := zf_iff.mp z
  have dc := (dc_iff m).mp d
  have ta := (ta_iff m).mp a
  obtain ⟨K,k,_,_,cof,r,_⟩ := Integration.tower m dc ta
  obtain ⟨p,c⟩ := Tower.formula
  let F := fun i X => Sieve.ordinal (Sieve.inside W) X ∧ Sieve.pureSat (Sieve.inside W) p [i,X]
  have e (i : Z) (hi : i ∈ W) (o : i.IsOrdinal) (X : Z) : F i X ↔ X = level W K i := by
    have t := (r i hi o).2
    exact ⟨fun h => (c W K m k i hi o X h.1.1).mp h.2,by
      rintro rfl
      exact ⟨ord_iff.mpr ⟨t.1,t.2.1⟩,(c W K m k i hi o _ t.1).mpr rfl⟩⟩
  refine ⟨p,?_,?_,?_,?_⟩
  · intro i u
    obtain ⟨hi,o⟩ := ord_iff.mp u
    exact ⟨_,(e i hi o _).mpr rfl,fun X h => (e i hi o X).mp h⟩
  · intro b u
    obtain ⟨hb,o⟩ := ord_iff.mp u
    obtain ⟨i,hi,oi,t⟩ := cof b hb o
    exact ⟨i,_,ord_iff.mpr ⟨hi,oi⟩,(e i hi oi _).mpr rfl,t⟩
  · intro i j X Y u t l g
    obtain ⟨hj,o⟩ := ord_iff.mp u
    have hi := m.trans _ hj t
    obtain rfl := (e i hi (o.mem t) X).mp l
    obtain rfl := (e j hj o Y).mp g
    obtain ⟨_,hy,_,_,_,v,h⟩ := r j hj o
    obtain ⟨_,hx,_,_,_,w,_⟩ := r i hi (o.mem t)
    obtain ⟨lt,p,_,no,_,_,ns,_⟩ := h i t
    exact ⟨lt,_,_,_,_,(quasi_iff m dc ta hx).mpr ⟨rfl,rfl⟩,(quasi_iff m dc ta hy).mpr ⟨rfl,rfl⟩,
      projects m hx v.measure p,fun b => no ((compare_iff m w.measure v.measure).mp b),
      fun b => ns ((split_iff m hx w.measure).mp b)⟩
  · intro b u
    obtain ⟨hb,o⟩ := ord_iff.mp u
    refine ⟨_,graph_rep (M := Sieve.inside W) (r b hb o).1,?_⟩
    intro i t v
    obtain ⟨l,rfl⟩ := pair_graphOn.mp (at_iff.mp v)
    have hi := m.trans _ hb l
    have hx := (r i hi (o.mem l)).2.1
    exact ⟨_,_,_,(e i hi (o.mem l) _).mpr rfl,(quasi_iff m dc ta hx).mpr ⟨rfl,rfl⟩,
      pair_iff.mpr rfl⟩


end
end SieveTransport
