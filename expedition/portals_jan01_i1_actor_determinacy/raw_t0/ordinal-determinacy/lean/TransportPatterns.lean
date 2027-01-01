import SieveInventory
import TransportBare

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

open Forcing Cutoffs Limit.Packing
variable {α β γ δ ν κ τ : Ord}
local notation "C" => CountableIn

open Expanded MitchellChoice MitchellChoice.Descent Iteration
variable {D K : Z} {Ω : Cardinal.{0}}

theorem regular (h : Sieve.regular (Sieve.inside W) κ.toZFSet) : RegularBound W κ := by
  intro α l F hf g
  obtain ⟨b,t,k⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) F (maps_iff.mpr ⟨hf,g⟩)
  obtain ⟨β,n,rfl⟩ := Ordinal.mem_toZFSet_iff.mp t
  exact ⟨β,n,fun _ _ _ p => (isOrdinal_toZFSet _).isTransitive _ (k _ _ (at_iff.mpr p))⟩

theorem defines (h : Sieve.definable (Sieve.inside W) (Sieve.inside D) F) :
    Named.Defines D W F := by
  obtain ⟨a,d,hw,_,p,e⟩ := h
  exact ⟨hw,_,translate p (up (List.finRange a.length)),a.get,((enum_params a _).mp d),
    fun x h => (out1 p a x).trans (e x h)⟩

theorem uniform_iff (m : ModelsZF W) :
    Sieve.uniform (Sieve.inside W) I U ↔ Named.Uniform W I U := by
  constructor
  · rintro ⟨h,s⟩
    have u := (ultra_iff m).mp h
    exact ⟨u.internal,⟨u.subsets,u.unit,u.proper,u.upward,u.inter,u.decides⟩,
      fun X x => size_iff.mp (reverse_bij m (m.trans _ u.internal x)
        (m.trans _ u.internal u.unit) (size_iff.mp (s X x)))⟩
  · rintro ⟨hu,u,s⟩
    exact ⟨(ultra_iff m).mpr ⟨hu,u.onAlgebra,u.unit,u.proper,u.upward,u.inter,u.decides⟩,
      fun X x => reverse_bij m (m.trans _ hu u.unit) (m.trans _ hu x) (s X x)⟩

theorem verdict_iff (f : IsFunc I (powers W I) A) (b : B ∈ powers W I) :
    Sieve.pattern A U B ↔ Verdict I A U B := by
  constructor
  · intro h i _
    exact (h i).trans ⟨fun ⟨x,t,p⟩ => ⟨x,p,at_iff.mp t⟩,fun ⟨x,p,t⟩ => ⟨x,at_iff.mpr t,p⟩⟩
  · intro v i
    exact ⟨fun h => by
      obtain ⟨x,p,t⟩ := (v i ((mem_powers.mp b).2 h)).mp h
      exact ⟨x,at_iff.mpr t,p⟩,
      fun ⟨x,t,p⟩ => (v i (pair_mem_prod.mp (f.1 (at_iff.mp t))).1).mpr ⟨x,p,at_iff.mp t⟩⟩

theorem patterns {a : Actual D W G} (h : Outside a) :
    Sieve.patterns (Sieve.inside W) (Sieve.inside D) := by
  intro I c r
  obtain ⟨κ,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp (ord_iff.mp c.1.1).2
  have m := a.zfc.1
  obtain ⟨big,k⟩ := (unct_iff m).mp c
  obtain ⟨_,_,_,_,_,A,ha,f,_,_,all,_⟩ := h.families κ k big (regular r)
  refine ⟨_,A,power_iff.mpr ⟨m.power _ k.1,rfl⟩,maps_iff.mpr ⟨ha,f⟩,?_⟩
  intro B d b u
  obtain ⟨_,s,hs,g,_,v⟩ := all.1.2.1 B b (defines d) (fun U p => (uniform_iff m).mp (u U p))
  exact ⟨s,maps_iff.mpr ⟨hs,g⟩,fun z U p =>
    (verdict_iff f (pair_mem_prod.mp (g.1 (at_iff.mp p))).1).mpr (v z U (at_iff.mp p))⟩


end
end SieveTransport
