import Comparison.CountableDevice
import Comparison.Operations

/-! The countable-history consequence of TA in §3, including AD.
This lemma is not a premise of the proof that Cut loses. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}


namespace Ordinary
variable {seat : Seat}

theorem same_side (m : ModelsZF D) (dc : DC D) (hx : X ∈ CountableIn D X)
    (ne : X.Nonempty) (win : Weak.Can D X A seat) : Companion.Wins D X A seat := by
  obtain ⟨w,h⟩ := win
  have a := (countable_parts hx).1
  obtain ⟨Y,_,H,hh,⟨s,av⟩,l⟩ := Prepare.some_hull m dc
    (Prepare.both m dc (Prepare.referee m dc a w) (Prepare.seed a hx))
  have eq : H ∩ X = X := by
    ext x; exact mem_inter.trans (and_iff_right_of_imp (fun z => l z))
  rw [eq] at av
  let B := H ∩ w.state
  have b := (countable_parts (trace_small m w.states hh)).1
  obtain ⟨t,te,p⟩ := narrow b (fun _ k => (mem_inter.mp k).2) s av h
  have sub : prod B X ⊆ prod H H := by
    intro z e
    obtain ⟨_,r,_,v,rfl⟩ := mem_prod.mp e
    exact pair_mem_prod.mpr ⟨(mem_inter.mp r).1,l v⟩
  have k := square_small m hh (Y := prod H H) (fun _ h => h)
  have small := subset_count m k (m.product b a) sub (Y := prod B X) (fun _ h => h)
  obtain ⟨x,u⟩ := ne
  obtain ⟨F,hf,e⟩ := (mem_sep.mp small).2.resolve_left
    (fun j => j ⟨_,pair_mem_prod.mpr ⟨s,u⟩,rfl⟩)
  have g : Onto omegaZ (prod t.state X) F := by rw [te]; exact e
  obtain ⟨d⟩ := device m a hf t g
  exact d.wins m (fun _ e => e) (fun _ _ _ e => e) a p

theorem determined (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ CountableIn D X) (ne : X.Nonempty) (ha : IsPayoff D X A) :
    Companion.Wins D X A .first ∨ Companion.Wins D X A .second :=
  (ta X (countable_parts hx).1 ne A ha).imp (same_side m dc hx ne) (same_side m dc hx ne)

theorem AD (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    ∀ A, IsPayoff D omegaZ A →
      Companion.Wins D omegaZ A .first ∨ Companion.Wins D omegaZ A .second :=
  fun _ h => determined m dc ta (omega_small m (fun _ z => z)) ⟨_,natZ_in_omega 0⟩ h
end Ordinary

end
end UniversalDet.TA
