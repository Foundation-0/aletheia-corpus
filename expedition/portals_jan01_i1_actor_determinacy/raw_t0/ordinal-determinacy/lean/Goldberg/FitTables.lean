import Goldberg.InternalList

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

open Search.Code.Listing
variable {τ : Form (Option (Fin n))} {mask : Fin n → Bool}

theorem batch_codes (m : ModelsZF D) (r : T ∈ D) (a : x ∈ Sample.tuples D T)
    (h : d ∈ CountableIn D (Cantor D)) :
    ∃ s ∈ Cantor D, ∃ t ∈ Cantor D, listValue D s = d ∧ batchOK D x s t := by
  have q := Sample.tuples_old m r
  obtain ⟨R,b,_,e⟩ := Pullback.coded m q (Sample.tests_small m).1 (Sample.test_pred m)
  obtain ⟨c,g⟩ := countable_parts h
  let u := d.sep fun z => pair x (ev (queryGraph D) z) ∈ R
  have f := query_old m
  have i := m.trans _ q a
  have l : u ∈ D := Rel.sep m c (by model)
  have k := subset_count m h l sep_subset (fun _ j => g (mem_sep.mp j).1)
  obtain ⟨_,y,o⟩ := list_onto m h
  obtain ⟨_,z,p⟩ := list_onto m k
  refine ⟨_,y,_,z,o,?_⟩
  rw [batchOK,o,p]
  intro w j
  exact ((mem_sep.trans (and_iff_right j)).trans ((e _ _).trans
    ((and_iff_right a).trans (and_iff_right (value (query_func m) (g j)))))).symm

theorem first_lists (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K)
    (a : x ∈ Sample.tuples D K) :
    ∃ L ∈ D, denseAt D (firstSup D K) K (queryGraph D) L x := by
  have m := lr.1.1
  have dc := Sample.dependent w lr
  have r := firstSup_below m dc ad t
  obtain ⟨_,p,v,b,T,i,o,name⟩ := names_in_level lr (m.trans _ (Sample.tuples_old m t.1) a)
  have h : InModel D v := fun j => m.trans _ (strata_old m (cantor_mem m) i o) (name.1 j)
  obtain ⟨mask,u,h',l⟩ := pin_arguments m h b
  obtain ⟨_,q⟩ := grid_exists m (firstSup_old m t.1) (firstSup_ord m dc ad t) (first_initial w lr ad t)
  obtain ⟨_,k,s⟩ := q.listing h' p mask
  refine ⟨_,k,?_⟩
  intro d e
  obtain ⟨_,c,_,g,y,z⟩ := batch_codes m t.1 a e
  obtain ⟨_,j,v',a',n'⟩ := copy_early w lr ad t r a h' h l i o name c g z
  obtain ⟨_,i',u',e'⟩ := s _ (m.trans _ (Sample.tuples_old m t.1) j) v' n'
  refine ⟨_,i',?_⟩
  rw [e']
  refine ⟨j,u',?_⟩
  intro z' w'
  rw [← y] at w'
  exact (a' _ w').trans (z _ w').symm

theorem first_fits (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    Sample.Fits D K (firstSup D K) :=
  dense_fits lr.1.1 ad (firstSup_old lr.1.1 t.1)
    (firstSup_ord lr.1.1 (Sample.dependent w lr) ad t) t.1 (query_old lr.1.1)
    (query_func lr.1.1) (fun _ => query_onto lr.1.1) (fun _ => first_lists w lr ad t)

end
end VerificationMaster.Goldberg
