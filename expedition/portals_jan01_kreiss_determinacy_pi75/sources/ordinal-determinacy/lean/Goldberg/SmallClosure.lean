import Goldberg.SmallCover

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}
variable {key : TruthKey}

theorem hc_closed (m : ModelsZF D) (dc : DC D)
    (a : A ∈ CountableIn D (hereditary D)) : A ∈ hereditary D := by
  obtain ⟨B,b,t,v⟩ := hc_container m dc a
  have z : hereditary D ∈ D := objects_old m m.omega_mem
  have h := (countable_parts a).1
  have l := adjoin_countable m (m.adjoin h z)
    (small_mono b (fun _ e => mem_insert_iff.mpr (.inr e))) (mem_insert _ _)
  have k : (insert A B).IsTransitive := by
    intro x i y j
    apply mem_insert_of_mem
    rcases mem_insert_iff.mp i with rfl|u
    · exact v j
    exact t _ u j
  have e : A ∈ insert A B := mem_insert _ _
  exact (hereditary_image m).mpr ⟨_,(countable_parts l).1,k,count_image l ⟨_,e⟩,e⟩

theorem hc_iff (m : ModelsZF D) (dc : DC D) :
    A ∈ hereditary D ↔ A ∈ CountableIn D (hereditary D) := by
  refine ⟨?_,hc_closed m dc⟩
  intro e
  obtain ⟨B,b,t,v,i⟩ := (hereditary_image m).mp e
  exact subset_count m (count_onto m b v (fun _ j => j)) (m.trans _ b i)
    (t _ i) (objects_trans m m.omega_mem _ e)

theorem hc_pairSet (m : ModelsZF D) (dc : DC D) (a : x ∈ hereditary D)
    (b : y ∈ hereditary D) : ({x,y} : Z) ∈ hereditary D := by
  have z : hereditary D ∈ D := objects_old m m.omega_mem
  exact hc_closed m dc (adjoin_countable m z (adjoin_countable m z (empty_small m) b) a)

theorem hc_sing (m : ModelsZF D) (dc : DC D) (a : x ∈ hereditary D) :
    ({x} : Z) ∈ hereditary D :=
  hc_closed m dc (adjoin_countable m (objects_old m m.omega_mem) (empty_small m) a)

theorem hc_pair (m : ModelsZF D) (dc : DC D) (a : x ∈ hereditary D)
    (b : y ∈ hereditary D) : pair x y ∈ hereditary D :=
  hc_pairSet m dc (hc_sing m dc a) (hc_pairSet m dc a b)

theorem hc_square (m : ModelsZF D) (dc : DC D) (a : X ∈ hereditary D) :
    prod X X ∈ hereditary D := by
  have t := objects_trans m m.omega_mem
  apply hc_closed m dc
  apply square_small m ((hc_iff m dc).mp a)
  intro _ e
  obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp e
  exact hc_pair m dc (t _ a i) (t _ a j)

theorem hc_subset (m : ModelsZF D) (dc : DC D) (a : X ∈ hereditary D)
    (b : Y ∈ D) (s : Y ⊆ X) : Y ∈ hereditary D :=
  hc_closed m dc (subset_count m ((hc_iff m dc).mp a) b s
    (fun _ e => objects_trans m m.omega_mem _ a (s e)))

end
end VerificationMaster.Goldberg
