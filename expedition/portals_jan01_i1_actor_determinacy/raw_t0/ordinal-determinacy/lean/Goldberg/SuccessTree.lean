import Goldberg.SampleMoves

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


theorem success_tree (m : ModelsZF D) (dc : DC D) (ad : AD D) :
    Positive D (Succeeds D φ (Cantor D)) := by
  obtain ⟨F,h,_⟩ := hereditary_truth m dc ad
  have p := (hc_trial m dc ad h (local_examine m dc φ)).1
  obtain ⟨T,t,_⟩ := theta_exists m
  obtain ⟨K,k,e⟩ := issued_positive m dc ad p
  obtain ⟨L,d,v,s⟩ := next_bound k t.1 t.2.1
  apply (e _ d v).iff
  intro z i
  constructor
  · exact fun a => (real_book m i).mp (examine_book d dc h.covers.1 a)
  intro a
  obtain ⟨_,_,_,q⟩ := (real_book m i).mpr a
  exact q.examine_issued d dc h.covers t s p

theorem success_tree_relative (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    Positive D (Succeeds D φ (Cantor D)) :=
  success_tree lr.1.1 (Sample.dependent w lr) ad
end
end VerificationMaster.Goldberg
