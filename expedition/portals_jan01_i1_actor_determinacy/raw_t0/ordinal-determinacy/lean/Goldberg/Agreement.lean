import Goldberg.Envelope

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

theorem graph_on_eq {f g : Z → Z} (a : ∀ x ∈ A, f x = g x) : graphOn A f = graphOn A g := by
  unfold graphOn
  apply congrArg
  funext x
  rw [a _ x.prop]

theorem same_number (m : ModelsZF D) (dc : DC D) (d : K ∈ D) (k : K.IsOrdinal)
    (p : n ∈ omegaZ) (a : x ∈ sequences D K) (b : y ∈ sequences D K) (t : SameTo n x y) :
    number D K n x = number D K n y := by
  have r := lex_order m dc d k p
  rcases (r.ordinal.mem (r.value a)).mem_trichotomous (r.ordinal.mem (r.value b)) with h|h|h
  · obtain ⟨i,l,_,e⟩ := (lex_lt m dc d k p a b).mp h
    exact (mem_irrefl _ (show ev y i ∈ ev y i by rwa [t _ l] at e)).elim
  · exact h
  obtain ⟨i,l,_,e⟩ := (lex_lt m dc d k p b a).mp h
  exact (mem_irrefl _ (show ev y i ∈ ev y i by rwa [t _ l] at e)).elim

theorem same_mark (m : ModelsZF D) (dc : DC D) (d : K ∈ D) (k : K.IsOrdinal)
    (s : Dense D S) (p : Assign D A K H) (q : Assign D A K G)
    (u : ∀ a ∈ A, ∀ z ∈ Cantor D,
      SameTo (width D i) (ev H (pair a z)) (ev G (pair a z))) :
    mark D A K S H i x = mark D A K S G i x := by
  have t := width_nat D i
  have e : desk D A K H (width D i) (viewAt D S i) =
      desk D A K G (width D i) (viewAt D S i) := by
    apply graph_on_eq
    intro a b
    apply graph_on_eq
    intro z h
    have j := plug_mem m t (view_real s i) h
    exact same_number m dc d k t (p.2 _ b _ j) (q.2 _ b _ j) (u _ b _ j)
  rw [mark,mark,valueAt,valueAt,e]

end
end VerificationMaster.Goldberg
