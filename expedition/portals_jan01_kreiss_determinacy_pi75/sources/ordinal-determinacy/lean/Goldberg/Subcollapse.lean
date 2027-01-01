import Goldberg.InternalNames

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

def OntoPart (M H : Z) (f : Z → Z) :=
  ∀ x, x ∈ H ↔ ∃ y ∈ M, f y = x

theorem subcollapse (m : ModelsZF D) (a : H ∈ D) (k : Hull H M) :
    ∃ N ∈ D, ∃ F ∈ D, Passage N M (ev F) ∧ OntoPart N H (ev F) := by
  obtain ⟨R,r,_,t⟩ := Pullback.coded m a a (p := fun x y => y ∈ x) (by model)
  have c := collapse_of_bottom m a r
    (bottom_of_rank (f := id) (fun _ _ _ _ e => ((t _ _).mp e).2.2))
  have g : graphOn H id ∈ D := graph_mem m a (q := id) (Tm.var ())
  have u : Gloss D H R H M (graphOn H id) := by
    refine ⟨c,k,?_,?_⟩
    · intro x
      constructor
      · exact fun h => ⟨_,h,ev_graph h⟩
      rintro ⟨_,b,rfl⟩
      rw [ev_graph b]; exact b
    intro x i y j
    rw [ev_graph i,ev_graph j,t]
    exact ⟨fun p => p.2.2,fun p => ⟨i,j,p⟩⟩
  obtain ⟨F,f,p,e,v⟩ := u.bridge m a g
  refine ⟨_,c.target,_,f,p,fun x => ⟨v _,?_⟩⟩
  rintro ⟨_,b,rfl⟩
  obtain ⟨_,j,rfl⟩ := (c.range _).mp b
  rw [e _ j,ev_graph j]
  exact j


end
end VerificationMaster.Goldberg
