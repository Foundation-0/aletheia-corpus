import Goldberg.Assignment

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

theorem Origin.indicated (o : Origin φ M (Cantor D) z T I H) (m : ModelsZF D)
    (a : M ∈ D) (i : Fin 6) :
    ev (assignment D M (Cantor D) z T I H) (signet D i) =
      frame (Cantor D) z T I H (signet D i) i :=
  (o.assignment_value m a (signet_in (cantor_names m) i)).identical
    (signet_names m (o.frame_in (signet_in (cantor_names m) i)) i)

theorem Origin.global_reading (o : Origin φ M (Cantor D) z T I H) (m : ModelsZF D)
    (a : M ∈ D) :
    let G := assignment D M (Cantor D) z T I H
    G ∈ D ∧ ev G (alphabet D).base = Cantor D ∧
      Reading φ z (alphabet D) M (Cantor D) (ev G) := by
  let G := assignment D M (Cantor D) z T I H
  have s : ev G (alphabet D).base = Cantor D := o.indicated m a 0
  have u : ev G (alphabet D).top = T := o.indicated m a 2
  have r : ev G (alphabet D).extent = I := o.indicated m a 3
  have c : ev G (alphabet D).list = H := o.indicated m a 4
  have b := signet_in (cantor_names m)
  refine ⟨o.assignment_old m a,s,b 0,b 2,b 3,b 4,?_,?_,?_,?_,?_,?_⟩
  · rw [s,u,r,c]; exact o
  · rw [s]; exact mem_powers.mpr ⟨m.omega_mem,fun _ h => h⟩
  · rw [s]; exact fun _ i => (mem_powers.mp i).2
  · rw [s]; exact fun _ i => i
  · rw [s]; exact fun _ i => ⟨_,i,rfl⟩
  intro x i
  rw [contextOf,s,u,r,c]
  exact o.assignment_value m a i
end
end VerificationMaster.Goldberg
