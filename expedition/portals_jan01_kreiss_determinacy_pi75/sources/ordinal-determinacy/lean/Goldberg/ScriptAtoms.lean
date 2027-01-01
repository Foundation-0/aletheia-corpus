import Goldberg.ScriptHome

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



theorem Desk.mark (d : Desk D U) (n x j a : α) :
    Boundary.Rel U (fun v => Construct.tag U (v n) (v x) (v j) ∅ (v a)) :=
  (Tm.const (α := α) d.home.empty).subst
    (P := fun v f => Construct.tag U (v n) (v x) (v j) f (v a))
    (d.codes marker_code (some n) (some x) (some j) none (some a))

theorem Desk.pieces [Fintype α] (d : Desk D U) (x n p a : α) :
    Boundary.Rel U (fun v => Pieces D U (v x) (v n) (v p) (v a)) := by
  have e := d.home.empty
  unfold Pieces
  repeat' first | apply d.codes code_eq | apply d.codes code_mem | apply d.mark | apply ht_ex d.transitive | apply d.op | modelStep

theorem Desk.prev (d : Desk D U) (h i p n a : α) :
    Boundary.Rel U (fun v => prior (v h) (v i) (v p) (v n) (v a)) := by
  unfold prior Prev
  repeat' first | apply ht_ex d.transitive | apply d.paired | modelStep
end
end VerificationMaster.Goldberg
