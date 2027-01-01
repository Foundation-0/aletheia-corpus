import Goldberg.ScriptAtoms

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

variable [Fintype α]

theorem Desk.recipe (d : Desk D U) (x h i p n a : α) :
    Boundary.Rel U (fun v => Recipe D U (v x) (v h) (v i) (v p) (v n) (v a)) := by
  have e := d.home.empty
  have w := d.omega
  unfold Recipe Succ
  repeat' first | apply d.pieces | apply d.codes code_neg | apply d.codes code_both | apply d.codes code_some | apply d.prev | apply Rel.ex | apply ht_ex d.transitive | apply ht_all d.transitive | apply d.op | modelStep

theorem Desk.proves (d : Desk D U) (x p n a : α) :
    Boundary.Rel U (fun v => Proved D U (v x) (v p) (v n) (v a)) := by
  have w := d.omega
  unfold Proved CorrectScript
  repeat' first | apply d.recipe | apply Rel.all | apply ht_all d.transitive | apply d.paired | modelStep
end
end VerificationMaster.Goldberg
