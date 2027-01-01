import Goldberg.RuleSpace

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


def prepared (U w : Z) := hasHome U ∧ allRules U w ∧ allExtractions U

theorem prepared_code (w : α) : Expressible (fun U v => prepared U (v w)) :=
  Expressible.conj hasHome_code (Expressible.conj (allRules_code _) allExtractions_code)

theorem prepared_zf (m : ModelsZF D) : prepared D omegaZ :=
  ⟨hasHome_zf m,allRules_zf m,allExtractions_zf m⟩

structure Window (D U : Z) : Prop where
  model : ModelsZF D
  trans : U.IsTransitive
  old : U ⊆ D
  omega : omegaZ ∈ U
  ready : prepared U omegaZ

theorem window_self (m : ModelsZF D) : Window D D :=
  ⟨m,m.trans,fun _ i => i,m.omega_mem,prepared_zf m⟩

theorem Window.home (d : Window D U) : TableHome U :=
  d.ready.1.home d.trans d.omega

theorem Window.up (d : Window D U) (a : X ∈ U) : Carry U D X :=
  d.home.ascend d.trans d.old a

theorem Window.descend (d : Window D U) (x : X ∈ U)
    {R : Simulation.Rule} (c : allRows (Simulation.op R) U omegaZ)
    (b : j ∈ U) (f : k ∈ U) (a : A ∈ D) (l : Simulation.op R D (natZ n) X j k A) :
    A ∈ U ∧ Simulation.op R U (natZ n) X j k A := by
  obtain ⟨B,g,u⟩ := c _ (natZ_in_omega n) _ x _ b _ f
  have q := ((d.up x) _ _ g _ u).2
  have e : B = A := by
    ext p
    exact ⟨fun i => (l _ (d.model.trans _ (d.old g) i)).mpr
      ((q _ (d.model.trans _ (d.old g) i)).mp i),
      fun i => (q _ (d.model.trans _ a i)).mpr ((l _ (d.model.trans _ a i)).mp i)⟩
  exact e ▸ (show B ∈ U ∧ Simulation.op R U (natZ n) X j k B from ⟨g,u⟩)

theorem Window.down0 (d : Window D U) (x : X ∈ U) (b : j ∈ U) (f : k ∈ U) (a : A ∈ D)
    (l : eqOp D (natZ n) X j k A) : A ∈ U ∧ eqOp U (natZ n) X j k A :=
  d.descend x (R := fun X i j p => Match X i j p Eq) d.ready.2.1.1 b f a l

theorem Window.down1 (d : Window D U) (x : X ∈ U) (b : j ∈ U) (f : k ∈ U) (a : A ∈ D)
    (l : memOp D (natZ n) X j k A) : A ∈ U ∧ memOp U (natZ n) X j k A :=
  d.descend x (R := fun X i j p => Match X i j p (· ∈ ·)) d.ready.2.1.2.1 b f a l

theorem Window.down2 (d : Window D U) (x : X ∈ U) (b : j ∈ U) (f : k ∈ U) (a : A ∈ D)
    (l : Construct.tag D (natZ n) X j k A) : A ∈ U ∧ Construct.tag U (natZ n) X j k A :=
  d.descend x (R := fun X j F p => ∃ x ∈ X, pair j x ∈ p ∧ x ∈ F) d.ready.2.1.2.2.1 b f a l

theorem Window.down3 (d : Window D U) (x : X ∈ U) (b : j ∈ U) (f : k ∈ U) (a : A ∈ D)
    (l : negOp D (natZ n) X j k A) : A ∈ U ∧ negOp U (natZ n) X j k A :=
  d.descend x (R := fun _ B _ p => p ∉ B) d.ready.2.1.2.2.2.1 b f a l

theorem Window.down4 (d : Window D U) (x : X ∈ U) (b : j ∈ U) (f : k ∈ U) (a : A ∈ D)
    (l : bothOp D (natZ n) X j k A) : A ∈ U ∧ bothOp U (natZ n) X j k A :=
  d.descend x (R := fun _ B C p => p ∈ B ∧ p ∈ C) d.ready.2.1.2.2.2.2.1 b f a l

theorem Window.down5 (d : Window D U) (x : X ∈ U) (b : j ∈ U) (f : k ∈ U) (a : A ∈ D)
    (l : someOp D (natZ n) X j k A) : A ∈ U ∧ someOp U (natZ n) X j k A :=
  d.descend x (R := fun _ B _ p => ∃ q ∈ B, ∀ z ∈ p, z ∈ q) d.ready.2.1.2.2.2.2.2 b f a l

end
end VerificationMaster.Goldberg
