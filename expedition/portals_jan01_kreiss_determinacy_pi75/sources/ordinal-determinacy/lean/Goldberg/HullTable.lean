import Goldberg.NameCondensation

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

theorem hull_table (m : ModelsZF D) (h : Hull H Y) (r : Y ∈ D)
    (a : Support.arena D X ∅ ⊆ Y)
    (w : omegaZ ⊆ H) (x : X ∈ H)
    (u : i ∈ H) (v : j ∈ H) (b : B ∈ D) (c : OrdinalDefinition.Code U₀)
    {P : Z → Prop} (p : ∀ W Z', U₀ W (natZ n) X i j Z' ↔ Table W (natZ n) X Z' P)
    (l : U₀ D (natZ n) X i j B) : B ∈ H := by
  have e := (p _ _).mp l
  have y := m.trans _ r (h.sub x)
  have t := (Support.table_result m (Support.area m y m.empty) (fun _ e => e) b e).1
  have q := a t
  apply h.unique (c (some 0) (some 1) (some 2) (some 3) none)
    ![natZ n,X,i,j] (by
      intro k
      fin_cases k
      · exact w (natZ_in_omega _)
      · exact x
      · exact u
      exact v) q
  intro z g
  change U₀ Y (natZ n) X i j z ↔ z = B
  rw [p]
  constructor
  · intro k
    ext s
    exact ⟨fun d => (e _ (m.trans _ r (h.trans _ g d))).mpr ((k _ (h.trans _ g d)).mp d),
      fun d => (k _ (h.trans _ q d)).mpr ((e _ (m.trans _ b d)).mp d)⟩
  rintro rfl
  exact fun _ s => e _ (m.trans _ r s)

theorem marker_code : OrdinalDefinition.Code Construct.tag := by
  intro ι i j k l r
  unfold Construct.tag Table
  firstOrder

end
end VerificationMaster.Goldberg
