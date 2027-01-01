import Goldberg.BinarySyntax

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

def detected (D U p M X z T I H : Z) :=
  ChartShape U M X I H ∧ ChartRecipe U omegaZ ∅ X I H ∧ RootedIn U M I H ∧
  z ∈ X ∧ Succ T I ∧ (∃ A ∈ U, pair T A ∈ H ∧ hit D U p X z A) ∧
    ∀ i ∈ T, ∀ A ∈ U, pair i A ∈ H → ¬hit D U p X z A

theorem Desk.detected_iff (d : Desk D U) (m : ModelsZF D) (t : TestDomain U) (a : M ∈ U) :
    detected D U (natZ (serial φ Fin.val 2)) M X z T I H ↔ Origin φ M X z T I H := by
  rw [← check_origin_iff t a]
  unfold detected CheckOrigin FirstCheck
  have eq : ∀ A ∈ U, hit D U (natZ (serial φ Fin.val 2)) X z A ↔ entryAt φ X z A :=
    fun _ b => d.hit_iff m b
  simp only [and_congr_right_iff]
  intros
  constructor
  · rintro ⟨⟨A,h,c,v⟩,u⟩
    exact ⟨⟨_,h,c,(eq _ h).mp v⟩,fun i r _ k y l => u i r _ k y ((eq _ k).mpr l)⟩
  rintro ⟨⟨A,h,c,v⟩,u⟩
  exact ⟨⟨_,h,c,(eq _ h).mpr v⟩,fun i r _ k y l => u i r _ k y ((eq _ k).mp l)⟩

theorem Desk.structured (d : Desk D U) (x i h : α) :
    Boundary.Rel U (fun v => ChartRecipe U omegaZ ∅ (v x) (v i) (v h)) := by
  apply (Tm.const d.omega).subst
    (P := fun v w => ChartRecipe U w ∅ (v x) (v i) (v h))
  apply (Tm.const d.home.empty).subst
    (P := fun v o => ChartRecipe U (v none) o (v (some x)) (v (some i)) (v (some h)))
  exact d.express (recipe_code _ _ _ _ _)

theorem Desk.detects [Fintype α] (d : Desk D U) (p m x z t i h : α) :
    Boundary.Rel U (fun v => detected D U (v p) (v m) (v x) (v z) (v t) (v i) (v h)) := by
  apply Rel.conj (d.express (shape_code _ _ _ _))
  apply Rel.conj (d.structured _ _ _)
  apply Rel.conj (d.express (rooted_code _ _ _))
  unfold Succ
  repeat' first | apply d.hit_rel | apply Rel.ex | apply Rel.all | apply ht_all d.transitive | apply d.paired | modelStep
end
end VerificationMaster.Goldberg
