import Goldberg.FiniteHome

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


def allRows (F : Operation) (U w : Z) :=
  ∀ n ∈ w, ∀ X ∈ U, ∀ j ∈ U, ∀ k ∈ U, ∃ A ∈ U, F U n X j k A

theorem allRows_code (c : OrdinalDefinition.Code U₀) (w : α) :
    Expressible (fun U v => allRows U₀ U (v w)) := by
  unfold allRows
  apply Expressible.boundedAll
  iterate 3 apply Expressible.univ
  apply Expressible.bound
  apply c

theorem allRows_zf (m : ModelsZF D) {R : Simulation.Rule} (c : Simulation.RuleCode R) :
    allRows (Simulation.op R) D omegaZ := by
  intro _ l _ a _ b _ d
  obtain ⟨n,rfl⟩ := omegaZ_cases l
  exact Construct.table m a c b d n

def allRules (U w : Z) :=
  allRows eqOp U w ∧
  allRows memOp U w ∧
  allRows Construct.tag U w ∧
  allRows negOp U w ∧
  allRows bothOp U w ∧
  allRows someOp U w

theorem allRules_code (w : α) : Expressible (fun U v => allRules U (v w)) := by
  unfold allRules
  apply Expressible.conj (allRows_code code_eq _)
  apply Expressible.conj (allRows_code code_mem _)
  apply Expressible.conj (allRows_code marker_code _)
  apply Expressible.conj (allRows_code code_neg _)
  apply Expressible.conj (allRows_code code_both _)
  exact allRows_code code_some _

theorem allRules_zf (m : ModelsZF D) : allRules D omegaZ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact allRows_zf m (R := fun X i j p => Match X i j p Eq)
      (by intro ι x i j p; unfold Match; firstOrder)
  · exact allRows_zf m (R := fun X i j p => Match X i j p (· ∈ ·))
      (by intro ι x i j p; unfold Match; firstOrder)
  · exact allRows_zf m (R := fun X j F p => ∃ x ∈ X, pair j x ∈ p ∧ x ∈ F)
      (by intro ι x i j p; firstOrder)
  · exact allRows_zf m (R := fun _ B _ p => p ∉ B)
      (by intro ι x i j p; firstOrder)
  · exact allRows_zf m (R := fun _ B C p => p ∈ B ∧ p ∈ C)
      (by intro ι x i j p; firstOrder)
  · exact allRows_zf m (R := fun _ B _ p => ∃ q ∈ B, ∀ z ∈ p, z ∈ q)
      (by intro ι x i j p; firstOrder)

def allExtractions (U : Z) :=
  ∀ X ∈ U, ∀ A ∈ U, ∀ p ∈ U, ∀ n ∈ U, ∃ B ∈ U, (∀ x ∈ B, x ∈ X) ∧
    ∀ x ∈ X, x ∈ B ↔ Construct.Extract A p n x

theorem allExtractions_code : Expressible (fun U (_ : α → Z) => allExtractions U) := by
  unfold allExtractions Construct.Extract
  firstOrder

theorem allExtractions_zf (m : ModelsZF D) : allExtractions D := by
  intro X x A a p b n h
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      Construct.Extract (v (some 0)) (v (some 1)) (v (some 2)) (v none)) := by
    unfold Construct.Extract
    firstOrder
  exact ⟨X.sep (Construct.Extract A p n),c.sep m x ![A,p,n]
    (by intro i; fin_cases i; exact a; exact b; exact h),fun _ j => (mem_sep.mp j).1,
    fun _ i => ⟨fun j => (mem_sep.mp j).2,fun j => mem_sep.mpr ⟨i,j⟩⟩⟩

end
end VerificationMaster.Goldberg
