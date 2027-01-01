import Goldberg.TokenLocal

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


def primitives (U w o X n p A : Z) :=
  (∃ j ∈ n, ∃ k ∈ n,
    (localOp 0 U w o p j k ∧ eqOp U n X j k A) ∨
    (localOp 1 U w o p j k ∧ memOp U n X j k A)) ∨
  ∃ j ∈ n, localOp 2 U w o p j o ∧ Construct.tag U n X j o A

def instruction (U w o X H i p n A : Z) :=
  primitives U w o X n p A ∨
  (∃ q ∈ w, localOp 3 U w o p q o ∧ ∃ B ∈ U, prior H i q n B ∧ negOp U n X B B A) ∨
  (∃ q ∈ w, ∃ r ∈ w, localOp 4 U w o p q r ∧ ∃ B ∈ U, ∃ C ∈ U,
    prior H i q n B ∧ prior H i r n C ∧ bothOp U n X B C A) ∨
  ∃ q ∈ w, localOp 5 U w o p q o ∧ ∃ k ∈ U, Succ n k ∧ ∃ B ∈ U, prior H i q k B ∧ someOp U n X B B A

def scripted (U w o X H : Z) :=
  ∀ i ∈ U, ∀ p ∈ w, ∀ n ∈ U, ∀ A ∈ U,
    pair i (pair (pair p n) A) ∈ H → instruction U w o X H i p n A

def documents (U w o X p n A : Z) :=
  ∃ H ∈ U, scripted U w o X H ∧ ∃ i ∈ U, pair i (pair (pair p n) A) ∈ H

theorem primitives_code (w o x n p a : α) :
    Expressible (fun U v => primitives U (v w) (v o) (v x) (v n) (v p) (v a)) := by
  unfold primitives
  apply Expressible.disj
  · iterate 2 apply Expressible.bounded
    exact ((localOp_code _ _ _ _ _ _).conj (code_eq _ _ _ _ _)).disj
      ((localOp_code _ _ _ _ _ _).conj (code_mem _ _ _ _ _))
  apply Expressible.bounded
  exact (localOp_code _ _ _ _ _ _).conj (marker_code _ _ _ _ _)

theorem instruction_code (w o x h i p n a : α) :
    Expressible (fun U v => instruction U (v w) (v o) (v x) (v h) (v i) (v p) (v n) (v a)) := by
  unfold instruction
  apply Expressible.disj (primitives_code _ _ _ _ _ _)
  apply Expressible.disj
  · apply Expressible.bounded
    apply Expressible.conj (localOp_code _ _ _ _ _ _)
    apply Expressible.bound
    exact (prior_code _ _ _ _ _).conj (code_neg _ _ _ _ _)
  apply Expressible.disj
  · iterate 2 apply Expressible.bounded
    apply Expressible.conj (localOp_code _ _ _ _ _ _)
    iterate 2 apply Expressible.bound
    apply Expressible.conj (prior_code _ _ _ _ _)
    exact (prior_code _ _ _ _ _).conj (code_both _ _ _ _ _)
  apply Expressible.bounded
  apply Expressible.conj (localOp_code _ _ _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj
  · unfold Succ
    firstOrder
  apply Expressible.bound
  exact (prior_code _ _ _ _ _).conj (code_some _ _ _ _ _)

theorem scripted_code (w o x h : α) :
    Expressible (fun U v => scripted U (v w) (v o) (v x) (v h)) := by
  unfold scripted
  apply Expressible.univ
  apply Expressible.boundedAll
  iterate 2 apply Expressible.univ
  exact (nested_code _ _ _ _ _).impl (instruction_code _ _ _ _ _ _ _ _)

theorem documents_code (w o x p n a : α) :
    Expressible (fun U v => documents U (v w) (v o) (v x) (v p) (v n) (v a)) := by
  unfold documents
  apply Expressible.bound
  apply Expressible.conj (scripted_code _ _ _ _)
  apply Expressible.bound
  exact nested_code _ _ _ _ _

theorem Window.documents_iff (d : Window D U) :
    documents U omegaZ ∅ X p i A ↔ Proved D U X p i A := by
  unfold documents Proved scripted CorrectScript instruction Recipe primitives Pieces
  simp only [d.op_iff]

end
end VerificationMaster.Goldberg
