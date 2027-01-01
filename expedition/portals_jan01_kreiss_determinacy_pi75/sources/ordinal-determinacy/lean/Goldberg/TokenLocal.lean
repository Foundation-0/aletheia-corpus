import Goldberg.TotalPair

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


def localOp (n : ℕ) (U w o p i j : Z) :=
  ∃ a ∈ w, Join.Numeral n a ∧ ∃ b ∈ w,
    naturalPair U w o i j b ∧ naturalPair U w o a b p

theorem localOp_code (n : ℕ) (w o p i j : α) :
    Expressible (fun U v => localOp n U (v w) (v o) (v p) (v i) (v j)) := by
  unfold localOp
  apply Expressible.bounded
  apply Expressible.conj (Join.numeral_code _ _)
  apply Expressible.bounded
  exact (naturalPair_code _ _ _ _ _).conj (naturalPair_code _ _ _ _ _)

theorem Window.op_iff (d : Window D U) :
    localOp n U omegaZ ∅ p i j ↔ p = opcode D n i j := by
  have b : num D i j ∈ omegaZ := by
    by_cases h : i ∈ omegaZ ∧ j ∈ omegaZ
    · exact num_mem d.model h.1 h.2
    rw [num_missing D h]
    simpa [natZ] using natZ_in_omega 0
  unfold localOp opcode
  simp only [Join.numeral_iff,d.pair_iff]
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,e⟩
    exact e
  exact fun e => ⟨_,natZ_in_omega _,rfl,_,b,rfl,e⟩

theorem nested_code (h i p n a : α) :
    Expressible (fun _ v => pair (v i) (pair (pair (v p) (v n)) (v a)) ∈ v h) := by
  have c : Expressible (fun U v => ∃ z ∈ U, z = pair (v p) (v n) ∧
      pair (v i) (pair z (v a)) ∈ v h) := by
    apply Expressible.bound
    exact (Expressible.ordered _ _ _).conj (Construct.triple_code _ _ _ _)
  obtain ⟨ψ,t⟩ := c
  refine ⟨ψ,fun M tr S v hv => (t M tr S v hv).trans ?_⟩
  constructor
  · rintro ⟨_,_,rfl,k⟩
    exact k
  intro k
  exact ⟨_,fst_in tr (snd_in tr (tr _ (hv h) k)),rfl,k⟩

theorem prior_code (h i p n a : α) :
    Expressible (fun _ v => prior (v h) (v i) (v p) (v n) (v a)) := by
  unfold prior Prev
  apply Expressible.bounded
  apply nested_code

end
end VerificationMaster.Goldberg
