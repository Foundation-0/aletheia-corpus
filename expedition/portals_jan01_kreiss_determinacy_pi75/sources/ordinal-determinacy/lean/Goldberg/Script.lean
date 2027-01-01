import Goldberg.ReflectFirst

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

def token (j k l : ℕ) := Nat.pair j (Nat.pair k l)

def serial : {ι : Type} → Form ι → (ι → ℕ) → ℕ → ℕ
  | _,.eq i j,f,_ => token 0 (f i) (f j)
  | _,.mem i j,f,_ => token 1 (f i) (f j)
  | _,.pred i,f,_ => token 2 (f i) 0
  | _,.neg p,f,n => token 3 (serial p f n) 0
  | _,.conj p q,f,n => token 4 (serial p f n) (serial q f n)
  | _,.ex p,f,n => token 5 (serial p (fun i => Option.elim i n f) (n+1)) 0

theorem token_inj {a b c u v w : ℕ} :
    token a b c = token u v w ↔ a = u ∧ b = v ∧ c = w := by
  unfold token
  simp [Nat.pair_eq_pair]

def opcode (D : Z) (k : ℕ) (x y : Z) := num D (natZ k) (num D x y)

theorem opcode_token (m : ModelsZF D) (k i j : ℕ) :
    opcode D k (natZ i) (natZ j) = natZ (token k i j) := by
  rw [opcode,num_eq m,num_eq m]
  rfl

def prior (H i p n A : Z) := Prev H i (pair p n) A

def Pieces (D U X n p A : Z) :=
  (∃ j ∈ n, ∃ k ∈ n,
    (p = opcode D 0 j k ∧ eqOp U n X j k A) ∨
    (p = opcode D 1 j k ∧ memOp U n X j k A)) ∨
  ∃ j ∈ n, p = opcode D 2 j ∅ ∧ Construct.tag U n X j ∅ A

def Recipe (D U X H i p n A : Z) :=
  Pieces D U X n p A ∨
  (∃ q ∈ omegaZ, p = opcode D 3 q ∅ ∧ ∃ B ∈ U, prior H i q n B ∧ negOp U n X B B A) ∨
  (∃ q ∈ omegaZ, ∃ r ∈ omegaZ, p = opcode D 4 q r ∧ ∃ B ∈ U, ∃ C ∈ U,
    prior H i q n B ∧ prior H i r n C ∧ bothOp U n X B C A) ∨
  ∃ q ∈ omegaZ, p = opcode D 5 q ∅ ∧ ∃ k ∈ U, Succ n k ∧ ∃ B ∈ U, prior H i q k B ∧ someOp U n X B B A

def CorrectScript (D U X H : Z) :=
  ∀ i ∈ U, ∀ p ∈ omegaZ, ∀ n ∈ U, ∀ A ∈ U,
    pair i (pair (pair p n) A) ∈ H → Recipe D U X H i p n A

def Proved (D U X p n A : Z) :=
  ∃ H ∈ U, CorrectScript D U X H ∧ ∃ i ∈ U, pair i (pair (pair p n) A) ∈ H
end
end VerificationMaster.Goldberg
