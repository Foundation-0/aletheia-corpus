import Goldberg.WindowNames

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

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}


def localWord (U w o M p t b y : Z) :=
  (allowed 7 U w o p ∧ ∃ i ∈ w, Join.Numeral 7 i ∧ ∃ j ∈ w, Join.Numeral 6 j ∧
    ∃ A ∈ U, documents U w o M p i A ∧ Construct.Extract A t j y) ∨
    (¬allowed 7 U w o p) ∧ y = b

theorem localWord_code (w o m p t b y : α) :
    Expressible (fun U v => localWord U (v w) (v o) (v m) (v p) (v t) (v b) (v y)) := by
  unfold localWord
  apply Expressible.disj
  · apply Expressible.conj (allowed_code _ _ _ _)
    apply Expressible.bounded
    apply Expressible.conj (Join.numeral_code _ _)
    apply Expressible.bounded
    apply Expressible.conj (Join.numeral_code _ _)
    apply Expressible.bound
    apply Expressible.conj (documents_code _ _ _ _ _ _)
    unfold Construct.Extract
    firstOrder
  exact (allowed_code _ _ _ _).neg.conj (Expressible.eq _ _)

theorem Window.word (d : Window D U) :
    localWord U omegaZ ∅ M p t b y ↔ wordTest D U M p t b y := by
  unfold localWord wordTest tested
  simp only [d.allowed_iff,Join.numeral_iff,d.documents_iff]
  apply or_congr _ Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,h⟩
    exact h
  exact fun h => ⟨_,natZ_in_omega _,rfl,_,natZ_in_omega _,rfl,h⟩

def localDoc (U w o M p t b y : Z) :=
  y ∈ M ∧ assignOne M (localWord U w o M p t b) b y

theorem localDoc_code (w o m p t b y : α) :
    Expressible (fun U v => localDoc U (v w) (v o) (v m) (v p) (v t) (v b) (v y)) := by
  unfold localDoc assignOne uniqueAt
  repeat' first | apply localWord_code | apply Expressible.bounded | apply Expressible.boundedAll | apply Expressible.eq | apply Expressible.member | apply Expressible.conj | apply Expressible.disj | apply Expressible.neg | apply Expressible.impl

theorem Window.doc (d : Window D U) :
    localDoc U omegaZ ∅ M p t b y ↔ document D U M p t b y := by
  unfold localDoc document assignOne uniqueAt
  simp only [d.word]

theorem listsFrame_code (l u z t i h x : α) :
    Expressible (fun U v => listsAs U (v l) (frame (v u) (v z) (v t) (v i) (v h) (v x))) := by
  obtain ⟨ψ,r⟩ := listsAs_code l ![u,z,t,i,h,x]
  refine ⟨ψ,fun U tr F v a => (r _ tr F v a).trans ?_⟩
  apply iff_of_eq
  apply congrArg (listsAs U (v l))
  funext j; fin_cases j <;> rfl

def localName (U w o M X z T I H x y : Z) :=
  ∃ p ∈ X, columnAt 1 U x p ∧ ∃ t ∈ U, listsAs U t (frame X z T I H x) ∧
    localDoc U w o M p t X y

theorem localName_code (w o m u z t i h x y : α) :
    Expressible (fun U v => localName U (v w) (v o) (v m) (v u) (v z)
      (v t) (v i) (v h) (v x) (v y)) := by
  unfold localName
  apply Expressible.bounded
  apply Expressible.conj (column_code _ _ _)
  apply Expressible.bound
  exact (listsFrame_code _ _ _ _ _ _ _).conj (localDoc_code _ _ _ _ _ _ _)

end
end VerificationMaster.Goldberg
