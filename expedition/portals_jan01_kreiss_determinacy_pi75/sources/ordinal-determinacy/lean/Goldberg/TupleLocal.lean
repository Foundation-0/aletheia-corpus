import Goldberg.ProgramLocal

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


def listsAs (U t : Z) (f : Fin n → Z) :=
  ∀ x ∈ U, x ∈ t ↔ ∃ j : Fin n, ∃ i ∈ U, Join.Numeral j.val i ∧ x = pair i (f j)

theorem listsAs_code (t : α) (f : Fin n → α) :
    Expressible (fun U v => listsAs U (v t) (v ∘ f)) := by
  unfold listsAs
  apply Expressible.univ
  apply Expressible.iff (Expressible.member _ _)
  apply finite_expression none
  intro j
  apply Expressible.bound
  exact (Join.numeral_code _ _).conj (Expressible.ordered _ _ _)

theorem Window.lists_iff (d : Window D U) (b : t ∈ U) (v : InModel U vₙ) :
    listsAs U t vₙ ↔ t = Language.tuple vₙ := by
  constructor
  · intro h
    ext x
    unfold Language.tuple
    rw [mem_range]
    constructor
    · intro i
      obtain ⟨j,y,_,a,rfl⟩ := (h _ (d.trans _ b i)).mp i
      rw [←Join.numeral_iff.mp a]
      exact ⟨j,rfl⟩
    rintro ⟨j,rfl⟩
    exact (h _ (d.home.pairing (d.home.numbers _) (v j))).mpr
      ⟨j,_,d.home.numbers _,Join.numeral_iff.mpr rfl,rfl⟩
  rintro rfl x _
  rw [Language.tuple,mem_range]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j,_,d.home.numbers _,Join.numeral_iff.mpr rfl,rfl⟩
  rintro ⟨j,_,_,a,rfl⟩
  rw [←Join.numeral_iff.mp a]
  exact ⟨j,rfl⟩

theorem Window.listed (d : Window D U) (v : InModel U vₙ) : Language.tuple vₙ ∈ U :=
  d.home.finite fun i => d.home.pairing (d.home.numbers _) (v i)

def allowed (n : ℕ) (U w o p : Z) :=
  p ∈ w ∧ ∃ i ∈ w, Join.Numeral n i ∧ ∃ A ∈ U, documents U w o o p i A

theorem allowed_code (n : ℕ) (w o p : α) :
    Expressible (fun U v => allowed n U (v w) (v o) (v p)) := by
  unfold allowed
  apply Expressible.conj (Expressible.member _ _)
  apply Expressible.bounded
  apply Expressible.conj (Join.numeral_code _ _)
  apply Expressible.bound
  exact documents_code _ _ _ _ _ _

theorem Window.allowed_iff (d : Window D U) :
    allowed n U omegaZ ∅ p ↔ legal D U p (natZ n) := by
  unfold allowed legal
  simp only [d.documents_iff,Join.numeral_iff]
  constructor
  · rintro ⟨a,_,_,rfl,b⟩
    exact ⟨a,b⟩
  exact fun c => ⟨c.1,_,natZ_in_omega _,rfl,c.2⟩

end
end VerificationMaster.Goldberg
