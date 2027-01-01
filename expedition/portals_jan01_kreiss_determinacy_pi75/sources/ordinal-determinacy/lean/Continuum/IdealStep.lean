import Continuum.IdealGeneric

namespace CanonicalContinuum.Star.Iterate
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet
open UniversalDet.Search.Code
open CanonicalContinuum.Star
variable {E A₀ Z₀ L O L₁ D₁ B₁ k e q f g a b c t u v w h r : Z}

def EqMod (M G f g : Z) :=
  ∃ X ∈ G, ∀ i ∈ X, ∀ x ∈ M, ∀ y ∈ M, pair i x ∈ f → pair i y ∈ g → x = y

def MemMod (M G f g : Z) :=
  ∃ X ∈ G, ∀ i ∈ X, ∀ x ∈ M, ∀ y ∈ M, pair i x ∈ f → pair i y ∈ g → x ∈ y

def IdealMod (M I G f : Z) := ∃ X ∈ G, ∀ i ∈ X, ∀ x ∈ M, pair i x ∈ f → x ∈ I

/-- F assigns a value in the transitive target to each internal function.
   The two biconditionals identify the entire quotient and membership. -/
def Values (M I L G N J F : Z) :=
  (∀ f ∈ M, IsFunc L M f → ∃ x ∈ N, pair f x ∈ F) ∧
  (∀ x ∈ N, ∃ f ∈ M, IsFunc L M f ∧ pair f x ∈ F) ∧
  ∀ f ∈ M, IsFunc L M f → ∀ x ∈ N, pair f x ∈ F →
    (x ∈ J ↔ IdealMod M I G f) ∧
    ∀ g ∈ M, IsFunc L M g → ∀ y ∈ N, pair g y ∈ F →
      (x = y ↔ EqMod M G f g) ∧ (x ∈ y ↔ MemMod M G f g)

def Constants (M L N F j : Z) :=
  ∀ x ∈ M, ∀ y ∈ N, pair x y ∈ j →
    ∃ f ∈ M, IsFunc L M f ∧ (∀ i ∈ L, pair i x ∈ f) ∧ pair f y ∈ F

def Step (S w M I N J j : Z) :=
  ∃ L ∈ M, First M w L ∧ ∃ G ∈ S, GenericOn M I L G ∧
    ∃ F ∈ S, Values M I L G N J F ∧ Constants M L N F j

theorem values_code (m i l g n j f : ι) : Expressible (fun _ v =>
    Values (v m) (v i) (v l) (v g) (v n) (v j) (v f)) := by
  unfold Values
  firstOrder

theorem step_code (s w m i n j h : ι) : Expressible (fun _ v =>
    Step (v s) (v w) (v m) (v i) (v n) (v j) (v h)) := by
  unfold Step
  apply Expressible.bounded
  apply Expressible.conj (first_code _ _ _)
  apply Expressible.bounded
  apply Expressible.conj (generic_code _ _ _ _)
  apply Expressible.bounded
  apply Expressible.conj (values_code _ _ _ _ _ _ _)
  unfold Constants
  firstOrder

end
end CanonicalContinuum.Star.Iterate
