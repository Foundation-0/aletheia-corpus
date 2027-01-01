import Continuum.PmaxCondition

namespace CanonicalContinuum.Star.Pmax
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
open CanonicalContinuum.Star CanonicalContinuum.Star.Iterate
variable {E A₀ Z₀ L O L₁ D₁ B₁ k e q f g a b c t u v w h r S : Z}
variable {Φ : Theory}

/-- A well-founded run with stages indexed by D, computed inside W. -/
def Run (W p D S Y E : Z) :=
  S ∈ W ∧ D ∈ S ∧ Y ∈ S ∧ E ∈ S ∧ Path S omegaZ D Y E ∧ pair ∅ p ∈ Y

/-- Every possible next ultrapower has a transitive presentation. -/
def CanStep (W M I a L g : Z) :=
  ∃ N ∈ W, ∃ J ∈ W, ∃ b ∈ W, ∃ j ∈ W, ∃ F ∈ W,
    Stage N J b ∧ Embeds M I a N J b j ∧ Values M I L g N J F ∧ Constants M L N F j

def Extends (S D Y E T U R : Z) :=
  (∀ i ∈ D, ∀ x ∈ S, pair i x ∈ Y → pair i x ∈ U) ∧
  ∀ i ∈ D, ∀ j ∈ D, Iterate.Le i j → ∀ f ∈ S, Arc S E i j f → f ∈ T ∧ Arc T R i j f

def CanClose (W p D S Y E : Z) :=
  ∃ T ∈ W, ∃ U ∈ W, ∃ R ∈ W, Run W p (insert D D) T U R ∧ Extends S D Y E T U R

/-- There is no first ill-founded stage, either a successor or a limit.
   The length bound belongs to the universe checking iterability. -/
structure Iterable (W p L : Z) : Prop where
  successor : ∀ i ∈ L, ∀ S Y E, Run W p (insert i i) S Y E →
    ∀ M ∈ S, ∀ I ∈ S, ∀ a ∈ S, Point S Y i M I a →
    ∀ K ∈ M, First M omegaZ K → ∀ g ∈ W, GenericOn M I K g → CanStep W M I a K g
  limit : ∀ D, Iterate.Le D L → Limit.NoLast D → ∀ S Y E, Run W p D S Y E → CanClose W p D S Y E

def Condition (Φ : Theory) (W p : Z) :=
  p ∈ HC W ∧ (∃ M ∈ W, ∃ I ∈ W, ∃ a ∈ W, Triple W p M I a ∧ ∃ α, Suitable Φ M I a α) ∧
    ∃ β, Next W Ω₀ β ∧ Iterable W p β.toZFSet

/-- The shorter internal iteration used in the order test. The terminal
ideal is compared with the stronger condition's predicate. -/
def Improves (W I a p L : Z) :=
  p ∈ W ∧ ∃ S Y E, Run W p (insert L L) S Y E ∧
    ∃ N ∈ S, ∃ J ∈ S, Point S Y L N J a ∧ J = I ∩ N

def Below (Φ : Theory) (W q p : Z) :=
  q = p ∨ ∃ M ∈ W, ∃ I ∈ W, ∃ a ∈ W, Triple W q M I a ∧
    ∃ α, Suitable Φ M I a α ∧ Improves M I a p α.toZFSet

structure Presentation (Φ : Theory) (W P R : Z) : Prop where
  carrier : ∀ p, p ∈ P ↔ Condition Φ W p
  ordering : ∀ x, x ∈ R ↔ ∃ q ∈ P, ∃ p ∈ P, x = pair q p ∧ Below Φ W q p

theorem Presentation.unique {Q T : Z} (a : Presentation Φ W P R) (b : Presentation Φ W Q T) :
    P = Q ∧ R = T := by
  have e := ZFSet.ext fun p => (a.carrier p).trans (b.carrier p).symm
  refine ⟨e,?_⟩
  ext x
  rw [a.ordering,b.ordering,e]

end
end CanonicalContinuum.Star.Pmax
