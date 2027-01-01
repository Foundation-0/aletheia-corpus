import Continuum.ParameterFull
namespace CanonicalContinuum.TailGame
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Parameters
open CanonicalContinuum.Obstruction
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q a b i j k u p q r s t : Z}
variable {ι : Type} {d : Bool} {n l h : ℕ} {seat : Seat}
local notation "X₀" => Letter omegaZ
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
variable {x y : Play (Letter omegaZ)} {σ : Strategy (Letter omegaZ)}

def colour (d : Bool) (p : Prop) : Prop := if d then p else ¬p

def Marks (d : Bool) (M w o F A : Z) :=
  ∃ n ∈ w, ∀ i ∈ w, n ∈ i → ∀ x ∈ w, pair i x ∈ F →
    (x ∈ A ↔ colour d (RightTurn M w o i))

def Valid (M w o F A : Z) := Marks true M w o F A ∨ Marks false M w o F A

def options (M F : Z) := (space M w₀).sep (Valid M w₀ o₀ F)

def ExactPool (M w o F U C : Z) :=
  (∀ A ∈ C, A ∈ U) ∧ ∀ A ∈ U, A ∈ C ↔ Valid M w o F A

def Choose (M w o F U : Z) := ∃ C ∈ M, ExactPool M w o F U C ∧
  ∃ A ∈ M, selectOne M C A ∧ Marks true M w o F A

def Decide (M w o F U : Z) := Forfeit M w o w F ∨
  ((∀ i ∈ w, SoundAt w F i) ∧ Choose M w o F U)

def payoff (M : Z) := (sequences M w₀).sep fun F => Decide M w₀ o₀ F (space M w₀)

theorem marks_code (d : Bool) (w o f a : ι) :
    Expressible (fun M v => Marks d M (v w) (v o) (v f) (v a)) := by
  unfold Marks RightTurn Doubling Succ
  cases d <;> simp only [colour,Bool.false_eq_true,ite_true,ite_false] <;> firstOrder

theorem valid_code (w o f a : ι) :
    Expressible (fun M v => Valid M (v w) (v o) (v f) (v a)) :=
  (marks_code true _ _ _ _).disj (marks_code false _ _ _ _)

theorem exact_code (w o f u c : ι) :
    Expressible (fun M v => ExactPool M (v w) (v o) (v f) (v u) (v c)) := by
  unfold ExactPool
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  exact (Expressible.member _ _).iff (valid_code _ _ _ _)

theorem choice_code (w o f u : ι) :
    Expressible (fun M v => Choose M (v w) (v o) (v f) (v u)) := by
  unfold Choose
  apply Expressible.bound
  apply Expressible.conj (exact_code _ _ _ _ _)
  apply Expressible.bound
  exact (selects _ _).conj (marks_code true _ _ _ _)

theorem decide_code (w o f u : ι) :
    Expressible (fun M v => Decide M (v w) (v o) (v f) (v u)) := by
  unfold Decide
  apply Expressible.disj
  · unfold Forfeit RightTurn Doubling Succ SoundAt; firstOrder
  apply Expressible.conj
  · unfold SoundAt; firstOrder
  exact choice_code _ _ _ _

end
end CanonicalContinuum.TailGame
