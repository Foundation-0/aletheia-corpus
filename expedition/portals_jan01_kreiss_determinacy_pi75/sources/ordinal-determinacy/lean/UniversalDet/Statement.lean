import UniversalDet.World
import UniversalDet.Games
import Mathlib.Logic.Small.List

/-! Actual set-coded games in an ordinary transitive universe.
A payoff is a set of function graphs. Quantification over plays is restricted
to graphs belonging to that universe, as is the strategy witness. -/
namespace UniversalDet
noncomputable section
open ZFSet

def natZ (n : ℕ) : Z := (n : Ordinal.{0}).toZFSet

theorem natZ_inj {m n : ℕ} : natZ m = natZ n ↔ m = n := by
  unfold natZ
  rw [Ordinal.toZFSet_injective.eq_iff, Nat.cast_inj]

def seqZ (x : ℕ → Z) : Z := ZFSet.range fun n => pair (natZ n) (x n)

@[simp] theorem seqZ_apply (x : ℕ → Z) (n : ℕ) (y : Z) :
    pair (natZ n) y ∈ seqZ x ↔ x n = y := by
  simp only [seqZ, mem_range, pair_inj, natZ_inj, exists_eq_left]

theorem seqZ_ext {x y : ℕ → Z} (h : seqZ x = seqZ y) : x = y := by
  funext n
  rw [← seqZ_apply, h, seqZ_apply]

def listZ (l : List Z) : Z :=
  ZFSet.range fun i : Fin l.length => pair (natZ i.val) (l.get i)

variable {X : Z}
abbrev Letter (X : Z) := {x : Z // x ∈ X}
def playZ (x : Play (Letter X)) : Z := seqZ (fun n => (x n).val)
def posZ (s : List (Letter X)) : Z := listZ (s.map Subtype.val)

def strategyZ (s : Strategy (Letter X)) : Z :=
  ZFSet.range fun l : List (Letter X) => pair (posZ l) (s l).val

theorem playZ_injective : Function.Injective (playZ (X := X)) := by
  intro x y h
  have e := seqZ_ext (x := fun n => (x n).val) (y := fun n => (y n).val) h
  exact funext fun n => Subtype.ext (congrFun e n)

def worldGames (W X : Z) : Scope (Letter X) :=
  ⟨fun x => playZ x ∈ W, fun s => strategyZ s ∈ W⟩

def IsPayoff (W X A : Z) : Prop :=
  A ∈ W ∧ ∀ p ∈ A, ∃ x : Play (Letter X), playZ x = p

def WinnerIn (W X A : Z) : Prop :=
  (worldGames W X).Determined (fun x => playZ x ∈ A)

/-- No bound on the alphabet or parameter ordinals other than membership
in W. The payoff itself, but not necessarily each element of it, is OD. -/
def UniversalOD (W : Z) : Prop :=
  ∀ lam : Ord, lam.toZFSet ∈ W → 0 < lam →
    ∀ A : Z, IsPayoff W lam.toZFSet A → OD W A → WinnerIn W lam.toZFSet A

def FinalWorld (W : Z) : Prop :=
  ModelsZFC W ∧ UnboundedExtendibles W ∧ UniversalOD W

/-- The semantic model-existence objective. The proof must discharge this
for the single Vopěnka hypothesis, modulo named external literature. -/
def MainStatement : Prop :=
  ∀ Ω : Cardinal.{0}, Vopenka Ω → ∃ W : Z, FinalWorld W

/-- Intermediate conclusion required on all games of the diagonal. -/
def AllGroundGames (D W : Z) : Prop :=
  ∀ X ∈ D, X.Nonempty → ∀ A : Z, IsPayoff D X A → WinnerIn W X A

/-- Only payoff membership still has to be transferred. All plays in a
given payoff already come with a witness of their type. -/
theorem universal_of_capture {D W : Z}
    (ord : ∀ lam : Ord, lam.toZFSet ∈ W → lam.toZFSet ∈ D)
    (capture : ∀ lam : Ord, lam.toZFSet ∈ W → 0 < lam →
      ∀ A : Z, IsPayoff W lam.toZFSet A → OD W A → A ∈ D)
    (games : AllGroundGames D W) : UniversalOD W := by
  intro κ hκ hk A ha ho
  have ne : κ.toZFSet.Nonempty :=
    ⟨(0 : Ordinal.{0}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hk⟩
  exact games _ (ord _ hκ) ne _ ⟨capture _ hκ hk _ ha ho, ha.2⟩

end
end UniversalDet
