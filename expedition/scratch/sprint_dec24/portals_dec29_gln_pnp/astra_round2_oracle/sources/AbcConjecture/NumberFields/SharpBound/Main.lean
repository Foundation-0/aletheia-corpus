import AbcConjecture.NumberFields.SharpBound.AbcInequality
import AbcConjecture.NumberFields.TripleExponential.Main

namespace AbcNumberFields.Sharp
open E
def machineBound (b n k : ℕ) : ℕ := Three.lengthBound n (2 * k * EffectiveCorrespondence.dictionaryNatBound b n (20 * k ^ 4))
def templateSize (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def localBound (F : ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a * n) n (templateSize a s n k) + 1) * templateSize a s n k
def homogBound (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
def calcBound : ℕ → ℕ → ℕ → ℕ → ℕ := homogBound (localBound machineBound)

def logDepth (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ logDepth j
def classes (j : ℕ) : ℕ := 600 * j
def unit (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def gainDegree (j : ℕ) : ℕ := 10 * unit j * (2 * logDepth j + 5)
def auxDegree (j : ℕ) : ℕ := 2 * gainDegree j + 77 * unit j
def size (j : ℕ) : ℕ := dataSize (classes j) (auxDegree j) (Elimination.elimBound 2 (depth j) (auxDegree j))
def heightBound (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * classes j + 5) 2 (depth j + 1) (size j) + 2
end AbcNumberFields.Sharp

noncomputable section
namespace AbcNumberFields.Sharp
open E AbcFoundations

def MachineBelow (F : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : Template) (b : ℕ), T.IsWellFormedTemplate → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι * T.n ≤ b → HoldsQ T (F b T.n T.k) (F b T.n T.k)
def ShapesBelow (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def MachineOf : Prop := Three.LevelExists → MachineBelow machineBound
def LocalOf : Prop := Elimination.SpanWith Elimination.gridBound → ∀ F, MachineBelow F → ShapesBelow CalcQ (localBound F)
def HomogOf : Prop := ∀ F, ShapesBelow CalcQ F → ShapesBelow Calc (homogBound F)

def RoomSharp : Prop := ∀ h t : ℕ, 1000 ≤ t →
  Auxiliary.Room 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def Parameters : Prop := ∀ j : ℕ, 2 ≤ j → Gap j (classes j) (depth j) (gainDegree j) (auxDegree j) ∧ 1000 ≤ unit j ∧
  3 * classes j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def RadicalOf : Prop := RoomSharp → Parameters → CertificateOfRoom → HeightBoundOfSmallRadical →
  ∀ B, ShapesBelow Calc B → ∀ j, 2 ≤ j → RadicalAbove j (heightBound B j)
def SizeBound : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def TowerBound : Prop := ∀ j : ℕ, 2 ≤ j → heightBound calcBound j ≤ AbcVojtaHyperbolicity.tower 2 (36 * j + 107)
def TowerBoundOf : Prop := SizeBound → TowerBound
def NatOf : Prop := ∀ n B x : ℕ, B ≤ AbcVojtaHyperbolicity.tower 2 x → RadicalAbove (n + 2) B →
  AbcVojtaHyperbolicity.NatAt (1 / (n + 1)) (AbcVojtaHyperbolicity.tower 3 (x + 1) : ℕ)
def DeficiencyLe (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (AbcVojtaHyperbolicity.natRadical (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def DeficiencyOf : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ AbcVojtaHyperbolicity.tower 2 (A * j + C), RadicalAbove j B) →
  DeficiencyLe A (A + C + 1 : ℕ)

section
variable (span : Elimination.SpanWith Elimination.gridBound) (elim : Elimination.Elim)
  (aux : Auxiliary.AuxiliaryPolynomial) (level : Three.LevelExists) (machine : MachineOf) (loc : LocalOf)
  (homog : HomogOf) (room : RoomSharp) (par : Parameters) (cert : CertificateOf) (unk : UnknownLaws)
  (lpar : LocusParameters) (ldeg : LocusDegrees) (plc : PlaceDividesOf) (first : FirstStageOf)
  (second : SecondStageOf) (sort : Sorting) (slow : SlowData) (triple : TripleDataOf) (endg : SmallRadicalHeightBoundOf)
  (rad : RadicalOf)
include span elim aux level machine loc homog room par cert unk lpar ldeg plc first second sort slow triple endg rad

theorem radicalAbove_of (j : ℕ) (hj : 2 ≤ j) : RadicalAbove j (heightBound calcBound j) :=
  rad room par (cert aux elim) (endg slow (triple sort) (second unk (first unk (plc lpar ldeg)))) _
    (homog _ (loc span _ (machine level))) j hj
end

theorem natAt_of (rad : ∀ j, 2 ≤ j → RadicalAbove j (heightBound calcBound j)) (tower : TowerBound) (nat : NatOf)
    (n : ℕ) : AbcVojtaHyperbolicity.NatAt (1 / (n + 1)) (AbcVojtaHyperbolicity.tower 3 (36 * n + 180) : ℕ) :=
  nat n _ (36 * (n + 2) + 107) (tower _ (by omega)) (rad _ (by omega))

theorem deficiencyLe_of (rad : ∀ j, 2 ≤ j → RadicalAbove j (heightBound calcBound j)) (tower : TowerBound)
    (h : DeficiencyOf) : DeficiencyLe (36 : ℕ) (144 : ℕ) :=
  h 36 107 (by norm_num) fun j hj => ⟨_, tower j hj, rad j hj⟩

end AbcNumberFields.Sharp
