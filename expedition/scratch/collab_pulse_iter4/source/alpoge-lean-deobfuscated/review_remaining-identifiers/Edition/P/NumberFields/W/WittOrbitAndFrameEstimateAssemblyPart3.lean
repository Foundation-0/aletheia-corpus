/- Reading edition
Defines approximation and compatibility conditions for Witt vector orbits and combines
frame transport, continuity, level compatibility, and interpolation hypotheses to obtain
auxiliary estimates.
-/

import P.CoordinateModels.W.WittShearWordProductsPart2
import P.CoordinateModels.O.OverClosureAndLevelCompatibilityPart2
import P.CoordinateModels.E.ExtendedRepresentationModelsPart2
import P.CoordinateModels.C.CoreTransferOfModularEmbeddingsPart2
import P.NumberFields.S.ScaledWittComparisonAndGradeExposurePart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime]

def inverseIterateFrobenius (D : ℕ) (t : PrimeFieldClosure p) : PrimeFieldClosure p := (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).symm t
def inverseFrobeniusUnit (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : (PrimeFieldClosure p)ˣ := Units.map (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).symm.toMonoidHom t

def HasGeometricApproximation (p : ℕ) {L : Type} [CompleteValuedLattice L] (x : ℕ → Filtration2 L) (y : Filtration2 L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ControlledApprox (x D) y (c / (p : ℝ) ^ D)

abbrev WittCoordinates3 (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ ResidueClosureWittVectors p
def WittCoordinates3.IsPrimitive3 (v : WittCoordinates3 p) : Prop := ∃ l, IsUnit (v l)
def WittCoordinates3.CompatibleOrder (n : ℕ) (v v' : WittCoordinates3 p) : Prop := ∀ l, (p : ResidueClosureWittVectors p) ^ n ∣ v l - v' l
def liftLevelVector {m : ℕ} (a : LevelVector p m) : WittCoordinates3 p := a.mapRange (fun x => (x.val : ResidueClosureWittVectors p)) (by simp)
def liftedGeneratorAction {m : ℕ} (g : LinearGroup p m) (v : WittCoordinates3 p) : WittCoordinates3 p := v.sum fun l x => x • liftLevelVector (g.1 (basisVector l))
def teichmullerWordSum {m : ℕ} (u : List (LevelVector p m × PrimeFieldClosure p)) : WittCoordinates3 p :=
  (u.map fun l => WittVector.teichmuller p l.2 • liftLevelVector l.1).sum
def inverseFrobeniusWord {m : ℕ} (D : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) : List (LevelVector p m × PrimeFieldClosure p) := u.map fun l => (l.1, inverseIterateFrobenius D l.2)

section Abstract
variable {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

def WordCongruenceApproximation : Prop := ∀ u u' : List (LevelVector p m × PrimeFieldClosure p), (∀ l ∈ u, l.1 0 = 0) → (∀ l ∈ u', l.1 0 = 0) →
  (teichmullerWordSum u).CompatibleOrder (m + 1) (teichmullerWordSum u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, ControlledApprox (X.scale2 D (inverseFrobeniusWord D u)) (X.scale2 D (inverseFrobeniusWord D u')) (c / (p : ℝ) ^ D)

def WordCauchyEstimate : Prop := ∀ u : List (LevelVector p m × PrimeFieldClosure p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  ControlledApprox (X.scale2 D (inverseFrobeniusWord D u)) (X.scale2 D' (inverseFrobeniusWord D' u)) (c / (p : ℝ) ^ D)

structure WittOrbitPoints where
  pt : WittCoordinates3 p → Ω.F
  word : ∀ (u : List (LevelVector p m × PrimeFieldClosure p)) w, (∀ l ∈ u, l.1 0 = 0) → (teichmullerWordSum u).CompatibleOrder (m + 1) w →
    HasGeometricApproximation p (fun D => X.scale2 D (inverseFrobeniusWord D u)) (pt w)
  move : ∀ (g : LinearGroup p m) (w : WittCoordinates3 p), w 0 = 0 → g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (liftedGeneratorAction g w)
  lim_mem : ∀ a (t : (PrimeFieldClosure p)ˣ) (w : WittCoordinates3 p), a ≠ 0 → w 0 = 0 →
    HasGeometricApproximation p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * w a)))

structure WittOrbitLines extends WittOrbitPoints X where
  line : WittCoordinates3 p → ℕ → Ω.F
  congr : ∀ (v v' : WittCoordinates3 p) j, v 0 = 0 → v' 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 → v.CompatibleOrder (m + 1) v' →
    line v j = line v' j
  int : ∀ (a : LevelVector p m) j, a 0 = 0 → IsPrimitive2 a → j ≤ m + 1 → line (liftLevelVector a) j = X.ζ (linearCombo a j)
  fixedLine : ∀ (g : LinearGroup p m) (v : WittCoordinates3 p) j, v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 → g.1 (basisVector 0) = basisVector 0 →
    modularAction g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (liftedGeneratorAction g v) j
  unitScale2 : ∀ a (t : (PrimeFieldClosure p)ˣ) (v : WittCoordinates3 p) j, a ≠ 0 → v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 →
    HasGeometricApproximation p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) j)
  swap : ∀ (g : LinearGroup p m) (i : ℕ) (v : WittCoordinates3 p) j, v 0 = 0 → v i = 0 → v.IsPrimitive3 → j ≤ m + 1 →
    (∀ l, g.1 (basisVector l) = basisVector (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  hSmulSupported : ∀ (v : WittCoordinates3 p) j, v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 → X.Over {N | compatibleAt 1 0 N} (line v j)
  val_sup_add_val_inf2 : ∀ (v : WittCoordinates3 p) j, v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 →
    (line v j ⊞₂ X.ζ (linearCombo (basisVector 0) (m + 1 - j))) ⊞₂ X.ζ (toFamily2 (basisVector 0)) = pt ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (toFamily2 (basisVector 0))
end Abstract

def ForAllOddPrimeTorusOrbits (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ}, TorusOrbits m Ω κ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ), p ≠ 2 → Q X

def FiltrationApproximationLaws : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, ControlledApprox (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, HasGeometricApproximation p x y) ∧
  (∀ y y', HasGeometricApproximation p x y → HasGeometricApproximation p x y' → y = y') ∧
  ∀ (y y' : M.F) (c : ℝ), M.mass2 = 1 → 0 ≤ c → ControlledApprox y y' c → dist y y' ≤ c

def WittMatrixGenerationModPow : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A] [DecidableEq A]
  (Q : Matrix A A (ResidueClosureWittVectors p) → Prop), (∀ a b (c : ℤ), a ≠ b → Q (Matrix.transvection a b (c : ResidueClosureWittVectors p))) →
  (∀ a (t : (PrimeFieldClosure p)ˣ), Q (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : PrimeFieldClosure p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : ResidueClosureWittVectors p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : ResidueClosureWittVectors p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g

def WittFrameCompletion : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A] [Fintype σ]
  (w : Matrix σ A (ResidueClosureWittVectors p)), IsFrame2 w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (ResidueClosureWittVectors p)), g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l

def OrbitPointsOfWordEstimates : Prop := FiltrationApproximationLaws → ForAllOddPrimeTorusOrbits fun X => WordCongruenceApproximation X → WordCauchyEstimate X → Nonempty (WittOrbitPoints X)
def OrbitLinesOfOrbitPoints : Prop := FiltrationApproximationLaws → WittMatrixGenerationModPow → WittFrameCompletion →
  ForAllOddPrimeTorusOrbits fun X => Nonempty (WittOrbitPoints X) → Nonempty (WittOrbitLines X)

section Rule
variable [NeZero p] {W : ResidueClosureModel p} {n : ℕ}

def scaleWittColumn {A σ : Type} [DecidableEq A] (l : A) (t : (PrimeFieldClosure p)ˣ) (w : Matrix σ A (ResidueClosureWittVectors p)) : Matrix σ A (ResidueClosureWittVectors p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : PrimeFieldClosure p) * w α k else w α k

def ColumnTorusCompatibility (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n))
    (l : A) (N : GradingRep W.M) : Prop :=
  (∀ a, N.CancelsOnSteps (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (ResidueClosureWittVectors p)) a (t : (PrimeFieldClosure p)ˣ), IsFrame2 w →
    HasGeometricApproximation p (fun D => unitAction2 (N.tor p D (inverseFrobeniusUnit D t)) • ξ Z w a) (ξ Z (scaleWittColumn l t w) a)

structure WittFrameBaseLaws (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a, Uniform2 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → SampleDomain → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (ResidueClosureWittVectors p)) a, Uniform2 (fun ω α => Z α ω) →
    Uniform2 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IsFrame2 w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → ResidueClosureWittVectors p)) a
  hEquivariant : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) a
    (g : finiteRenamingGroup), Uniform2 (fun ω α => Z α ω) → IsFrame2 w → g • ξ Z w a = ξ (fun α => rename2 g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w w' : Matrix σ A (ResidueClosureWittVectors p)) a,
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → (∀ α l, (p : ResidueClosureWittVectors p) ^ n ∣ w α l - w' α l) → ξ Z w a = ξ Z w' a
  lim_mem : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (l : A), Uniform2 (fun ω α => Z α ω) →
    ∃ N, ColumnTorusCompatibility ζ ξ Z l N
  remove_basic_tensor : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → SampleDomain → ZMod (p ^ n)),
    Uniform2 (fun ω α => Z α ω) → Uniform2 (fun ω α => Z' α ω) → ∃ V : B → SampleDomain → ZMod (p ^ n),
      Uniform2 (fun ω α => Sum.elim Z V α ω) ∧ Uniform2 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, ColumnTorusCompatibility ζ ξ (Sum.elim Z V) (.inr b) N ∧ ColumnTorusCompatibility ζ ξ (Sum.elim Z' V) (.inr b) N
  shearMatrix : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : ZMod (p ^ n)),
    α ≠ γ → Uniform2 (fun ω α => E α ω) → (∀ k, level2 (fun j => a (α, j)) (k + i) ≤ level2 (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule

section System
variable [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)

def HasCompatibleColumnGradings (ξ : WittFrameCombination W (m + 1)) : Prop :=
  WittFrameBaseLaws (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ ∧ ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, ColumnTorusCompatibility (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ
        (Function.update (fun k => coordForm ι (basisVector (i k) : LevelVector p m)) l (coordForm ι (∑ k, c k • basisVector (i k) : LevelVector p m))) l N ∧
      N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (∑ k, c k • basisVector (i k) : LevelVector p m)) ∧ N.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) (i l))

def IsAdmissibleFrameCombination (ξ : WittFrameCombination W (m + 1)) : Prop :=
  HasCompatibleColumnGradings S U lam m ξ ∧ WittFrameCombinationLaws (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ (logInner p (indicatorWeight U) (indicatorWeight U))

def RowLevelCompatibility (ok : ∀ {A : Type}, (A → ResidueClosureWittVectors p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : WittFrameCombination W (m + 1)) (compositeMap : WittFrameCombination W (o + 1)), IsAdmissibleFrameCombination S U lam m ξ →
    IsAdmissibleFrameCombination S U lam o compositeMap → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (ResidueClosureWittVectors p)), Uniform2 (fun ω α => Z α ω) → IsFrame2 w → ok (w ()) →
      compositeMap (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) = ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def IsTwoCoordinateTeichmullerRow {A : Type} (w : A → ResidueClosureWittVectors p) : Prop := ∃ (a b : A) (c : ℕ) (t : PrimeFieldClosure p), a ≠ b ∧ w a = 1 ∧
  w b = (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end System

def ForAllAdmissibleSchemes (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}, Scheme2 D → Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ admissibleWindow p → withinBounds p (indicatorWeight U) lam → Q S U lam m

def OrbitLineRenamingCompatibility : Prop := FiltrationApproximationLaws → ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ) (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ)
    (Λ : WittOrbitLines X) (h : finiteRenamingGroup) (g : LinearGroup p m) (v : WittCoordinates3 p) (j : ℕ),
    (∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) → v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 → g.1 (basisVector 0) = basisVector 0 →
    modularAction g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → rename2 h (coordForm ι (basisVector l : LevelVector p m)) = coordForm ι (g.1 (basisVector l))) →
    h • mapFilt hφ (Λ.line v j) = mapFilt hφ (Λ.line (liftedGeneratorAction g v) j)

def FrameGradingsOfOrbitLines : Prop := FiltrationApproximationLaws → OrbitLineRenamingCompatibility → (ForAllOddPrimeTorusOrbits fun X => Nonempty (WittOrbitLines X)) →
  ForAllAdmissibleSchemes fun S U lam m => ∃ ξ, HasCompatibleColumnGradings S U lam m ξ

def ForAllAdmissibleFrameData (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ}, PrimePowerCombination W n → WittFrameCombination W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ), 0 < n → p ≠ 2 →
    IsAdmissibleZeta ζ κ → WittFrameBaseLaws ζ ξ → Q ζ ξ κ

def FrameTransportOfGenerationAndCompletion : Prop := WittMatrixGenerationModPow → WittFrameCompletion → ForAllAdmissibleFrameData fun _ ξ _ => frameTransport ξ
def FrameCombinationLawsOfTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun ζ ξ κ => frameTransport ξ → WittFrameCombinationLaws ζ ξ κ
def FrameContinuityOfCombinationLaws : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun ζ ξ κ => WittFrameCombinationLaws ζ ξ κ → ∀ κ₁ l, PrimePowerCombinationLaws ζ κ κ₁ l → frameContinuityBound ξ l
def TwoCoordinateLevelCompatibility : Prop := FiltrationApproximationLaws → ForAllAdmissibleSchemes fun S U lam m => RowLevelCompatibility S U lam m IsTwoCoordinateTeichmullerRow
def RowCompatibilityOfTwoCoordinate : Prop := ForAllAdmissibleSchemes fun S U lam m => RowLevelCompatibility S U lam m IsTwoCoordinateTeichmullerRow → RowLevelCompatibility S U lam m fun _ => True
def BlockTorusOfLevelCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ _ _ S U lam m => (∀ o, ∃ compositeMap, IsAdmissibleFrameCombination S U lam o compositeMap) →
  (RowLevelCompatibility S U lam m fun _ => True) → ∀ ξ, IsAdmissibleFrameCombination S U lam m ξ →
    blockTorusApproximation (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ (logInner p (indicatorWeight U) (indicatorWeight U))
def RowGramBoundOfBlockTorus : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun ζ ξ κ => frameTransport ξ → WittFrameCombinationLaws ζ ξ κ → blockTorusApproximation ζ ξ κ →
  rowInterpolationGramBound ξ κ
def TwoRowBoundOfRowGramBound : Prop := ForAllAdmissibleFrameData fun ζ ξ κ => WittFrameCombinationLaws ζ ξ κ → rowInterpolationGramBound ξ κ → twoRowInterpolationBound ξ κ
def CorePushforwardPreservation : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (c : Core W) (n : ℕ) (ζ : PrimePowerCombination c.W' n)
  (ξ : WittFrameCombination c.W' n) (κ : ℝ), (WittFrameBaseLaws ζ ξ → WittFrameBaseLaws (pushforwardFrame c ζ) fun Z w a => c.shiftIncrement (ξ Z w a)) ∧
    (blockTorusApproximation ζ ξ κ → blockTorusApproximation (pushforwardFrame c ζ) (fun Z w a => c.shiftIncrement (ξ Z w a)) κ)
def CoreAuxiliaryEstimatesExist : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (c : Core W) (D : WeightedSupportSystem c.W') (S : Scheme2 D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (indicatorWeight U) lam →
    ∃ ξ, AuxiliaryEstimates (pushforwardFrame c (S.primePowerCombination (indicatorWeight U) (m + 1))) ξ (logInner p (indicatorWeight U) (indicatorWeight U)) lam
def ReductionToCoreAuxiliaryEstimates : Prop := CoreAuxiliaryEstimatesExist → combinationSystemExistence

theorem core_auxiliary_estimates_of_orbit_laws (lim : FiltrationApproximationLaws) (cmFieldPropertiesProof : WittMatrixGenerationModPow) (frame : WittFrameCompletion)
    (congr : ForAllOddPrimeTorusOrbits fun X => WordCongruenceApproximation X) (hCongrB : ForAllOddPrimeTorusOrbits fun X => WordCauchyEstimate X) (orbit : OrbitPointsOfWordEstimates)
    (line : OrbitLinesOfOrbitPoints) (reindex2 : OrbitLineRenamingCompatibility) (rule : FrameGradingsOfOrbitLines) (transport : FrameTransportOfGenerationAndCompletion) (additionLawsExistIff : FrameCombinationLawsOfTransport)
    (modulus : FrameContinuityOfCombinationLaws) (leaf : TwoCoordinateLevelCompatibility) (hLeafStep : RowCompatibilityOfTwoCoordinate) (action : BlockTorusOfLevelCompatibility) (saturated_of_lift_base : RowGramBoundOfBlockTorus)
    (fibre : TwoRowBoundOfRowGramBound) (inc : CorePushforwardPreservation) : CoreAuxiliaryEstimatesExist := by
  intro p _ _ W c D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.hScaledBound8; omega
  have lines : ForAllOddPrimeTorusOrbits fun X => Nonempty (WittOrbitLines X) := fun p _ m Ω κ X h =>
    line lim cmFieldPropertiesProof frame p m Ω κ X h (orbit lim p m Ω κ X h (congr p m Ω κ X h) (hCongrB p m Ω κ X h))
  have full : ∀ o, ∃ ξ, IsAdmissibleFrameCombination S U lam o ξ := fun o => by
    obtain ⟨ξ, hξ⟩ := rule lim reindex2 lines p c.W' D S U lam o hU hI ok
    have ex := S.exact hU hI ok (o + 1)
    exact ⟨ξ, hξ, additionLawsExistIff lim p _ _ _ ξ _ o.succ_pos odd ex hξ.1 (transport cmFieldPropertiesProof frame p _ _ _ ξ _ o.succ_pos odd ex hξ.1)⟩
  obtain ⟨ξ, hξ⟩ := full m
  have act : blockTorusApproximation (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ (logInner p (indicatorWeight U) (indicatorWeight U)) :=
    action p c.W' D S U lam m hU hI ok full
      (hLeafStep p c.W' D S U lam m hU hI ok (leaf lim p c.W' D S U lam m hU hI ok)) ξ hξ
  have ex := (S.exact hU hI ok (m + 1)).shiftIncrement c
  have rule' := (inc p W c _ _ ξ (logInner p (indicatorWeight U) (indicatorWeight U))).1 hξ.1.1
  have act' : blockTorusApproximation _ (fun Z w a => c.shiftIncrement (ξ Z w a)) _ := (inc p W c _ _ ξ _).2 act
  have tr : frameTransport fun Z w a => c.shiftIncrement (ξ Z w a) := transport cmFieldPropertiesProof frame p _ _ _ _ _ m.succ_pos odd ex rule'
  have fr := additionLawsExistIff lim p _ _ _ _ _ m.succ_pos odd ex rule' tr
  have hLimRule : rowInterpolationGramBound (fun Z w a => c.shiftIncrement (ξ Z w a)) _ := saturated_of_lift_base lim p _ _ _ _ _ m.succ_pos odd ex rule' tr fr act'
  exact ⟨_, ex, fr, modulus lim p _ _ _ _ _ m.succ_pos odd ex rule' fr _ _ (frame_laws_pushforward c (S.scheme_tensor_admissible ok.pf ok.le)), hLimRule,
    fibre p _ _ _ _ _ m.succ_pos odd ex rule' fr hLimRule, tr, act'⟩

end ArithmeticCore.NumberFields
