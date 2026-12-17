/- Reading edition
Defines Witt coordinate vectors, congruence modulo p powers, Teichmüller word sums,
geometric p-adic approximation, orbit point and orbit line structures, and the hypotheses
linking matrix generation, frame completion and transport.
-/

module

public import P.CoordinateModels.W.WittShearWordProducts
public import P.Zeta.W.WittFrameCombinationInterfaces
public import P.CoordinateModels.D.DigitSplitOutsideOutputs
public import P.CoordinateModels.J.JoinedRaysOfSchemeGenerators
public import P.PrimeCoordinates.W.WeightedSupportSumMomentBounds
public import P.Auxiliary.O.OppositeFiltrationsAndCellSplits

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime]

def inverseFrobenius2 (D : ℕ) (t : PrimeFieldClosure p) : PrimeFieldClosure p := (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).symm t
def inverseFrobeniusUnit2 (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : (PrimeFieldClosure p)ˣ := Units.map (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).symm.toMonoidHom t

def IsControlledLimit (p : ℕ) {L : Type} [CompleteValuedLattice L] (x : ℕ → Filtration2 L) (y : Filtration2 L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ControlledApprox (x D) y (c / (p : ℝ) ^ D)

abbrev WittCoordinateVector (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ WittRing2 p
def WittCoordinateVector.IsPrimitive3 (v : WittCoordinateVector p) : Prop := ∃ l, IsUnit (v l)
def WittCoordinateVector.CompatibleOrder (n : ℕ) (v v' : WittCoordinateVector p) : Prop := ∀ l, (p : WittRing2 p) ^ n ∣ v l - v' l
def liftLevelVector {m : ℕ} (a : LevelVector p m) : WittCoordinateVector p := a.mapRange (fun x => (x.val : WittRing2 p)) (by rw [ZMod.val_zero, Nat.cast_zero])
def liftedGeneratorAction {m : ℕ} (g : LinearGroup p m) (v : WittCoordinateVector p) : WittCoordinateVector p := v.sum fun l x => x • liftLevelVector (g.1 (basisVector l))
def wordSum {m : ℕ} (u : List (LevelVector p m × PrimeFieldClosure p)) : WittCoordinateVector p :=
  (u.map fun l => WittVector.teichmuller p l.2 • liftLevelVector l.1).sum
def inverseFrobeniusWord {m : ℕ} (D : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) : List (LevelVector p m × PrimeFieldClosure p) := u.map fun l => (l.1, inverseFrobenius2 D l.2)

section Abstract
variable {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

def WordCongruenceEstimate : Prop := ∀ u u' : List (LevelVector p m × PrimeFieldClosure p), (∀ l ∈ u, l.1 0 = 0) → (∀ l ∈ u', l.1 0 = 0) →
  (wordSum u).CompatibleOrder (m + 1) (wordSum u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, ControlledApprox (X.scale2 D (inverseFrobeniusWord D u)) (X.scale2 D (inverseFrobeniusWord D u')) (c / (p : ℝ) ^ D)

def WordCauchyEstimate : Prop := ∀ u : List (LevelVector p m × PrimeFieldClosure p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  ControlledApprox (X.scale2 D (inverseFrobeniusWord D u)) (X.scale2 D' (inverseFrobeniusWord D' u)) (c / (p : ℝ) ^ D)

structure OrbitPoints where
  pt : WittCoordinateVector p → Ω.F
  word : ∀ (u : List (LevelVector p m × PrimeFieldClosure p)) w, (∀ l ∈ u, l.1 0 = 0) → (wordSum u).CompatibleOrder (m + 1) w →
    IsControlledLimit p (fun D => X.scale2 D (inverseFrobeniusWord D u)) (pt w)
  move : ∀ (g : LinearGroup p m) (w : WittCoordinateVector p), w 0 = 0 → g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (liftedGeneratorAction g w)
  limit_spec : ∀ a (t : (PrimeFieldClosure p)ˣ) (w : WittCoordinateVector p), a ≠ 0 → w 0 = 0 →
    IsControlledLimit p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit2 D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * w a)))

structure OrbitLines extends OrbitPoints X where
  line : WittCoordinateVector p → ℕ → Ω.F
  congr : ∀ (v v' : WittCoordinateVector p) j, v 0 = 0 → v' 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 → v.CompatibleOrder (m + 1) v' →
    line v j = line v' j
  int : ∀ (a : LevelVector p m) j, a 0 = 0 → IsPrimitive2 a → j ≤ m + 1 → line (liftLevelVector a) j = X.ζ (linearCombo a j)
  fixedLine : ∀ (g : LinearGroup p m) (v : WittCoordinateVector p) j, v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 → g.1 (basisVector 0) = basisVector 0 →
    modularAction g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (liftedGeneratorAction g v) j
  unitScale2 : ∀ a (t : (PrimeFieldClosure p)ˣ) (v : WittCoordinateVector p) j, a ≠ 0 → v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 →
    IsControlledLimit p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit2 D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) j)
  swap : ∀ (g : LinearGroup p m) (i : ℕ) (v : WittCoordinateVector p) j, v 0 = 0 → v i = 0 → v.IsPrimitive3 → j ≤ m + 1 →
    (∀ l, g.1 (basisVector l) = basisVector (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  overLine : ∀ (v : WittCoordinateVector p) j, v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 → X.Over {N | compatibleAt 1 0 N} (line v j)
  val_sup_add_val_inf2 : ∀ (v : WittCoordinateVector p) j, v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 →
    (line v j ⊞₂ X.ζ (linearCombo (basisVector 0) (m + 1 - j))) ⊞₂ X.ζ (toFamily2 (basisVector 0)) = pt ((p : WittRing2 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (toFamily2 (basisVector 0))
end Abstract

def ForOddPrimeTorusOrbits (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ}, TorusOrbits m Ω κ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ), p ≠ 2 → Q X

def ControlledLimitLaws : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, ControlledApprox (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, IsControlledLimit p x y) ∧
  (∀ y y', IsControlledLimit p x y → IsControlledLimit p x y' → y = y') ∧
  ∀ (y y' : M.F) (c : ℝ), M.mass2 = 1 → 0 ≤ c → ControlledApprox y y' c → dist y y' ≤ c

def WittMatrixGenerationModPow : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A] [DecidableEq A]
  (Q : Matrix A A (WittRing2 p) → Prop), (∀ a b (c : ℤ), a ≠ b → Q (Matrix.transvection a b (c : WittRing2 p))) →
  (∀ a (t : (PrimeFieldClosure p)ˣ), Q (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : PrimeFieldClosure p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : WittRing2 p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : WittRing2 p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g

def DetOneFrameExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A] [Fintype σ]
  (w : Matrix σ A (WittRing2 p)), HasIndependentResidueRows w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (WittRing2 p)), g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l

def OrbitPointsOfWordEstimates : Prop := ControlledLimitLaws → ForOddPrimeTorusOrbits fun X => WordCongruenceEstimate X → WordCauchyEstimate X → Nonempty (OrbitPoints X)
def OrbitLineExtension : Prop := ControlledLimitLaws → WittMatrixGenerationModPow → DetOneFrameExtension →
  ForOddPrimeTorusOrbits fun X => Nonempty (OrbitPoints X) → Nonempty (OrbitLines X)

section Rule
variable [NeZero p] {W : ResidueClosureModel p} {n : ℕ}

def scaleTeichmullerColumn {A σ : Type} [DecidableEq A] (l : A) (t : (PrimeFieldClosure p)ˣ) (w : Matrix σ A (WittRing2 p)) : Matrix σ A (WittRing2 p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : PrimeFieldClosure p) * w α k else w α k

def IsCompatibleCoordinateGrading (ζ : PrimePowerCombination W n) (ξ : WittMatrixFiltrationFamily W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n))
    (l : A) (N : GradingRep W.M) : Prop :=
  (∀ a, N.CancelsOnSteps (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittRing2 p)) a (t : (PrimeFieldClosure p)ˣ), HasIndependentResidueRows w →
    IsControlledLimit p (fun D => unitAction2 (N.tor p D (inverseFrobeniusUnit2 D t)) • ξ Z w a) (ξ Z (scaleTeichmullerColumn l t w) a)

structure IsFrameExtension (ζ : PrimePowerCombination W n) (ξ : WittMatrixFiltrationFamily W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a, Uniform2 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → SampleDomain → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittRing2 p)) a, Uniform2 (fun ω α => Z α ω) →
    Uniform2 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → HasIndependentResidueRows w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → WittRing2 p)) a
  hEquivariant : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p)) a
    (g : finiteRenamingGroup), Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → g • ξ Z w a = ξ (fun α => rename2 g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w w' : Matrix σ A (WittRing2 p)) a,
    Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → (∀ α l, (p : WittRing2 p) ^ n ∣ w α l - w' α l) → ξ Z w a = ξ Z w' a
  limit_spec : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (l : A), Uniform2 (fun ω α => Z α ω) →
    ∃ N, IsCompatibleCoordinateGrading ζ ξ Z l N
  remove_basic_tensor : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → SampleDomain → ZMod (p ^ n)),
    Uniform2 (fun ω α => Z α ω) → Uniform2 (fun ω α => Z' α ω) → ∃ V : B → SampleDomain → ZMod (p ^ n),
      Uniform2 (fun ω α => Sum.elim Z V α ω) ∧ Uniform2 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, IsCompatibleCoordinateGrading ζ ξ (Sum.elim Z V) (.inr b) N ∧ IsCompatibleCoordinateGrading ζ ξ (Sum.elim Z' V) (.inr b) N
  shearMatrix : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : ZMod (p ^ n)),
    α ≠ γ → Uniform2 (fun ω α => E α ω) → (∀ k, level2 (fun j => a (α, j)) (k + i) ≤ level2 (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule

section System
variable [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)

def IsSchemeCombination (ξ : WittMatrixFiltrationFamily W (m + 1)) : Prop :=
  IsFrameExtension (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ ∧ ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, IsCompatibleCoordinateGrading (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ
        (Function.update (fun k => coordForm ι (basisVector (i k) : LevelVector p m)) l (coordForm ι (∑ k, c k • basisVector (i k) : LevelVector p m))) l N ∧
      N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (∑ k, c k • basisVector (i k) : LevelVector p m)) ∧ N.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) (i l))

def IsLawfulSchemeCombination (ξ : WittMatrixFiltrationFamily W (m + 1)) : Prop :=
  IsSchemeCombination S U lam m ξ ∧ IsCompatibleWittMatrixExtension (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ (logInner p (indicatorWeight U) (indicatorWeight U))

def LevelRestrictionForRows (ok : ∀ {A : Type}, (A → WittRing2 p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : WittMatrixFiltrationFamily W (m + 1)) (compositeMap : WittMatrixFiltrationFamily W (o + 1)), IsLawfulSchemeCombination S U lam m ξ →
    IsLawfulSchemeCombination S U lam o compositeMap → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittRing2 p)), Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → ok (w ()) →
      compositeMap (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) = ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def IsElementaryTeichmullerRow {A : Type} (w : A → WittRing2 p) : Prop := ∃ (a b : A) (c : ℕ) (t : PrimeFieldClosure p), a ≠ b ∧ w a = 1 ∧
  w b = (p : WittRing2 p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end System

def ForAdmissibleSchemes (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}, Scheme2 D → Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ admissibleWindow p → withinBounds p (indicatorWeight U) lam → Q S U lam m

def RenamingLineCompatibility2 : Prop := ControlledLimitLaws → ForAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ) (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ)
    (Λ : OrbitLines X) (h : finiteRenamingGroup) (g : LinearGroup p m) (v : WittCoordinateVector p) (j : ℕ),
    (∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) → v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 → g.1 (basisVector 0) = basisVector 0 →
    modularAction g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → rename2 h (coordForm ι (basisVector l : LevelVector p m)) = coordForm ι (g.1 (basisVector l))) →
    h • mapFilt hφ (Λ.line v j) = mapFilt hφ (Λ.line (liftedGeneratorAction g v) j)

def SchemeCombinationExistenceOfOrbitLines : Prop := ControlledLimitLaws → RenamingLineCompatibility2 → (ForOddPrimeTorusOrbits fun X => Nonempty (OrbitLines X)) →
  ForAdmissibleSchemes fun S U lam m => ∃ ξ, IsSchemeCombination S U lam m ξ

def ForAdmissibleFrameCombinations (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ}, PrimePowerCombination W n → WittMatrixFiltrationFamily W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittMatrixFiltrationFamily W n) (κ : ℝ), 0 < n → p ≠ 2 →
    IsAdmissibleZeta ζ κ → IsFrameExtension ζ ξ → Q ζ ξ κ

def FrameTransportOfMatrixLaws : Prop := WittMatrixGenerationModPow → DetOneFrameExtension → ForAdmissibleFrameCombinations fun _ ξ _ => frameTransport ξ
def CombinationLawsOfFrameTransport : Prop := ControlledLimitLaws → ForAdmissibleFrameCombinations fun ζ ξ κ => frameTransport ξ → IsCompatibleWittMatrixExtension ζ ξ κ
def ElementaryRowLevelRestriction : Prop := ControlledLimitLaws → ForAdmissibleSchemes fun S U lam m => LevelRestrictionForRows S U lam m IsElementaryTeichmullerRow
def LevelRestrictionOfElementaryRows : Prop := ForAdmissibleSchemes fun S U lam m => LevelRestrictionForRows S U lam m IsElementaryTeichmullerRow → LevelRestrictionForRows S U lam m fun _ => True
end ZetaTheory.WittFrameConstruction
