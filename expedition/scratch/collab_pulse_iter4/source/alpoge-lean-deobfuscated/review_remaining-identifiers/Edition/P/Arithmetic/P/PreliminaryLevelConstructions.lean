/- Reading edition
Defines parameter conditions, level functions, cut-three-point splitting structures,
shifted cuts, eigenpredicates, translated copies, imported chains of boxes and translation
stability predicates used in the preliminary construction stage.
-/

import P.PrimeCoordinates.T.ThreePointTowerShiftEstimates
import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates
import P.PrimeCoordinates.I.IteratedGrowthFunctionLifts

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

structure CutParameters (p n : ℕ) (l θ R : ℝ≥0) (t J : ℝ) : Prop where
  seven_le_p : 7 ≤ p
  sum : θ + R = 3 * l
  le : θ ≤ 2 * l ∧ l ≤ R ∧ R ≤ 2 * l
  partitionEntropy : n * Real.log p ≤ t ^ 2 ∧ 4 ≤ t ∧ t ^ 2 ≤ J
  conditionalEntropy_le_error_bound : 16 * l * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {j : ℕ}

def pre (c : ℝ≥0) (x : LevelFunction W j) : LevelFunction W (j + 1) := fun L => c • partitionValue W (basePDigit p 0 ∘ L) ⊞₂ x (down3 p j ∘ L)
def prependedLevel {D : WeightedSupportSystem W} {η l : ℝ} (L : OrderedLevels D η l) : ℕ → ∀ j, LevelFunction W j
  | i + 1, j + 1 => prependDigit (prependedLevel L i j)
  | _, j => L.G j
structure ThreePointSplit (l θ R : ℝ≥0) (t : ℝ) (x : LevelFunction W (j + 1)) (x' : LevelFunction W j) (q : LevelFunction W (j + 1)) :
    Prop where
  symmetric2 : EquivariantPolarFamily x ∧ EquivariantPolarFamily x' ∧ EquivariantPolarFamily q
  le : Le x (partitionValue W) ∧ Le x' (partitionValue W) ∧ Le q fun E => R • partitionValue W E
  split : ∀ {Δ : Type} A₁ A₂ (Z : SampleDomain → Δ) (c : Fin 3 → W.M.F), Uniform2 (pair2 A₁ A₂) →
      Indep (pair2 A₁ A₂) Z → (∀ v, Invariant2 Z (c v)) →
    dist (cutThreePointAtSix θ fun v => (l • x (linearCombo A₁ A₂ (sampleDegrees v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ c v)
      ((q (linearCombo A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ cutThreePointAtSix θ c) ^ 2 ≤
          20 * l * t * norm2 (fixedProj (cutThreePointAtSix θ c))
def shiftedThreePointCut (θ : ℝ≥0) (y : LevelFunction W (j + 1)) (y' : LevelFunction W j) (E E₂ : SampleDomain → ZMod (p ^ (j + 1))) : W.M.F :=
  cutThreePointAtSix θ fun v => y (linearCombo E E₂ ((sampleDegrees v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂
def isProjectedCut (θ : ℝ≥0) (y : LevelFunction W (j + 1)) (y' : LevelFunction W j) (y₄ : LevelFunction W (j + 1)) : Prop :=
  Eqv y₄ ∧ ∀ E E₂, Uniform2 (pair2 E E₂) → y₄ E = stabilizerProj E (shiftedThreePointCut θ y y' E E₂)

section Source
variable {Δ : Type} {Q : ℕ} [NeZero Q] (Z : SampleDomain → Δ) (x : Δ → ZMod Q) (a : W.M.F)
structure ShiftModelParameters (j : ℕ) (m J : ℝ) : Prop where
  loc : Loc Z
  exists_uniform_multiplier_of_lifts : Uniform2 (x ∘ Z)
  fix : Invariant2 Z a
  size : 2 * (p : ℝ) ^ j ≤ m ∧ m * J ^ 5 ≤ Q ∧ Real.log Q ≤ J
def projectedShift2 (l : ℝ≥0) (V : SampleDomain → ℤ) : W.M.F := stabilizerProj V (a ⊞₂ l • partitionValue W (shift2 (x ∘ Z) V))
def isShiftModel (l : ℝ≥0) (Y : LevelFunction W j) : Prop :=
  Eqv Y ∧ ∀ E, Uniform2 E → Indep E Z → Y E = projectedShift2 Z x a l (lift2 E)
def IsEigen {Γ : Type} (J : ℝ) (T : SampleDomain → Γ) (S : Γ → ℤ) (g : RenamingGroup) : Prop :=
  rename2 g T = T ∧ prob (fun ω => rename2 g (x ∘ Z) ω ≠ shift2 (x ∘ Z) (S ∘ T) ω) ≤ J⁻¹ ^ 3
def ApproxPrimeShift (j : ℕ) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : SampleDomain → Γ) (S : Γ → ℤ), Indep T Z →
  (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (T ω)) → ∃ g, IsEigen Z x J T S g ∧ dist (g • a) a ≤ d
def approxShiftWithLevel (q : LevelFunction W j) (m J d : ℝ) : Prop :=
  ∀ {Γ : Type} (T : SampleDomain → Γ) (S : Γ → ℤ), Indep T Z → (∀ ω, |(S (T ω) : ℝ)| ≤ m) →
  Uniform2 (project2 (p ^ j) (S ∘ T)) → ∃ g, IsEigen Z x J T S g ∧
      dist (g • a ⊞₂ q (project2 _ (S ∘ T))) (a ⊞₂ q (project2 _ (S ∘ T))) ≤ d
def Lower (r : LevelFunction W j) (d : ℝ) : Prop := ApproxShiftInvariant d r Z (fun z => ((x z).val : ZMod (p ^ j))) a
end Source

def scaledLevelSum {D : WeightedSupportSystem W} {η l : ℝ} (L : OrderedLevels D η l) (n : ℕ) (E : SampleDomain → Fin n → ZMod (p ^ n)) :
    W.M.F :=
  coneSum Finset.univ fun i : Fin n => lowerScaleNN η l • (L.G (n - i)).up n fun ω => E ω i
structure ImportedChain (n : ℕ) (q : ℕ → ℕ) where
  idx : ℕ → ℕ
  box : ∀ i : Fin n, Box (q i) (q (i + 1))
  top_and_neg_decomposition : ∀ i : Fin n, (box i).firstIndex = idx i ∧ (box i).secondIndex = idx (i + 1)
abbrev ImportedChain.X {n q} (c : ImportedChain n q) (i : ℕ) : SampleDomain → ZMod (q i) := coord2 (q i) (c.idx i)
abbrev ImportedChain.name {n q} (c : ImportedChain n q) (i : ℕ) : CoordSlot := digitIndex (q i) (c.idx i)
def RationalPairAbove {D : WeightedSupportSystem W} {η l : ℝ} (L : OrderedLevels D η l) {n q} (c : ImportedChain n q) (I : Finset CoordSlot)
    (δ : ℝ) (u : W.M.F) : Prop :=
  ∀ E : SampleDomain → Fin n → ZMod (p ^ n), Uniform2 E → Indep E (restrictTo I) →
    dist (scaledLevelSum L n (fun ω i => E ω i + project2 _ (lift2 (c.X i)) ω) ⊞₂ u) (scaledLevelSum L n E ⊞₂ u) ≤ δ

end ArithmeticCore.E.Admissible9
