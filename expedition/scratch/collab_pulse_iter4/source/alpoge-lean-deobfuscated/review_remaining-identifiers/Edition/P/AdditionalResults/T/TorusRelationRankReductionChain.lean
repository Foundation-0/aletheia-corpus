/- Reading edition
Defines monomials, relation lattices, germ transcendence degrees and height data for
sequences of algebraic points, then states the reduction steps and combines them to derive
finiteness statements for anomalous torus subvarieties.
-/

import Mathlib
import P.AdditionalResults.U.UnitEquationBoundsAndPrimeDefect
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.U.UltrapowerModularRankReduction
import P.AdditionalResults.M.ModularPointCountReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TorusUnlikelyIntersections

open Filter NumberField IsDedekindDomain ModularFiniteness.Z ModularUnlikelyIntersections CyclicIsogenyBounds

noncomputable section

def minorDet3 {F ι : Type} [Field F] [Fintype ι] (a : ι → ℤ) (x : ι → F) : F := ∏ i, x i ^ a i

theorem finMonomial_eq_monomial {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : laurentMonomial a x = minorDet3 a x := rfl

def scale2 {F ι κ : Type} [Field F] [Fintype ι] (b : κ → ι → ℤ) (x : ι → F) : κ → F := fun l => minorDet3 (b l) x

def arithmeticSubgroup {F ι : Type} [Field F] (x : ι → F) : Prop := ∀ i, x i ≠ 0

def logBalancedWordCount {F ι : Type} [Field F] [Fintype ι] (x : ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | minorDet3 a x = 1}

def constantRelationLattice (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∃ c : C, algebraMap C F c = minorDet3 a x}

def eventualRelationLattice {F ι : Type} [Field F] [Fintype ι] (x : ℕ → ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, minorDet3 a (x m) = 1}

def eventualConstantRelationLattice (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ℕ → ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = minorDet3 a (x m)}

abbrev latticeRank {ι : Type} (L : Submodule ℤ (ι → ℤ)) : ℕ := Module.finrank ℤ L

def latticeSpan (C : Type) [Field C] {ι : Type} (L : Submodule ℤ (ι → ℤ)) : Submodule C (ι → C) :=
  Submodule.span C ((fun (a : ι → ℤ) (i : ι) => ((a i : ℤ) : C)) '' (L : Set (ι → ℤ)))

def rangeTrDeg (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ι → F) : ℕ :=
  (ModularFiniteness.growthRate C (Set.range x)).toNat

def intStep {F ι : Type} (x : ℕ → ι → F) : ι → ModularFiniteness.Z.Germs F := fun i => Germ.ofFun fun m => x m i

instance germCharZero (F : Type) [Field F] [CharZero F] : CharZero (ModularFiniteness.Z.Germs F) :=
  charZero_of_injective_ringHom
    (RingHom.injective ((Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F) : F →+* ModularFiniteness.Z.Germs F))

abbrev germAlgebra6 (C F : Type) [Field C] [Field F] [Algebra C F] : Algebra (ModularFiniteness.Z.Germs C) (ModularFiniteness.Z.Germs F) :=
  (germMap (algebraMap C F)).toAlgebra

def germTrDeg2 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ℕ → ι → F) : ℕ :=
  letI := germAlgebra6 C F
  rangeTrDeg (ModularFiniteness.Z.Germs C) (intStep x)

def noSmallOrthogonalVector {F ι : Type} [Field F] [Fintype ι] (x : ι → F) (L : ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ (L : ℤ)) → (∀ a ∈ logBalancedWordCount x, a ⬝ᵥ e = 0) → e = 0

def totalAffineHeight {F ι : Type} [Field F] [CharZero F] [Fintype ι] (x : ι → F) : ℝ := ∑ i, affineHeight2 (x i)

abbrev absoluteGaloisGroup2 : Type := AlgNumbers ≃ₐ[ℚ] AlgNumbers

def powAct {F ι : Type} [Field F] [Algebra ℚ F] (σ : F ≃ₐ[ℚ] F) (x : ι → F) : ι → F := fun i => σ (x i)

def degree4 {F ι : Type} [Field F] [Algebra ℚ F] (x : ι → F) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

def HasBoundedAlgCoords {n : ℕ} (x : ℕ → Fin n → AlgNumbers) (m : ℕ) : ℕ := degree4 (x m) + 2

def UnlikelyIntersectionBound (n : ℕ) : Prop :=
  ∀ x : ℕ → Fin n → AlgNumbers, (∀ m, arithmeticSubgroup (x m)) → eventualRelationLattice x = ⊥ → ∀ᶠ m in hyp, latticeRank (logBalancedWordCount (x m)) ≤ rangeTrDeg ℚ (intStep x)

def satisfiesSubtorusInequality {n : ℕ} (x : ℕ → Fin n → AlgNumbers) : Prop :=
  ∀ (k : ℕ) (b : Fin k → Fin n → ℤ), k < n → LinearIndependent ℤ b →
    ∀ᶠ m in hyp, rangeTrDeg ℚ (intStep x) + k <
      rangeTrDeg ℚ (intStep fun m => scale2 b (x m)) + latticeRank (Submodule.span ℤ (Set.range b) ⊔ logBalancedWordCount (x m))

def hBOne : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [Algebra C F] [Fintype ι],
    (∀ x : ι → F, arithmeticSubgroup x → ∀ a b : ι → ℤ, minorDet3 (a + b) x = minorDet3 a x * minorDet3 b x ∧ minorDet3 a x ≠ 0 ∧
      (∀ r : ℤ, minorDet3 (r • a) x = minorDet3 a x ^ r) ∧ (a ∈ logBalancedWordCount x ↔ minorDet3 a x = 1) ∧
      (a ∈ constantRelationLattice C x ↔ ∃ c : C, algebraMap C F c = minorDet3 a x)) ∧
    ∀ x : ℕ → ι → F, (∀ m, arithmeticSubgroup (x m)) →
      (∀ a, a ∈ eventualRelationLattice x ↔ ∀ᶠ m in hyp, minorDet3 a (x m) = 1) ∧
      (∀ a, a ∈ eventualConstantRelationLattice C x ↔ ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = minorDet3 a (x m)) ∧
      (∀ᶠ m in hyp, eventualRelationLattice x ≤ logBalancedWordCount (x m)) ∧ (∀ᶠ m in hyp, eventualConstantRelationLattice C x ≤ constantRelationLattice C (x m)) ∧
      arithmeticSubgroup (intStep x) ∧ ∀ a, minorDet3 a (intStep x) = Germ.ofFun fun m => minorDet3 a (x m)

def hMonoParams : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule ℤ (ι → ℤ)),
    latticeRank (B ⊔ L) + latticeRank (B ⊓ L) = latticeRank B + latticeRank L ∧
    (∃ b : Fin (latticeRank B) → ι → ℤ, LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = B) ∧
    (∃ J : Finset ι, J.card + latticeRank B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ latticeRank B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → ℤ, (r : ℤ) • a ∈ B) ∧
    (∀ q : ℤ, q ≠ 0 → (∀ a ∈ L, q • a ∈ B) → latticeRank L ≤ latticeRank B) ∧
    ∀ (κ : Type) [Fintype κ] (a : κ → ι → ℤ),
      (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      ∃ T : Finset κ, latticeRank (B ⊔ L) ≤ T.card + latticeRank B ∧ ∀ (C : Type) [Field C] [CharZero C] (lam : κ → C),
        (∑ l ∈ T, lam l • fun i => ((a l i : ℤ) : C)) ∈ latticeSpan C B → ∀ l ∈ T, lam l = 0

def hInitialBound3 : Prop :=
  ∀ (α : Type) (O : ℕ → Set α) (P : ℕ → ℕ → α → Prop), (∀ m, (O m).Nonempty) →
    (∀ s : ℕ → α, (∀ m, s m ∈ O m) → ∃ t, ∀ᶠ m in hyp, P t m (s m)) →
      ∃ t0, ∀ᶠ m in hyp, ∀ s ∈ O m, ∃ t ≤ t0, P t m s

def SubstitutionDerivativeSystem : Prop :=
  (∀ (C E E' ι : Type) [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E'] [Fintype ι]
    (x : ι → E) (y : ι → E'),
    (∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) → rangeTrDeg C y ≤ rangeTrDeg C x) ∧
  (∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι] [Fintype κ]
    (x : ι → E) (y : ι → E') (b : κ → ι → ℤ), arithmeticSubgroup x → arithmeticSubgroup y →
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      rangeTrDeg ℚ (scale2 b x) = rangeTrDeg ℚ (scale2 b y) ∧ rangeTrDeg ℚ x = rangeTrDeg ℚ y) ∧
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, scale2 b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      rangeTrDeg C (Sum.elim p y) + rangeTrDeg ℚ (scale2 b y) ≤ rangeTrDeg C p + rangeTrDeg ℚ y) ∧
  ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = rangeTrDeg C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i)

def HeightProperties2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F],
    (∀ u v : F, 0 ≤ affineHeight2 u ∧ affineHeight2 (u * v) ≤ affineHeight2 u + affineHeight2 v ∧ affineHeight2 (u / v) ≤ affineHeight2 u + affineHeight2 v ∧
      affineHeight2 (u - 1) ≤ affineHeight2 u + 1 ∧ ∀ r : ℤ, affineHeight2 (u ^ r) = |(r : ℝ)| * affineHeight2 u) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (G : MvPolynomial ι ℤ),
      affineHeight2 (MvPolynomial.aeval y G) ≤ G.totalDegree * totalAffineHeight y + CyclicIsogenyBounds.G.mvPolynomialCoeffNorm G) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (a : ι → ℤ) (T : ℝ), (∀ i, |(a i : ℝ)| ≤ T) →
      affineHeight2 (minorDet3 a y) ≤ T * totalAffineHeight y) ∧
    ∀ (n : ℕ) (y : Fin n → F) (a : Fin n → ℤ) (H : ℝ) (Q : ℕ), arithmeticSubgroup y → (∀ i, affineHeight2 (y i) ≤ H) → a ≠ 0 →
      minorDet3 a y = 1 → 1 ≤ Q →
      (∃ b : Fin n → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ n) ∧ (∀ j, a j = 0 → b j = 0) ∧
        affineHeight2 (minorDet3 b y) ≤ n * H / Q) ∧
      (50 * (n : ℝ) * H * (degree4 y : ℝ) ^ 3 < Q → ∃ c : Fin n → ℤ, c ≠ 0 ∧ minorDet3 c y = 1 ∧
        (∀ j, |c j| ≤ 2 * (degree4 y : ℤ) ^ 2 * (Q : ℤ) ^ n) ∧ ∀ j, a j = 0 → c j = 0)

def SmallBasisLemma : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (Fin n → ℤ)) (T : ℕ), 1 ≤ T →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ ∀ j, |b j| ≤ (T : ℤ)) →
    (∃ b : Fin n → Fin n → ℤ, (∀ l, b l ∈ L) ∧ (∀ l j, |b l j| ≤ (T : ℤ)) ∧
      ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) ∧
    (latticeRank L < n → ∃ e : Fin n → ℤ, e ≠ 0 ∧ (∀ j, |e j| ≤ (T : ℤ) ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

def AuxiliaryHypothesis : Prop :=
  ∀ (n : ℕ) (x : Fin n → AlgNumbers), (Set.range fun σ : absoluteGaloisGroup2 => powAct σ x).Finite ∧
    (Set.range fun σ : absoluteGaloisGroup2 => powAct σ x).ncard = degree4 x ∧ 1 ≤ degree4 x ∧
    ∀ σ : absoluteGaloisGroup2, logBalancedWordCount (powAct σ x) = logBalancedWordCount x ∧ degree4 (powAct σ x) = degree4 x ∧ (∀ i, affineHeight2 (powAct σ x i) = affineHeight2 (x i)) ∧
      ∀ a, minorDet3 a (powAct σ x) = σ (minorDet3 a x)

def ResiduePowerLifting : Prop :=
  ∀ (C F κ : Type) [Field C] [Field F] [CharZero C] [Algebra C F] (y : κ → F),
    AlgebraicIndependent C y → ∀ v : κ → F, ∃ δ : Derivation C F F, ∀ k, δ (y k) = v k

def uniformDimensionWitnessBound : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ι → F) (γ : ι → C) (w : F), arithmeticSubgroup η →
    (∀ δ : Derivation C F F, δ w = ∑ i, γ i • (δ (η i) / η i)) → γ ∈ latticeSpan C (constantRelationLattice C η)

def DerivationTrDegBound : Prop :=
  ∀ (C F ι L Z : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    [Fintype L] [Fintype Z] (Δ : Set (Derivation C F F)) (η : ι → F) (c : L → ι → C) (w : L → F)
    (D : Z → Derivation C F F) (finiteIndex : Z → ι), arithmeticSubgroup η →
    (∀ f : F, (∀ δ ∈ Δ, δ f = 0) → ∃ a : C, algebraMap C F a = f) →
    (∀ lam : L → C, (∑ l, lam l • c l) ∈ latticeSpan C (constantRelationLattice C η) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, c l i • (δ (η i) / η i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (η (finiteIndex k')) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ rangeTrDeg C (Sum.elim η w)

def boundedThetaComparisonData : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ℕ → ι → F), (∀ m, arithmeticSubgroup (η m)) →
      ∀ᶠ m in hyp, latticeRank (constantRelationLattice C (η m)) + rangeTrDeg C (η m) ≤ latticeRank (eventualConstantRelationLattice C η) + germTrDeg2 C η

def LogDerivativeLatticeStep : Prop := hBOne → SubstitutionDerivativeSystem → ResiduePowerLifting → uniformDimensionWitnessBound
def DerivationBoundStep : Prop := SubstitutionDerivativeSystem → uniformDimensionWitnessBound → DerivationTrDegBound
def GermRankBoundStep : Prop := hBOne → hMonoParams → SubstitutionDerivativeSystem → ResiduePowerLifting → DerivationTrDegBound → boundedThetaComparisonData

def errorSubspace {n : ℕ} (x : ℕ → Fin n → AlgNumbers) : Prop := 0 < n ∧ (∀ m, arithmeticSubgroup (x m)) ∧ eventualRelationLattice x = ⊥ ∧ satisfiesSubtorusInequality x

def hSqLeCube : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgNumbers), (∀ k < n, UnlikelyIntersectionBound k) → (∀ m, arithmeticSubgroup (x m)) → eventualRelationLattice x = ⊥ →
    (∀ᶠ m in hyp, rangeTrDeg ℚ (intStep x) < latticeRank (logBalancedWordCount (x m))) → errorSubspace x

def ConjugationEstimates : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgNumbers), errorSubspace x → (∀ σ : ℕ → absoluteGaloisGroup2, errorSubspace fun m => powAct (σ m) (x m)) ∧
    ∀ L : ℕ, ∀ᶠ m in hyp, noSmallOrthogonalVector (x m) L

def hCubeMul : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgNumbers), errorSubspace x → ∀ B : Submodule ℤ (Fin n → ℤ), latticeRank B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin k) ℤ), (∀ l, b l ∈ B) ∧ (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (scale2 b (x m)) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (scale2 b (x m)) (g i) * minorDet3 (α i) (x m) = 0

def CounterexampleSetupStep : Prop := hBOne → hMonoParams → hSqLeCube
def CounterexampleStabilityStep : Prop := hBOne → hMonoParams → SubstitutionDerivativeSystem → AuxiliaryHypothesis → ConjugationEstimates
def MonomialRelationStep : Prop := hBOne → hMonoParams → SubstitutionDerivativeSystem → hCubeMul

abbrev firstStageValue : Type := FractionRing (PowerSeries ℂ)

def toFractionSeries {ι : Type} (f : ι → PowerSeries ℂ) : ι → firstStageValue := fun i => algebraMap (PowerSeries ℂ) firstStageValue (f i)

def IsExpSolutionSystem {k c : ℕ} (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) : Prop :=
  (∀ j, PowerSeries.derivative (R := ℂ) (η j) = PowerSeries.derivative (R := ℂ) (W j) * η j) ∧
    (∃ j, PowerSeries.derivative (R := ℂ) (W j) ≠ 0) ∧
    ∀ l l', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      MvPolynomial.aeval ![∑ j, a l j • W j, ∑ j, a l' j • W j] H = 0

def PointMorphisms : Prop :=
  ∀ (k c : ℕ) (pr : Fin 0 → Fin 0 × Fin 0) (generators6 : Finset (MvPolynomial (ModularFiniteness.PointCountReduction.FinSumIndex 0 k) ℂ))
    (a : Fin c → Fin k → ℤ) (p : ModularFiniteness.PointCountReduction.FinSumIndex 0 k → ℂ), ModularFiniteness.PointCountReduction.hasAtypicalDeformation pr generators6 a p →
      ∃ η W : Fin k → PowerSeries ℂ, IsExpSolutionSystem a η W ∧
        (∀ j, PowerSeries.constantCoeff (η j) = ModularFiniteness.F.hIdem4 (p (Sum.inr j))) ∧
        ∀ G ∈ generators6, MvPolynomial.aeval (Sum.elim Fin.elim0 η) G = 0

def isTorusLimitWitness {k : ℕ} (L : Submodule ℤ (Fin k → ℤ)) (y : Fin k → ℂ) (η : Fin k → firstStageValue) : Prop :=
  latticeRank (constantRelationLattice ℂ η) < k ∧ latticeRank (constantRelationLattice ℂ η ⊔ L) ≤ latticeRank (constantRelationLattice ℂ η) + rangeTrDeg ℂ η ∧
    ∀ b ∈ constantRelationLattice ℂ η, minorDet3 b η = algebraMap ℂ firstStageValue (minorDet3 b y)

def hTwoLeC : Prop :=
  ∀ (k c : ℕ) (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) (L : Submodule ℤ (Fin k → ℤ)),
    IsExpSolutionSystem a η W → (∀ j, PowerSeries.constantCoeff (η j) ≠ 0) →
    (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      isTorusLimitWitness L (fun j => PowerSeries.constantCoeff (η j)) (toFractionSeries η)

def HasConjugateSpecialization2 {n : ℕ} (x : ℕ → Fin n → AlgNumbers) : Prop :=
  ∃ (σ : ℕ → absoluteGaloisGroup2) (η : ℕ → Fin n → firstStageValue), (∀ m, arithmeticSubgroup (η m)) ∧
    (∀ G : MvPolynomial (Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (η m) G = 0) ∧
    ∀ᶠ m in hyp, isTorusLimitWitness (logBalancedWordCount (x m)) (fun j => ((powAct (σ m) (x m) j : AlgNumbers) : ℂ)) (η m)

def FieldEmbeddingTransfer : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgNumbers), errorSubspace x → (∃ j : ℕ, ∀ᶠ m in hyp, totalAffineHeight (x m) ≤ (HasBoundedAlgCoords x m : ℝ) ^ j) → HasConjugateSpecialization2 x

def DiagonalAbsoluteValueEstimates : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → AlgNumbers), errorSubspace x → HasConjugateSpecialization2 x → False

def PowerSeriesLimitStep : Prop := hBOne → hMonoParams → SubstitutionDerivativeSystem → DerivationTrDegBound → hTwoLeC
def LimitConstructionStep : Prop := hBOne → HeightProperties2 → SmallBasisLemma → AuxiliaryHypothesis → PointMorphisms → hTwoLeC → ModularFiniteness.PointCountReduction.atypicalPointCount → FieldEmbeddingTransfer
def LimitContradictionStep : Prop := hBOne → hMonoParams → SubstitutionDerivativeSystem → AuxiliaryHypothesis → boundedThetaComparisonData → DiagonalAbsoluteValueEstimates

def BadPrimeLogBound (F : Type) [Field F] [NumberField F] {ι : Type} (y : ι → F) (θ : ℝ) : Prop :=
  ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ∃ i, v.valuation F (y i) ≠ 1) →
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * θ

def hasSmallConjugateRatioMonomial {F : Type} [Field F] [CharZero F] {n : ℕ} (u : Fin n → F) (θ : ℝ) : Prop :=
  ∀ σ : F ≃ₐ[ℚ] F, powAct σ u ≠ u → ∃ b : Fin n → ℤ, minorDet3 b (powAct σ u / u) ≠ 1 ∧ affineHeight2 (minorDet3 b (powAct σ u / u)) ≤ θ

def hMulBound6 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (n Q : ℕ) (u : Fin n → F), arithmeticSubgroup u → 1 ≤ Q →
    noSmallOrthogonalVector u (Q ^ (n * n)) → hasSmallConjugateRatioMonomial u (2 * n * totalAffineHeight u / Q)

def BinaryPolynomial2 : Prop :=
  ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (y : ι → F), arithmeticSubgroup y →
    BadPrimeLogBound F y (2 * totalAffineHeight y) ∧ (∀ L : ℕ, 1 ≤ L → noSmallOrthogonalVector y L → BadPrimeLogBound F y (2 * totalAffineHeight y / L)) ∧
    0 ≤ normalizedLogConductor3 F y ∧ 0 ≤ normalizedLogDiscriminant F ∧
    (∀ (κ : Type) [Fintype κ] (f : κ → ι), normalizedLogConductor3 F (y ∘ f) ≤ normalizedLogConductor3 F y) ∧
    ∀ (κ κ' : Type) (z : κ → F) (z' : κ' → F) (θ θ' : ℝ), BadPrimeLogBound F z θ → BadPrimeLogBound F z' θ' →
      (∀ v : HeightOneSpectrum (𝓞 F), (∀ i, v.valuation F (z i) = 1) → (∀ i, v.valuation F (z' i) = 1) →
        ∀ i, v.valuation F (y i) = 1) → normalizedLogConductor3 F y ≤ θ + θ'

def up {SampleDomain : Type} [Field SampleDomain] [Algebra ℚ SampleDomain] {F : IntermediateField ℚ SampleDomain} {n : ℕ} (u : Fin n → F) :
    Fin n → SampleDomain := fun i => (u i : SampleDomain)

def MovingInertiaPrimeIdealLogBound : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [NumberField SampleDomain] [IsGalois ℚ SampleDomain] (F : IntermediateField ℚ SampleDomain) (n μ : ℕ)
    (u : Fin n → F) (θ : ℝ) (H : Subgroup (SampleDomain ≃ₐ[ℚ] SampleDomain)), arithmeticSubgroup u → 0 ≤ θ → BadPrimeLogBound F u θ → hasSmallConjugateRatioMonomial (up u) θ →
    F.fixingSubgroup ≤ H → ((fun σ => powAct σ (up u)) '' (H : Set (SampleDomain ≃ₐ[ℚ] SampleDomain))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, ∃ w : HeightOneSpectrum (𝓞 SampleDomain), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (SampleDomain ≃ₐ[ℚ] SampleDomain) w.asIdeal ∧ powAct σ (up u) ≠ up u) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def MovingInertiaRationalPrimeLogBound : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [NumberField SampleDomain] [IsGalois ℚ SampleDomain] (F : IntermediateField ℚ SampleDomain) (n D : ℕ)
    (u : Fin n → F) (θ : ℝ), arithmeticSubgroup u → 0 ≤ θ → BadPrimeLogBound F u θ → hasSmallConjugateRatioMonomial (up u) θ → Module.finrank ℚ F ≤ D →
    ∀ Ps : Finset ℕ, (∀ p ∈ Ps, p.Prime ∧ ∃ w : HeightOneSpectrum (𝓞 SampleDomain), (p : 𝓞 SampleDomain) ∈ w.asIdeal ∧
        ∃ σ ∈ Ideal.inertia (SampleDomain ≃ₐ[ℚ] SampleDomain) w.asIdeal, powAct σ (up u) ≠ up u) →
      ∑ p ∈ Ps, Real.log p ≤ 3 * (D : ℝ) ^ 3 * (θ + 1)

def SubfieldDiscriminantBounds : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [NumberField SampleDomain] [IsGalois ℚ SampleDomain] (K : IntermediateField ℚ SampleDomain) (n μ : ℕ)
    (s : Fin n → K) (θ : ℝ) (H : Subgroup (SampleDomain ≃ₐ[ℚ] SampleDomain)) (Ps : Finset ℕ), arithmeticSubgroup s → 0 ≤ θ → BadPrimeLogBound K s θ →
    hasSmallConjugateRatioMonomial (up s) θ → IntermediateField.adjoin ℚ (Set.range (up s)) = K → K.fixingSubgroup ≤ H →
    ((fun σ => powAct σ (up s)) '' (H : Set (SampleDomain ≃ₐ[ℚ] SampleDomain))).ncard ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 SampleDomain),
      (p : 𝓞 SampleDomain) ∈ w.asIdeal → Ideal.inertia (SampleDomain ≃ₐ[ℚ] SampleDomain) w.asIdeal ≤ H) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      normalizedLogDiscriminant K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      normalizedLogDiscriminant K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def Invariant2 {n : ℕ} (s u : Fin n → AlgNumbers) (Y : ℝ) : Set absoluteGaloisGroup2 :=
  {σ | (∀ (τ : absoluteGaloisGroup2) (i : Fin n), σ (τ (u i)) = τ (u i)) ∧ ∀ τ τ' : absoluteGaloisGroup2,
    (∀ k, affineHeight2 (τ (s k) / τ' (s k)) ≤ Y) → ∀ l, σ (τ (s l) / τ' (s l)) = τ (s l) / τ' (s l)}

def IsInvariantFamily {n : ℕ} (s u : Fin n → AlgNumbers) (Y : ℝ) : Set (Fin n → AlgNumbers) := (fun σ => powAct σ s) '' Invariant2 s u Y

def ComplexSubfield {n : ℕ} (s : Fin n → AlgNumbers) (μ : ℕ) (hKPow E θ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* AlgNumbers) (s' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (s' i) = s i) ∧ Module.finrank ℚ K = degree4 s ∧
      Module.finrank K1 K ≤ μ ∧ normalizedLogDiscriminant K1 ≤ hKPow ∧ normalizedLogDiscriminant K ≤ E ∧ BadPrimeLogBound K s' θ

def hRate2 : Prop :=
  ∀ (n μ hPowLe14 IsGoodPrime : ℕ) (s : Fin n → AlgNumbers) (A : Fin n → Fin n → ℤ) (Y : ℝ), 0 < n → arithmeticSubgroup s → 1 ≤ hPowLe14 → 1 ≤ IsGoodPrime →
    0 ≤ Y → noSmallOrthogonalVector s (hPowLe14 ^ (n * n)) → noSmallOrthogonalVector (scale2 A s) (IsGoodPrime ^ (n * n)) → (IsInvariantFamily s (scale2 A s) Y).ncard ≤ μ →
      ComplexSubfield s μ (10 * n * (degree4 s : ℝ) ^ 9 * (Y + 2 * n * totalAffineHeight (scale2 A s) / IsGoodPrime + 1))
        (10 * n * (degree4 s : ℝ) ^ 9 * (Y + 2 * n * totalAffineHeight (scale2 A s) / IsGoodPrime + 1) +
          μ * (2 * n * totalAffineHeight s / hPowLe14 + 2 * (μ : ℝ) ^ 2 * (2 * n * totalAffineHeight s / hPowLe14 + 1))) (2 * n * totalAffineHeight s / hPowLe14)

def Proj {n : ℕ} (x : ℕ → Fin n → AlgNumbers) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) : Prop :=
  ∃ hJCastNonneg : ℕ, ∀ᶠ m in hyp, (∀ l i, |A m l i| ≤ (X m : ℤ) ^ hJCastNonneg) ∧
    ∃ q : ℤ, q ≠ 0 ∧ ∀ a ∈ logBalancedWordCount (x m), ∑ l, a l • A m l = q • a

def hKRate : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgNumbers) (X : ℕ → ℕ), (∀ m, arithmeticSubgroup (x m)) → (∀ m, 2 ≤ X m) →
    ∃ A : ℕ → Fin n → Fin n → ℤ, Proj x X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, noSmallOrthogonalVector (scale2 (A m) (x m)) (X m ^ j)

def ConjugateRatioStep : Prop := hBOne → hMonoParams → HeightProperties2 → SmallBasisLemma → hMulBound6
def RamificationBasicsStep : Prop := hBOne → BinaryPolynomial2
def InertiaRamificationStep : Prop := hBOne → HeightProperties2 → BinaryPolynomial2 → MovingInertiaPrimeIdealLogBound
def PrimeRamificationStep : Prop := MovingInertiaPrimeIdealLogBound → MovingInertiaRationalPrimeLogBound
def DiscriminantSubfieldStep : Prop := MovingInertiaPrimeIdealLogBound → SubfieldDiscriminantBounds
def ConjugateFieldBoundStep : Prop := hBOne → HeightProperties2 → AuxiliaryHypothesis → hMulBound6 → BinaryPolynomial2 → MovingInertiaRationalPrimeLogBound → SubfieldDiscriminantBounds → hRate2
def ProjectionConstructionStep : Prop := hBOne → hKRate

def isBoundedPolyOverMv {I : Type} (m : Polynomial (MvPolynomial I ℤ)) (δ : ℕ) : Prop :=
  m.natDegree ≤ δ ∧ ∀ i, CyclicIsogenyBounds.G.KernelTestBounds (m.coeff i) δ

def polyEvalAt {I F : Type} [Field F] (t : I → F) (u : F) (m : Polynomial (MvPolynomial I ℤ)) : F :=
  Polynomial.eval₂ (MvPolynomial.aeval t : MvPolynomial I ℤ →ₐ[ℤ] F).toRingHom u m

def hSizeBound8 : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (I F : Type) [Field F] (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I ℤ)) (G : MvPolynomial ι ℤ) (δ : ℕ), 2 ≤ δ →
    (∀ j, 1 ≤ (m j).natDegree ∧ isBoundedPolyOverMv (m j) δ ∧ polyEvalAt t (η j) (m j) = 0) → CyclicIsogenyBounds.G.KernelTestBounds G δ →
      ∃ R : Polynomial (MvPolynomial I ℤ), R ≠ 0 ∧ isBoundedPolyOverMv R (δ ^ c) ∧ polyEvalAt t (MvPolynomial.aeval η G) R = 0

def hVolumeBound : Prop :=
  ∀ (A B L : Type) [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B]
    [Algebra.IsIntegral A B], Function.Injective (algebraMap A B) →
      ∀ φ : A →+* L, ∃ ψ : B →+* L, ∀ a, ψ (algebraMap A B a) = φ a

def SpecializationPrinciple : Prop :=
  ∀ (I ι : Type) [Fintype ι] (t z : I → ℂ) (y : ι → ℂ) (m : ι → Polynomial (MvPolynomial I ℤ)),
    AlgebraicIndependent ℚ t → (∀ j, MvPolynomial.aeval z (m j).leadingCoeff ≠ 0 ∧ polyEvalAt z (y j) (m j) = 0) →
      ∃ η : ι → ℂ, (∀ j, polyEvalAt t (η j) (m j) = 0) ∧ ∀ G : MvPolynomial (I ⊕ ι) ℤ,
        MvPolynomial.aeval (Sum.elim t η) G = 0 → MvPolynomial.aeval (Sum.elim z y) G = 0

def eisensteinAnalyticity : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℤ, CyclicIsogenyBounds.G.KernelTestBounds G (X m ^ j) →
      (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G) → affineHeight2 (MvPolynomial.aeval (y m) G) ≤ (X m : ℝ) ^ j')

def ComplexModelWithHeights : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → AlgNumbers) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m, arithmeticSubgroup (y m)) →
    ∃ η : ℕ → ι → ℂ, (∀ m, arithmeticSubgroup (η m)) ∧
      (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval (intStep η) G = 0 ↔ MvPolynomial.aeval (intStep y) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → ℤ, (∀ i, |a i| ≤ (X m : ℤ) ^ j) →
        (minorDet3 a (y m) = 1 → minorDet3 a (η m) = 1) ∧ (a ∈ constantRelationLattice AlgNumbers (η m) → affineHeight2 (minorDet3 a (y m)) ≤ (X m : ℝ) ^ j')

def matrixBlock {k n : ℕ} (i : Fin k) (L : Submodule ℤ (Fin k × Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ {a | ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)}

def ramanujanIdentities : Prop :=
  ∀ k n : ℕ, (∀ L : Submodule ℤ (Fin k × Fin n → ℤ), latticeRank L = ∑ i, latticeRank (matrixBlock i L) ∧ ∀ i a, a ∈ matrixBlock i L ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
    ∀ (C E : Type) [Field C] [Field E] [Algebra C E] (y : Fin k × Fin n → E) (e : Fin k → ℕ),
      (∀ i, rangeTrDeg C (Sum.elim (fun p : {p : Fin k × Fin n // p.1 < i} => y p) fun l => y (i, l)) ≤
        rangeTrDeg C (fun p : {p : Fin k × Fin n // p.1 < i} => y p) + e i) → rangeTrDeg C y ≤ ∑ i, e i

def isNearMonomialProduct {n : ℕ} (X : ℕ → ℕ) (s : ℕ → ℕ → Fin n → AlgNumbers) (i : ℕ) (r : ℕ) (φ : Fin n → Fin i → Fin n → ℤ)
    (j m : ℕ) (s' : Fin n → AlgNumbers) : Prop :=
  0 < r ∧ ∀ l, affineHeight2 (s' l ^ r / ∏ k : Fin i, minorDet3 (φ l k) (s k m)) ≤ (X m : ℝ) ^ j

def StabilizerIndexStatement : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgNumbers) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) (σ : ℕ → ℕ → absoluteGaloisGroup2), errorSubspace x →
    (∀ m, 2 ≤ X m) → Proj x X A → (∀ k m, scale2 (A m) (powAct (σ k m) (x m)) = scale2 (A m) (x m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        isNearMonomialProduct X (fun k m => powAct (σ k m) (x m)) i r φ j m (powAct (σ i m) (x m))

def BoundedRatioClasses : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgNumbers) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), errorSubspace x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : absoluteGaloisGroup2 → Fin (t0 + 1), ∀ σ τ : absoluteGaloisGroup2,
      scale2 (A m) (powAct σ (x m)) = scale2 (A m) (x m) → scale2 (A m) (powAct τ (x m)) = scale2 (A m) (x m) → cl σ = cl τ →
        ∀ l, affineHeight2 (σ (x m l) / τ (x m l)) ≤ (X m : ℝ) ^ j

def BoundedInvariantCount : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → AlgNumbers) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), errorSubspace x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (IsInvariantFamily (x m) (scale2 (A m) (x m)) ((X m : ℝ) ^ j)).ncard ≤ μ

def SpecializationStep2 : Prop := hVolumeBound → SpecializationPrinciple
def BoundedComplexModelStep : Prop := hSizeBound8 → SpecializationPrinciple → eisensteinAnalyticity
def MultiplicativeModelStep : Prop := hBOne → eisensteinAnalyticity → ComplexModelWithHeights
def ChartExistenceStep : Prop := hBOne → hMonoParams → SubstitutionDerivativeSystem → AuxiliaryHypothesis → boundedThetaComparisonData → ConjugationEstimates → ComplexModelWithHeights → ramanujanIdentities → StabilizerIndexStatement
def ConjugateClusteringStep : Prop := hBOne → hInitialBound3 → HeightProperties2 → StabilizerIndexStatement → BoundedRatioClasses
def StabilizerCountStep : Prop := hBOne → hMonoParams → AuxiliaryHypothesis → hCubeMul → BoundedRatioClasses → BoundedInvariantCount

def SuperpolynomialGrowth {n : ℕ} (x : ℕ → Fin n → AlgNumbers) : Prop := ∀ j : ℕ, ∀ᶠ m in hyp, (HasBoundedAlgCoords x m : ℝ) ^ j < totalAffineHeight (x m)

def IsSlowlyGrowing {n : ℕ} (x : ℕ → Fin n → AlgNumbers) : Prop :=
  ∃ μ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    ComplexSubfield (x m) μ (totalAffineHeight (x m) / (HasBoundedAlgCoords x m : ℝ) ^ j) (ε * totalAffineHeight (x m)) (ε * totalAffineHeight (x m))

def hKPow : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → AlgNumbers), errorSubspace x → SuperpolynomialGrowth x → IsSlowlyGrowing x
def EuclideanPlane : Prop := RelativeUnitEquationBound → ∀ (n : ℕ) (x : ℕ → Fin n → AlgNumbers), errorSubspace x → SuperpolynomialGrowth x → IsSlowlyGrowing x → False
def FieldBoundsStep : Prop := HeightProperties2 → AuxiliaryHypothesis → ConjugationEstimates → hRate2 → hKRate → BoundedInvariantCount → hKPow
def HeightContradictionStep : Prop := hBOne → hMonoParams → HeightProperties2 → AuxiliaryHypothesis → hCubeMul → BinaryPolynomial2 → EuclideanPlane

theorem frame_comparison (m1 : hSqLeCube) (finiteness_branch_of_auxiliary_results : FieldEmbeddingTransfer) (slotLabels : DiagonalAbsoluteValueEstimates) (e1 : hKPow) (e2 : EuclideanPlane) (h : RelativeUnitEquationBound) (n : ℕ) : UnlikelyIntersectionBound n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx h0
    by_contra hc
    have hb : errorSubspace x := m1 n x ih hx h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, totalAffineHeight (x m) ≤ (HasBoundedAlgCoords x m : ℝ) ^ j
    · exact slotLabels n x hb (finiteness_branch_of_auxiliary_results n x hb hs)
    · have hl : SuperpolynomialGrowth x := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h n x hb hl (e1 n x hb hl)

def RelationRankBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ℕ → ι → AlgNumbers), (∀ m, arithmeticSubgroup (x m)) →
    ∀ᶠ m in hyp, latticeRank (logBalancedWordCount (x m)) ≤ latticeRank (eventualRelationLattice x) + rangeTrDeg ℚ (intStep x)

def hMulLe17 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → ℂ) (t : κ → ℂ) (f : MvPolynomial (ι ⊕ κ) ℤ),
    AlgebraicIndependent ℚ t → MvPolynomial.aeval (Sum.elim x t) f ≠ 0 →
      ∃ (z : ι ⊕ κ → AlgNumbers) (r : ℕ), 0 < r ∧ (∀ k, z (Sum.inr k) ^ r = 1) ∧ MvPolynomial.aeval z f ≠ 0 ∧
        ∀ G : MvPolynomial (ι ⊕ κ) ℤ, MvPolynomial.aeval (Sum.elim x t) G = 0 → MvPolynomial.aeval z G = 0

def hBetaLe5 : Prop :=
  ∀ (E ι κ : Type) [Field E] [CharZero E] [Fintype ι] [Fintype κ] (x : ι → E) (T : κ → E), arithmeticSubgroup x →
    AlgebraicIndependent ℚ T → ∃ k : ℕ, ∀ (a : ι → ℤ) (c : κ → ℤ),
      minorDet3 a x * minorDet3 c (fun i => T i + (k : E)) = 1 → c = 0

def RelationRankBoundWithParams : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ℕ → ι → ℂ) (T : ℕ → κ → ℂ), (∀ m, arithmeticSubgroup (x m)) →
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      latticeRank (logBalancedWordCount (x m)) + Fintype.card κ ≤ latticeRank (eventualRelationLattice x) + rangeTrDeg ℚ (Sum.elim (intStep x) (intStep T))

def ModularRelationFromDefectDrop : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), DiagonalTorsion p → ∃ S : Finset (Fin n → ℤ),
    (∀ a ∈ S, ∃ x ∈ torusZeroLocus2 p, laurentMonomial a x ≠ 1) ∧ ∀ q, DiagonalTorsion q → p ≤ q → sectionMassDefect q < sectionMassDefect p →
      ∃ a ∈ S, ∀ x ∈ torusZeroLocus2 q, laurentMonomial a x = 1

def RelationRankStep : Prop := hBOne → hMonoParams → SubstitutionDerivativeSystem → (∀ n, UnlikelyIntersectionBound n) → RelationRankBound
def TorsionSpecializationStep : Prop := SubstitutionDerivativeSystem → hVolumeBound → hMulLe17
def ShiftedParameterStep : Prop := hBOne → hBetaLe5
def ParametricRankStep : Prop := hBOne → hMonoParams → SubstitutionDerivativeSystem → hMulLe17 → hBetaLe5 → RelationRankBound → RelationRankBoundWithParams
def DefectDropStep : Prop := hBOne → hMonoParams → SubstitutionDerivativeSystem → RelationRankBoundWithParams → ModularRelationFromDefectDrop
def FiniteCoverStep2 : Prop := hBOne → (RelativeUnitEquationBound → ModularRelationFromDefectDrop) → FiniteCoverBelowDefect
def MinimalPrimesFinitenessStep : Prop := FiniteCoverBelowDefect → OptimalSubgroupDescent
def RelationWitnessStep : Prop := hBOne → hMonoParams → (RelativeUnitEquationBound → ModularRelationFromDefectDrop) → FiniteRelationWitnesses
def UnitEquationReductionStep : Prop := BinaryPolynomial2 → NondegenerateImpliesRelativeBound ∧ AbsoluteImpliesRelativeBound

theorem cases_of_input_bound (b1 : hBOne) (b2 : hMonoParams) (first_index_card_le_two_pow_T : hInitialBound3) (hNormPowBound2 : SubstitutionDerivativeSystem) (hContainsA : HeightProperties2) (valCoords : SmallBasisLemma) (valNorms : AuxiliaryHypothesis) (ext : ResiduePowerLifting)
    (res : LogDerivativeLatticeStep) (horizontalPoints : DerivationBoundStep) (wz : GermRankBoundStep) (m1 : CounterexampleSetupStep) (rho_inv_mul_rho : CounterexampleStabilityStep) (base_ad_cube_mul_vec : MonomialRelationStep) (c1 : PointMorphisms) (c2 : PowerSeriesLimitStep)
    (finiteness_branch_of_auxiliary_results : LimitConstructionStep) (slotLabels : LimitContradictionStep) (hSlotCompat : ModularFiniteness.PointCountReduction.atypicalPointCount) (p1 : ConjugateRatioStep) (p2 : RamificationBasicsStep) (hStep16 : InertiaRamificationStep) (transpose_mul_killingForm_comm : PrimeRamificationStep)
    (hAux12 : DiscriminantSubfieldStep) (hScaledG : ConjugateFieldBoundStep) (hBaseInput13 : ProjectionConstructionStep) (r1 : hSizeBound8) (r2 : hVolumeBound) (hPowLe45 : SpecializationStep2) (hRespectsZero : BoundedComplexModelStep) (deriveFromBase : MultiplicativeModelStep)
    (hAdjoint : ramanujanIdentities) (hChartAdmits : ChartExistenceStep) (hChartSections : ConjugateClusteringStep) (hTorsionBounds : StabilizerCountStep) (e1 : FieldBoundsStep) (e2 : HeightContradictionStep) (hK6 : RelationRankStep) (t2 : TorsionSpecializationStep)
    (hEstimate13 : ShiftedParameterStep) (hcAux7 : ParametricRankStep) (weight_one : DefectDropStep) (assemble4 : FiniteCoverStep2) (opt : MinimalPrimesFinitenessStep) (hAuxInput7 : RelationWitnessStep) (rel : UnitEquationReductionStep) :
    FiniteRelationWitnesses ∧ FiniteCoverBelowDefect ∧ OptimalSubgroupDescent ∧ NondegenerateImpliesRelativeBound ∧ AbsoluteImpliesRelativeBound := by
  have hRes := horizontalPoints hNormPowBound2 (res b1 hNormPowBound2 ext)
  have hWz := wz b1 b2 hNormPowBound2 ext hRes
  have hM2 := rho_inv_mul_rho b1 b2 hNormPowBound2 valNorms
  have hM3 := base_ad_cube_mul_vec b1 b2 hNormPowBound2
  have hP2 := p2 b1
  have hBase := hStep16 b1 hContainsA hP2
  have hStep := hScaledG b1 hContainsA valNorms (p1 b1 b2 hContainsA valCoords) hP2 (transpose_mul_killingForm_comm hBase) (hAux12 hBase)
  have hFinal := hTorsionBounds b1 b2 valNorms hM3 (hChartSections b1 first_index_card_le_two_pow_T hContainsA (hChartAdmits b1 b2 hNormPowBound2 valNorms hWz hM2 (deriveFromBase b1 (hRespectsZero r1 (hPowLe45 r2))) hAdjoint))
  have hO : RelativeUnitEquationBound → ModularRelationFromDefectDrop := fun h => weight_one b1 b2 hNormPowBound2 (hcAux7 b1 b2 hNormPowBound2 (t2 hNormPowBound2 r2) (hEstimate13 b1) (hK6 b1 b2 hNormPowBound2
    (frame_comparison (m1 b1 b2) (finiteness_branch_of_auxiliary_results b1 hContainsA valCoords valNorms c1 (c2 b1 b2 hNormPowBound2 hRes) hSlotCompat) (slotLabels b1 b2 hNormPowBound2 valNorms hWz)
      (e1 hContainsA valNorms hM2 hStep (hBaseInput13 b1) hFinal) (e2 b1 b2 hContainsA valNorms hM3 hP2) h)))
  exact ⟨hAuxInput7 b1 b2 hO, assemble4 b1 hO, opt (assemble4 b1 hO), rel hP2⟩

end

end TorusUnlikelyIntersections
