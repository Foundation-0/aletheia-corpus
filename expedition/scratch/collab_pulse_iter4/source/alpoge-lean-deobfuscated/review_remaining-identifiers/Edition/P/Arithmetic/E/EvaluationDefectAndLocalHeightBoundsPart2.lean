/- Reading edition
Defines bounds for evaluation defects, shifted filtration steps, local heights, weighted
relations, and lattice expressions built from admissible atoms.
-/

import P.Arithmetic.L.LocalDegreeAndFiltrationFunctionalsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

def PointMorphisms : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (E : IntegralSupportData A k), E.IsAdapted (0, 1) → ∀ s : Finset Nat.Primes,
  ∑ ℓ ∈ s, EvaluationDefects.totalLocalDefect E ℓ * Real.log ℓ ≤ DegreeBound3 d E

def hTwoLeC : Prop := ∀ (A : ArithmeticModel) (k : ℕ) (E : IntegralSupportData A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.IsAdapted ((s : ℚ), 1) →
  E.sectionSubmodule (j + 1) ≤ mapIntMatrix (LocalModels.symPowMatrix !![1, -s; 0, 1] (j + 1))
    (LocalModels.productSub fun i : Fin (j + 1) => (E.eval2 ((s : ℚ), 1)).step ((E.degree2 : ℝ) - j - (i : ℕ) * k))

def FieldEmbeddingTransfer : Prop := ∀ (A : ArithmeticModel) (k : ℕ) (E : IntegralSupportData A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.IsAdapted ((s : ℚ), 1) →
  (A.placeImage ℓ (E.sectionSubmodule (j + 1))).map (EvaluationDefects.ev 0 (j + 1)) ≤
    (A.pl ℓ).T.scale2 (((E.degree2 : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).lubMap ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.eval2 ((s : ℚ), 1))).pt.1

def ScaledLubStepRelationBounds : Prop := ∀ (A : ArithmeticModel) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), LocalModels.IsIntegerStep y R →
  (A.pl ℓ).T.Bounded2 ((A.pl ℓ).lubMap (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.scale2 (-((ξ : ℝ) * a)) (A.placeImage ℓ (y.step a)) ≤ ((A.pl ℓ).lubMap (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.scale2 (ξ * R) (A.pl ℓ).T.o ≤ G →
    (A.pl ℓ).T.rel ((A.pl ℓ).lubMap (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.scale2 (-((ξ : ℝ) * a)) (A.placeImage ℓ (y.step a))) G

def DiagonalAbsoluteValueEstimates : Prop := ∀ (A : ArithmeticModel) (_ : DegreeTheory A) (k : ℕ) (E : IntegralSupportData A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.IsAdapted (0, 1) → E.IsAdapted ((s : ℚ), 1) →
  dist ((A.pl ℓ).nu2 ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.eval2 (0, 1)))
    ((A.pl ℓ).nu2 ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.eval2 ((s : ℚ), 1))) ^ 2 ≤
    8 * ((padicValInt ℓ s : ℝ) * E.degree2 / k) * EvaluationDefects.totalLocalDefect E ℓ

def ValuativeCertificate : Prop := ∀ (A : ArithmeticModel) (k : ℕ) (E : IntegralSupportData A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
  E.IsAdapted (0, 1) → E.IsAdapted ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.placeImage ℓ ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - j)))
    ((A.pl ℓ).T.joinShiftedUnit ((G : ℝ) * padicValInt ℓ u) (A.placeImage ℓ ((E.eval2 ((s : ℚ), 1)).step ((E.degree2 : ℝ) - j - G * k)))) ≤
    A.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSubmodule (j + 1))

def growthStatement : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (E : IntegralSupportData A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.IsAdapted (0, 1) → E.IsAdapted ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * Preliminaries.weightedShiftedRelation A u G ((E.eval2 (0, 1)).step a) ((E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ DegreeBound3 d E

def HeightSizeComparisons : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (g : finiteRenamingGroup CoordSlot) (n : A.X q),
  (∀ T, A.localHeight q (actOnSub A g T) (g • n) = A.localHeight q T n) ∧ (∀ T, A.Generated T → constrainedValue d q (g • n) (actOnSub A g T) = constrainedValue d q n T) ∧
  (∀ y, A.isFiniteBasic y → localFiltrationValue d q (g • n) (A.toEquivariantModel.modularAction g y) = localFiltrationValue d q n y) ∧
  ∀ y z, A.mapVector q (A.toEquivariantModel.modularAction g y) (A.toEquivariantModel.modularAction g z) = A.mapVector q y z

def hMulLe17 : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).volume3 n = 0 → (A.pl q).volume3 n' = 0 →
  (∀ T, |constrainedValue d q n T - constrainedValue d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |localFiltrationValue d q n y - localFiltrationValue d q n' y| ≤ Real.log q * (norm2 y.center2 * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.localHeight q S n - A.localHeight q T n| ≤ √(ValuedLattice.dist2 S T) * dist n ImportedChain.o) ∧
  (∀ y, A.isFiniteBasic y → -localFiltrationValue d q n y ≤ Real.log q * dist n ImportedChain.o * norm2 y.center2) ∧
  ∀ y w : A.M.F, localFiltrationValue d q ((A.pl q).nu2 w) y ≤ d.D y - Real.log q * pairing2 y.center2 w.center2

def hBetaLe5 : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n : A.X q), (A.pl q).volume3 n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), localFiltrationValue d q n (c • Filtration2.indicator2 T) = -(c * constrainedValue d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.BoxDefectLowerBound C → 1 ≤ R → A.isFiniteBasic y → A.isFiniteBasic z → LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R →
    localFiltrationValue d q n (y ⊞₂ z) ≤ localFiltrationValue d q n y + localFiltrationValue d q n z + C * R * Real.log (2 * R)

def ValuationMatrixBounds : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.Generated S → A.Generated T →
  0 ≤ joinDefectAwayFrom A q S T ∧ constrainedValue d q n S + constrainedValue d q n T + joinDefectAwayFrom A q S T ≤ constrainedValue d q n (S ⊔ T) + constrainedValue d q n (S ⊓ T) + 4

def StepDescentProperty : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
  (A.pl q).volume3 n = 0 → A.isFiniteBasic y → LocalModels.IsIntegerStep y R → 0 < L →
  A.isFiniteBasic (GrowthScaleModels.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y) ∧ LocalModels.IsIntegerStep (GrowthScaleModels.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (GrowthScaleModels.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧ norm2 (GrowthScaleModels.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).center2 ≤ norm2 y.center2 ∧
  (∀ P, A.restrictValue P (GrowthScaleModels.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y) = GrowthScaleModels.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) (A.restrictValue P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    localFiltrationValue d q n (GrowthScaleModels.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y) - localFiltrationValue d q n y ≤ L * constrainedValue d q n (y.step c)

def relationAxioms : Prop := ∀ (A : ArithmeticModel) (_ : DegreeTheory A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.Generated U → A.Generated U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → Preliminaries.weightedShiftedRelation A m φ U U' ≤ Preliminaries.weightedShiftedRelation A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    Preliminaries.weightedShiftedRelation A m φ (U ⊔ U') V ≤ Preliminaries.weightedShiftedRelation A m φ U V + Preliminaries.weightedShiftedRelation A m φ U' V + joinDefectAwayFrom A q U U' ∧
    Preliminaries.weightedShiftedRelation A m φ V (U ⊓ U') ≤ Preliminaries.weightedShiftedRelation A m φ V U + Preliminaries.weightedShiftedRelation A m φ V U' + joinDefectAwayFrom A q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * ValuedLattice.rel U U' - Preliminaries.weightedShiftedRelation A (m f) (φ f) U U') ≤ joinDefectAwayFrom A q U U'

def LatticeExpressionJoinBound : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : LatticeExpression α, x.everyAtom ok → Preliminaries.atomCount3 x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : LatticeExpression α, x.everyAtom ok → x'.everyAtom ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : LatticeExpression α, x.everyAtom ok → Preliminaries.atomCount3 x ≤ N → -f (x.eval v) ≤ (3 * Preliminaries.atomCount3 x - 2) * e) ∧
  ∀ x x' : LatticeExpression α, x.everyAtom ok → x'.everyAtom ok → Preliminaries.atomCount3 x + Preliminaries.atomCount3 x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (Preliminaries.atomCount3 x + Preliminaries.atomCount3 x') * e

end ArithmeticCore.E.IsAdmissibleZeta
