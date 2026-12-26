/- Reading edition
Defines smooth models, centered valuations, uniformizers, ramification weights, weighted
bounded pluricanonical forms, admissible equation systems, integral weighted points and
the main density, finiteness and criterion statements relating them.
-/

import P.Vojta.G.GeneralTypeDegeneracyStatements

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 NumberField Module Height
open scoped ENNReal

namespace ArithmeticCore.PluriformRegularity

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def IsSmoothModel (X : ImportedModel L K) : Prop := ∀ b, Algebra.Smooth L (X.chart2 b)

def IsModelCenter (X : ImportedModel L K) (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ b q, (O : Set K) = X.localRing2 b q

def IsUniformizer3 (O : ValuationSubring K) (π : K) : Prop :=
  π ≠ 0 ∧ ∀ a, O.valuation a < 1 ↔ O.valuation a ≤ O.valuation π

def HasRamificationIndex (E : IntermediateField L K) (O : ValuationSubring K) (D : ValuationSubring E) (e : ℕ) : Prop :=
  O.comap (algebraMap E K) = D ∧
    ∃ (π : K) (u : E), IsUniformizer3 O π ∧ IsUniformizer3 D u ∧ O.valuation (u : K) = O.valuation π ^ e

def ramifiedWeight (X : ImportedModel L K) (μ : ValuationSubring K → ℝ≥0∞) (E : IntermediateField L K)
    (D : ValuationSubring E) : ℝ≥0∞ := ⨅ (O) (e : ℕ) (_ : IsModelCenter X O ∧ HasRamificationIndex E O D e), e * μ O

def IsWeightedBoundedForm (Y : ImportedModel L K) (μ : ValuationSubring K → ℝ≥0∞) {p m : ℕ} (ω : PluriForm2 L K p m) : Prop :=
  ∀ D, IsModelCenter Y D →
    ∃ (u : K) (a : ℕ), IsUniformizer3 D u ∧ a + m / μ D ≤ m ∧ IsRegularOn2 L p m (D : Set K) (u ^ a • ω)

def HasIndependentRegularPluriForms (Y : ImportedModel L K) (μ : ValuationSubring K → ℝ≥0∞) (p : ℕ) : Prop :=
  ∃ (m : ℕ) (ω : Fin (p + 1) → PluriForm2 L K p m), IndependentRatios2 L p m ω ∧ ∀ i, IsWeightedBoundedForm Y μ (ω i)

def ModelDominates {E : IntermediateField L K} (X : ImportedModel L K) (Y : ImportedModel L E) : Prop :=
  ∀ b q, ∃ c, ∀ i, ((Y.x i / Y.x c : E) : K) ∈ X.localRing2 b q

def IsRelAlgClosed (E : IntermediateField L K) : Prop := ∀ x : K, IsAlgebraic E x → x ∈ E

def HasBigBoundedForms (E : IntermediateField L K) : Prop := Nonempty (ImportedModel L E) ∧ ∃ p, 0 < p ∧ HasTrdeg2 L E p ∧
  ∀ (X : ImportedModel L K) (Y : ImportedModel L E), IsSmoothModel X → IsSmoothModel Y → ModelDominates X Y → HasIndependentRegularPluriForms Y (ramifiedWeight X 1 E) p

variable (L K) in
def NoBigFormSubfields : Prop := ∀ E : IntermediateField L K, IsRelAlgClosed E → ¬ HasBigBoundedForms E

def spanOver (R : Set K) {ι : Type} [Fintype ι] (z : ι → K) : Set K :=
  {w | ∃ c : ι → K, (∀ i, c i ∈ R) ∧ w = ∑ i, c i * z i}

def localMaximalIdeal (X : ImportedModel L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chart2 b)) : Set K :=
  {w | ∃ s a : X.chart2 b, s ∉ q.asIdeal ∧ a ∈ q.asIdeal ∧ (s : K) * w = a}

structure WeightedEquationSystem (X : ImportedModel L K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (X.M + 1)) L
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  levelPos : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval X.x (eqn j l) ≠ 0

variable (L) in
def scaledWedgePower {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : PluriForm2 L K p m :=
  f • (PiTensorProduct.tprod K fun _ => wedgeD2 L p τ : PluriForm2 L K p m)

def IsProjectivePoint (X : ImportedModel L K) (y : Fin (X.M + 1) → L) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e → aeval X.x G = 0 → aeval y G = 0

variable {X : ImportedModel L K} (Δ : WeightedEquationSystem X)

def chartEquation2 (b : Fin (X.M + 1)) (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j

structure IsNormalCrossingsChart (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chart2 b)) {n : ℕ} (z : Fin n → K)
    (ι : Fin Δ.count → Option (Fin n)) : Prop where
  parameters : spanOver (X.localRing2 b q) z = localMaximalIdeal X b q
  distinct : ∀ j j' i, ι j = some i → ι j' = some i → j = j'
  ideal : ∀ j, spanOver (X.localRing2 b q) (chartEquation2 Δ b j) = spanOver (X.localRing2 b q) ![(ι j).elim 1 z]

def IsAdmissibleSystem (n : ℕ) : Prop := HasTrdeg2 L K n ∧ IsSmoothModel X ∧ (∀ j, Δ.weight j ≤ Δ.level) ∧
  ∀ b (q : PrimeSpectrum (X.chart2 b)), q.asIdeal.IsMaximal → ∃ (z : Fin n → K) (ι : _), IsNormalCrossingsChart Δ b q z ι

def orbifoldWeight (O : ValuationSubring K) : ℝ≥0∞ := 1 ⊔ ⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
  ∀ l, O.valuation (chartEquation2 Δ b j l) < 1), (Δ.level : ℝ≥0∞) / Δ.weight j

def HasWeightedBigForms (E : IntermediateField L K) : Prop := Nonempty (ImportedModel L E) ∧ ∃ p, 0 < p ∧ HasTrdeg2 L E p ∧
  ∀ Y : ImportedModel L E, IsSmoothModel Y → HasIndependentRegularPluriForms Y (ramifiedWeight X (orbifoldWeight Δ) E) p

def NoWeightedBigSubfields : Prop := ∀ E : IntermediateField L K, IsRelAlgClosed E → ¬ HasWeightedBigForms Δ E

def HasWeightedExpansion (R : Set K) {n p m : ℕ} (z : Fin n → K) (ι : Fin Δ.count → Option (Fin n)) (ω : PluriForm2 L K p m) :
    Prop := ∃ c : (Fin m → Fin p → Fin n) → K, (∀ J, c J ∈ R) ∧ ω = ∑ J, (c J / ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {a : Fin m × Fin p // J a.1 a.2 = i} * (Δ.level - Δ.weight j) / Δ.level)) •
        (PiTensorProduct.tprod K fun e => wedgeD2 L p (z ∘ J e) : PluriForm2 L K p m)

def HasLocalWeightedForms (n : ℕ) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios2 L p m (fun i => scaledWedgePower L m τ (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.chart2 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), IsNormalCrossingsChart Δ b q z ι ∧ HasWeightedExpansion Δ (X.localRing2 b q) z ι (scaledWedgePower L m τ (f i))

variable {F : Type} [Field F] [Algebra F L]

def IsSIntegralWeightedPoint [NumberField F] (S : Finset (FinitePlace F)) (y : Fin (X.M + 1) → F) : Prop :=
  IsProjectivePoint X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ w ∉ S, ∀ j,
      1 ≤ (⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j ∨ ((⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def IsTIntegralWeightedPoint (T : Finset F) (y : Fin (X.M + 1) → F) : Prop :=
  IsProjectivePoint X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ O : ValuationSubring F,
      (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) → (∃ l, 1 ≤ O.valuation (a j l / y b ^ Δ.deg j)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ l, O.valuation (a j l / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

variable (X) in
def IsDense (P : Set (Fin (X.M + 1) → F)) : Prop := ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e →
  (∀ y ∈ P, aeval (algebraMap F L ∘ y) G = 0) → aeval X.x G = 0

variable (X) in
def HasHomogeneousImage {E : IntermediateField L K} (Y : ImportedModel L E) (y : Fin (X.M + 1) → F) (Q : Fin (Y.M + 1) → L) : Prop :=
  ∃ (e : ℕ) (q : Fin (Y.M + 1) → MvPolynomial (Fin (X.M + 1)) L) (c : K), ∀ i, (q i).IsHomogeneous e ∧
    aeval X.x (q i) = c * (Y.x i : K) ∧ aeval (algebraMap F L ∘ y) (q i) = Q i

variable (X) in
def FinitelyManyImagePoints {E : IntermediateField L K} (Y : ImportedModel L E) (G : MvPolynomial (Fin (Y.M + 1)) L)
    (P : Set (Fin (X.M + 1) → F)) : Prop :=
  {Q : Projectivization L (Fin (Y.M + 1) → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, HasHomogeneousImage X Y y Q.rep}.Finite

def FinitelyManyProjPoints {N : ℕ} (G : MvPolynomial (Fin N) L) (P : Set (Fin N → F)) : Prop :=
  {Q : Projectivization L (Fin N → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, ∃ c : L, Q.rep = c • (algebraMap F L ∘ y)}.Finite

def NumberFieldDensityObstruction : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (F : Type)
  [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y : Fin (X.M + 1) → F | IsProjectivePoint X (algebraMap F L ∘ y)} → NoBigFormSubfields L K

def BoundedFormsImageNonDense : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (E : IntermediateField L K) (Y : ImportedModel L E), IsSmoothModel X → HasBigBoundedForms E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
      FinitelyManyImagePoints X Y G {y : Fin (X.M + 1) → F | IsProjectivePoint X (algebraMap F L ∘ y)}

def WeightedDensityObstruction : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (Δ : WeightedEquationSystem X) (n : ℕ), IsAdmissibleSystem Δ n →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
    IsDense X {y | IsSIntegralWeightedPoint Δ S y} → NoWeightedBigSubfields Δ) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y | IsTIntegralWeightedPoint Δ T y} → NoWeightedBigSubfields Δ

def WeightedImageFiniteness : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (Δ : WeightedEquationSystem X) (n : ℕ) (E : IntermediateField L K) (Y : ImportedModel L E), IsAdmissibleSystem Δ n → HasWeightedBigForms Δ E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      FinitelyManyImagePoints X Y G {y | IsSIntegralWeightedPoint Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      FinitelyManyImagePoints X Y G {y | IsTIntegralWeightedPoint Δ T y}

def WeightedSelfFiniteness : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (Δ : WeightedEquationSystem X) (n : ℕ), 0 < n → IsAdmissibleSystem Δ n → HasIndependentRegularPluriForms X (orbifoldWeight Δ) n →
  ∃ (G : MvPolynomial (Fin (X.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval X.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      FinitelyManyProjPoints G {y | IsSIntegralWeightedPoint Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      FinitelyManyProjPoints G {y | IsTIntegralWeightedPoint Δ T y}

def ProjectiveHeightBound2 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Field K] [Algebra L K]
  (X : ImportedModel L K) (Δ : WeightedEquationSystem X) (n : ℕ) (E : IntermediateField L K) (Y : ImportedModel L E), IsAdmissibleSystem Δ n →
  HasWeightedBigForms Δ E → ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ) (A : Finset L), G.IsHomogeneous g ∧
    aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra F L], finrank ℚ F = d →
      (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) → ∀ (S : Finset (FinitePlace F)) y (Q : Fin (Y.M + 1) → F),
        IsSIntegralWeightedPoint Δ S y → HasHomogeneousImage X Y y (algebraMap F L ∘ Q) → aeval (algebraMap F L ∘ Q) G ≠ 0 → logHeight Q ≤
          C * (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def WeightedFormCriterion : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (Δ : WeightedEquationSystem X) (n : ℕ), IsAdmissibleSystem Δ n →
  (NoWeightedBigSubfields Δ ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : _), HasLocalWeightedForms Δ n m τ f) ∧
  ∀ (E : IntermediateField L K) (p : ℕ), Nonempty (ImportedModel L E) → HasTrdeg2 L E p → (HasWeightedBigForms Δ E ↔
    ∃ (m : ℕ) (τ : Fin p → E) (f : Fin (p + 1) → E), HasLocalWeightedForms Δ n m (fun i => (τ i : K)) fun i => (f i : K))

def BoundedFormCriterion : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K],
  Nonempty (ImportedModel L K) → (NoBigFormSubfields L K ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
    IndependentRatios2 L p m (fun i => scaledWedgePower L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
      (∀ a : L, algebraMap L K a ∈ O) → IsRegularOn2 L p m (O : Set K) (scaledWedgePower L m τ (f i))) ∧
    (NoBigFormSubfields L K ↔ ∀ E : IntermediateField L K, ¬ HasBigBoundedForms E)

end ArithmeticCore.PluriformRegularity
