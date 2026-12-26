/- Reading edition
States the intermediate propositions used in the height argument, including nondegenerate
symmetric pencils, maximal nonzero minors, Witt valuation bounds, relative height bounds
for generic sequences and forward step implications.
-/

module
public import P.AbelianHeights.C.ConeDerivationRelationData
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds
public import P.Vojta.E.ExplicitAckermannArithmeticBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype Matrix

def symmetricPencilNondegenerate : Prop := ∀ (F τ : Type) [Field F] [CharZero F] [Finite τ] (k : ℕ)
  (B : τ → Matrix (Fin k) (Fin k) F), (∀ t, (B t).IsSymm) → (∀ x, (∀ t, B t *ᵥ x = 0) → x = 0) →
    ∃ N ∈ Submodule.span F (Set.range B ∪ {N | ∃ t t' C, N = B t * C * B t' - B t' * C * B t}), N.det ≠ 0

def determinantValue {E τ F : Type} [Fintype τ] [DecidableEq τ] [CommRing F] {g : ℕ} (B : τ → Matrix (Fin g) (Fin g) F)
    (H : E → Fin g → F) (q : τ → E × E) : F := (Matrix.of fun s t => H (q t).1 ⬝ᵥ B s *ᵥ H (q t).2).det

def isMaximalNonzeroMinor {E κ F : Type} [CommRing F] {k : ℕ} (N : E → κ → F) (col : Fin k → κ) : Prop :=
  minorDet N col ≠ 0 ∧ ∀ col' : Fin (k + 1) → κ, minorDet N col' = 0

variable (G : ℕ → ℕ)

def metricVolumeHeightBound : Prop := ∀ (s g : ℕ) (θ E τ F : Type) [Fintype θ] [Fintype E] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (y : θ → F) (v : τ → θ → F) (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F)
  (r : θ × E × E × θ → F), card θ + card τ ≤ s → determinantValue B H ≠ 0 → (∀ a e e', ∑ c, r (a, e, e', c) * y c = 0) →
  (∀ a e e' t, y a ^ 2 * (H e ⬝ᵥ B t *ᵥ H e') = ∑ c, r (a, e, e', c) * v t c) → y ≠ 0 →
    logHeight (determinantValue B H) + (2 * card τ + 1) * logHeight y ≤
      logHeight (auxiliaryValue2 y v) + card τ * logHeight r + G s * finrank ℚ F

def minorHeightBound : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [NumberField F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E) (A : ℝ),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  isMaximalNonzeroMinor N col → HomogeneousSubstitutionHeightLowerBound H ((2 * card τ - 2) * k) A →
    determinantValue B H ≠ 0 ∧ 2 * logHeight (minorDet N col) + A ≤ k * logHeight (determinantValue B H) + G s * finrank ℚ F

def growthCompatible : Prop := RegularFunctionHeightBoundWith fun N d n => G (N + d + n)

def isIntegralWittPoint (p : ℕ) {α S : Type} [Field S] (O : ValuationSubring S) (x ξ : α → S) (a : α) : Prop :=
  x a ≠ 0 ∧ ∀ b, x b / x a ∈ O ∧ (x a ^ p * ξ b - x b ^ p * ξ a) / x a ^ (2 * p) ∈ O

def wittValuationBound (s ρ b : ℕ) {ι α β γ K : Type} [Field K] [CharZero K] (w : ι → K) (θ : α → ι) (u : β → ι)
    (v : γ → ι) : Prop := ∀ (p : ℕ) [Fact p.Prime], s < p → ∀ (d : ℕ) (z : Fin d → ι → AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p),
  (∀ j, Specialises2 w (z j)) → ∃ c : MvPolynomial ι (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p), (∀ j, aeval (z j) c ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S] (O : ValuationSubring S) (x : ι → S) δ a,
      Specialises2 w x → IsConeDerivation p (Specialization12.differenceChartEquations w) x δ → isIntegralWittPoint p O (x ∘ θ) (fun b => δ (X (θ b))) a →
        ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))

def GradedFamilyHeightBound : Prop := ∀ (E : IndependentParameterField) (s ρ b : ℕ) (ι α β γ : Type) [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (v : γ → ι) (T : E.τ → α), E.StructuralData s w →
  card α + card β + card γ + ρ + b ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
  wittValuationBound s ρ b w θ u v → ∀ (F : Type) [Field F] [NumberField F] (x : ι → F), finrank ℚ F ≤ s →
    Specialises2 w x → Exceptional2 (G s) (x ∘ θ ∘ T) ∨ logHeight (x ∘ v) ≤ logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      (logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

structure ForGenericSequence (s : ℕ) (E : IndependentParameterField) [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F] (w : ι → E.K) (a₀ : ι)
    (T : E.τ → ι) (shiftDerivation : E.τ → Derivation ℚ E.K E.K) (x : ι → F) (v : E.τ → ι → F) : Prop where
  weightedColumnBlocks : E.StructuralData s w
  one : w a₀ = 1
  free : w ∘ T = E.y
  dual : ∀ t t', shiftDerivation t (E.y t') = if t = t' then 1 else 0
  specialises : Specialises2 (Sum.elim w fun q : E.τ × ι => shiftDerivation q.1 (w q.2)) (Sum.elim x fun q => v q.1 q.2)

def ConeCoordinateHeightBound : Prop := ∀ (s g b k : ℕ) (𝒞 : Cone) (𝓗 : ConePolynomialData 𝒞 g) (E : IndependentParameterField) [DecidableEq E.τ] [Nonempty E.τ]
  (F : Type) [Field F] [NumberField F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) a₀ (T : E.τ → 𝒞.θ) shiftDerivation (x : 𝒞.θ ⊕ 𝒞.η → F) v E₀
  (col : Fin k → E.τ × 𝓗.E), 𝓗.Sized2 s → 𝓗.BoxEstimates → b ≤ s → 𝓗.HasWeightedFrobeniusRelations b s → finrank ℚ F ≤ s →
  ForGenericSequence s E w (.inl a₀) (.inl ∘ T) shiftDerivation x v → 𝓗.InOpenLocus w → aeval w (𝓗.D E₀) ≠ 0 → (∃ f, aeval w (𝒞.W f) ≠ 0) →
  isMaximalNonzeroMinor (fun e q => 𝓗.relationPairing w a₀ (fun l => shiftDerivation q.1 (w l)) e q.2) col →
  let π := minorDet (fun e (q : E.τ × 𝓗.E) => 𝓗.relationPairing x a₀ (v q.1) e q.2) col
  Exceptional2 (G s) (x ∘ .inl ∘ T) ∨ logHeight (fun E => aeval x (𝓗.D E)) +
    (g - k) * logHeight (fun f => aeval x (𝒞.W f)) ≤ logHeight π + (g - k) * (𝒞.k₁ + 1) * logHeight (x ∘ .inl) +
      (logHeight π + logHeight (x ∘ .inl) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

def relativeHeightBound : Prop := ∀ (s : ℕ) (θ : Type) [Fintype θ] (E : IndependentParameterField) [DecidableEq E.τ] (L L' : Type) [Field L]
  [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (w : θ → E.K) a₀ T shiftDerivation (y : θ → L) (v : E.τ → θ → L'),
  finrank ℚ L ≤ s → ForGenericSequence s E w a₀ T shiftDerivation (algebraMap L L' ∘ y) v → Exceptional2 (G s) (y ∘ T) ∨
    relativeLogHeight3 L (auxiliaryValue2 (algebraMap L L' ∘ y) v) ≤
      (card E.τ + 1 + 1 / (s + 1 : ℝ)) * logHeight y + Real.log |(discr L : ℝ)| + G s

def genericSequenceOrExceptional : Prop := ∀ (s : ℕ) (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (a₀ : ι), card ι ≤ s → (∀ i, Bounded2 s (ρ i)) → IsRegularSystemAt T ρ x → x a₀ = 1 →
  Exceptional2 (G s) (fun t : T => x t) ∨ ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K)
    (h : AlgebraicIndependent ℚ fun t : T => w t) (shiftDerivation : T → Derivation ℚ K K) (v : T → ι → F),
      ForGenericSequence (G s) (IndependentParameterField.mk K T _ h) w a₀ Subtype.val shiftDerivation x v

def goodConditionParameter (g n : ℕ) : ℕ := 100 * (g + 1) ^ 2 * (n + 1)

def forallGroupLevels (P : ∀ (_ _ _ : ℕ) (θ η L L' : Type) [Fintype θ] [Fintype η] [Field L] [NumberField L] [Field L'],
    (θ → L) → (θ ⊕ η → L') → Prop) : Prop :=
  ∀ (s g n b : ℕ) (𝒞 : Cone) (𝓗 : ConePolynomialData 𝒞 g) (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (y : 𝒞.θ → L) (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀, 𝓗.Sized2 s → 𝓗.BoxEstimates → b + n ≤ s → 𝓗.HasWeightedFrobeniusRelations b s →
    𝓗.Good (goodConditionParameter g n) s y x a₀ E₀ → P s g n 𝒞.θ 𝒞.η L L' y x

def ImportedBelow (g n C : ℕ) {θ L : Type} [Field L] [NumberField L] (y : θ → L) : Prop :=
  2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C

def ForwardStep : Prop := forallGroupLevels fun s g n θ η _ _ _ _ _ _ _ y x => ∀ s', s ≤ s' → ∀ (T : Finset (θ ⊕ η))
  (ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ), (∀ t ∈ T, t.isLeft) → (∀ i, Bounded2 s' (ρ i)) → IsRegularSystemAt T ρ x →
    Exceptional2 (G s') (fun t : T => x t) ∨ ImportedBelow g n (G s') y

def UniformImportedBelow : Prop := forallGroupLevels fun s g n _ _ _ _ _ _ _ _ _ y _ => ImportedBelow g n (G s) y

def QuantitativeInputs : Prop := Specialization12.TranscendenceBasisAlgSize G ∧ Specialization12.PolynomialBoundProperties2 G ∧ Specialization12.GeometricBoundProperties G ∧ Specialization12.BoundedRelativeNormalization G ∧
  Specialization12.BoundedPrimitiveElement3 G ∧ Specialization12.PolynomialBoundOfEvaluationSize G

def liftMetricVolumeBound : Prop := ∀ G G', Lift G G' → metricVolumeHeightBound G'
def liftRelativeHeightBound : Prop := ∀ G G', Lift G G' → QuantitativeInputs G → V.Main7.ShiftedDimensionBounds G → relativeHeightBound G'
def liftGenericSequence : Prop := ∀ G G', Lift G G' → QuantitativeInputs G → genericSequenceOrExceptional G'
def chartsReduction : Prop := ∀ G G', IteratedLift 1 G G' → ForwardStep G → UniformImportedBelow G'

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
