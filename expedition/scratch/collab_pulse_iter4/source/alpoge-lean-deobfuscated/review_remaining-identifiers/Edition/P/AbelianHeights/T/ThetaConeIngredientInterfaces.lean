/- Reading edition
Defines even theta characteristics, theta gradients, harmonic theta pairings with
polynomials, and the propositions about separation, heights, gradient relations, cone data
and lifts that later files combine into the main estimates.
-/

module
public import P.AbelianHeights.T.ThetaPointHeightDiscriminantBound
public import P.AbelianHeights.H.HeightBoundStatementCatalog
public import P.AbelianHeights.A.AdmissibleRelationInterfaces
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.C.ComputableThetaHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype Matrix CyclotomicSpecialization
open scoped Nat

variable {g M : ℕ}

abbrev EvenChar (g M : ℕ) : Type := {e : ThetaCharacteristic g M // ∀ j, Even (e.1 j : ℕ) ∧ Even (e.2 j : ℕ)}

def thetaGradient2 (τ : Matrix (Fin g) (Fin g) ℂ) (e : EvenChar g M) (j : Fin g) : ℂ := weightedThetaSeries2 {j} M τ 0 e

def harmonicPairing (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M × ThetaCharacteristic g M)
    (P : MvPolynomial (Fin g) ℂ) : ℂ := ∑' n : (Fin g → ℤ) × (Fin g → ℤ),
  let u : Fin g → ℝ := fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M
  let u' : Fin g → ℝ := fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M
  eval (fun j => u j + Complex.I * u' j) P * thetaExpTerm τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) u *
    thetaExpTerm τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) u'

def cramerRowPoly (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → EvenChar g M) × Fin g) :
    MvPolynomial (Fin g) ℂ := ((Matrix.of fun i l => C (thetaGradient2 τ (q.1 i) l)).updateRow q.2 X).det

def harmonicProduct (τ : Matrix (Fin g) (Fin g) ℂ) {s D : ℕ} (q : (Fin s → ThetaCharacteristic g M × ThetaCharacteristic g M) ×
    (Fin D → Fin s × (Fin g → EvenChar g M) × Fin g)) : ℂ :=
  ∏ j, harmonicPairing τ (q.1 j) (∏ i with (q.2 i).1 = j, cramerRowPoly τ (q.2 i).2)

def HoldsAtAdmissibleLevels (M₀ : ℕ → ℕ → ℕ) (P : ∀ (g _ M : ℕ) (_ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L]
    [NumberField L], (L →+* ℂ) → (ThetaCharacteristic g M → L) → Prop) : Prop :=
  ∀ g n, 2 ≤ g → 0 < M₀ g n ∧ ∀ M, 0 < M → M₀ g n ∣ M → ∀ τ, sourceSiegel τ → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : ThetaCharacteristic g M → L), isScaledEmbedding i (thetaConstant M τ) y → P g n M τ L i y

variable (M₀ : ℕ → ℕ → ℕ) (G : ℕ → ℕ)

def HarmonicSeparation : Prop := HoldsAtAdmissibleLevels M₀ fun g n M τ _ _ _ _ _ => ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : ThetaCharacteristic g M × ThetaCharacteristic g M, harmonicPairing τ c P ≠ 0

def HarmonicHeightBound : Prop := HoldsAtAdmissibleLevels M₀ fun g n M τ L _ _ i y => ∀ s D, s + D ≤ n →
  ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : _ → L'),
    i'.comp (algebraMap L L') = i ∧ isScaledEmbedding i' (harmonicProduct (M := M) (s := s) (D := D) τ) w ∧
      relativeLogHeight3 L w ≤ (D * (g + 1) + 2 * s + 1) * logHeight y + G (g + n + M) * finrank ℚ L

def DeterminantHeightCondition : Prop := HoldsAtAdmissibleLevels M₀ fun g n M τ L _ _ i y =>
  let D := fun E : Fin g → EvenChar g M => gradientThetaDet M τ (Subtype.val ∘ E)
  D ≠ 0 ∧ ∀ w : _ → L, isScaledEmbedding i D w →
    (g + 2 - 1 / (n + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + n + M) * finrank ℚ L

def SubstitutionHeightCondition : Prop := HoldsAtAdmissibleLevels M₀ fun g n M τ L _ _ i y => ∀ (H : EvenChar g M → Fin g → L)
  (Λ : Matrix (Fin g) (Fin g) ℂ), (∀ e, thetaGradient2 τ e = (i ∘ H e) ᵥ* Λ) → ∀ D ≤ 2 * g ^ 3,
    HomogeneousSubstitutionHeightLowerBound H D ((D - 1 / (n + 1 : ℝ)) * logHeight y - G (g + n + M) * finrank ℚ L)

def IsGradientRelationFamily (s : ℕ) (R : ThetaCharacteristic g M → EvenChar g M → EvenChar g M → ThetaCharacteristic g M →
    MvPolynomial (Option (ThetaCharacteristic g M)) ℤ) : Prop := ∀ a e e',
  (∀ c, Bounded2 s (R a e e' c) ∧ (R a e e' c).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) ∧
  ∀ τ, sourceSiegel τ → let r := fun c => aeval (fun o : Option _ => o.elim (thetaRootOfUnity M) (thetaConstant M τ)) (R a e e' c)
    ∑ c, r c * thetaConstant M τ c = 0 ∧ ∀ j k, 2 ^ g * thetaConstant M τ a ^ 2 *
      (thetaGradient2 τ e j * thetaGradient2 τ e' k + thetaGradient2 τ e k * thetaGradient2 τ e' j) = ∑ c, r c * weightedThetaSeries2 {j, k} M τ 0 c

def GradientRelationsExist : Prop := ∀ g M, 0 < M → 2 ∣ M → ∃ R, IsGradientRelationFamily (g := g) (M := M) (G (g + M)) R

def thetaConeData (T : ThetaConeRealization g M) (R : ThetaCharacteristic g M → EvenChar g M → EvenChar g M →
    ThetaCharacteristic g M → MvPolynomial (Option (ThetaCharacteristic g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : ConePolynomialData T.cone g where
  E := EvenChar g M
  D E := T.D (Subtype.val ∘ E)
  R a e e' c := aeval (fun o : Option _ => o.elim T.root fun b => X (.inl (T.thetaEquiv.symm b))) (R (T.thetaEquiv a) e e' (T.thetaEquiv c))
  U := U

def ForAdmissibleConeData (P : ∀ (g M _ : ℕ) (T : ThetaConeRealization g M), ConePolynomialData T.cone g → Prop) : Prop :=
  ∀ (g M s : ℕ) (T : ThetaConeRealization g M) R U, IsAdmissibleLevel g M → BoundedConeDatum T s → IsGradientRelationFamily s R →
    (∀ α, Bounded2 s (U α) ∧ ∃ n a : ℕ, n ∣ s ! ^ a ∧ T.cone.Δ α = n • U α) → P g M s T (thetaConeData T R U)

def ConeDataSized : Prop := ForAdmissibleConeData fun _ _ s _ 𝓗 => 𝓗.Sized2 (G s)

def BoxEstimatesHold : Prop := ForAdmissibleConeData fun _ _ _ _ 𝓗 => 𝓗.BoxEstimates

def ModelFrameExists : Prop := ForAdmissibleConeData fun g M s T 𝓗 =>
  ∃ (N : ℕ) (F : ScaledDerivationSetup T.cone.CoordinateRing3 (ThetaFiberFractionField g) g) (ι : 𝓗.E → F.Target5), T.N₀ ∣ N ∧ N ∣ (G s)! ∧
    F.badLocus ∣ (G s)! ∧ F.rank ≤ G s ∧ F.orderBound4 ≤ G s ∧ card F.Source2 ≤ s ∧
    (∀ a, ∃ c, F.coord a = fiberTheta M c) ∧ Nonempty (T.ThetaFramePresentation N F) ∧
    isFactorizationCompatible F ι (𝓗.indeterminateValues2 rfl (Ideal.Quotient.mk T.cone.I))

def ColumnExchangeHolds : Prop := ForAdmissibleConeData fun _ _ s _ 𝓗 => ∃ b ≤ G s, 𝓗.HasWeightedFrobeniusRelations b (G s)

def ThetaConeTangentParametrization : Prop := ∀ (g M : ℕ) (T : ThetaConeRealization g M) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), sourceSiegel τ → κ ≠ 0 →
  (∃ E, gradientThetaDet M τ E ≠ 0) → ∃ x : T.cone.θ ⊕ T.cone.η → ℂ, (∀ P ∈ T.cone.I, aeval x P = 0) ∧
    (∀ a, x (.inl a) = κ * thetaConstant M τ (T.thetaEquiv a)) ∧ aeval x T.root = thetaRootOfUnity M ∧
    (∀ f, aeval x (T.cone.W f) = T.c * κ ^ thetaFrameExponent g * thetaFrameDeterminant M τ (T.frameEquiv f)) ∧
    (∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * gradientThetaDet M τ E) ∧ (∃ α, aeval x (T.cone.Δ α) ≠ 0) ∧
    ∀ v, ConePolynomialData.IsConeTangent T.cone x v → ∃ (μ : ℂ) (B : Matrix (Fin g) (Fin g) ℂ), B.IsSymm ∧
      ∀ a, v (.inl a) = μ * x (.inl a) + ∑ j, ∑ k, B j k * weightedThetaSeries2 {j, k} M τ 0 (T.thetaEquiv a)

def ScaledThetaLiftExistence : Prop := ForAdmissibleConeData fun g M s T 𝓗 => ∀ N, M₀ g N ∣ M → ∀ τ, sourceSiegel τ → ∀ (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L) a₀, isScaledEmbedding i (thetaConstant M τ) y →
  y (T.thetaEquiv a₀) = 1 → ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (x : _ → L') (E₀ : _),
    𝓗.Good N (G (s + N + finrank ℚ L)) (y ∘ T.thetaEquiv) x a₀ E₀

def AdmissibleConesExist (M₁ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₁ g ∧ ∀ M, 0 < M → M₁ g ∣ M →
  IsAdmissibleLevel g M ∧ ∀ s₀, ∃ s, s₀ ≤ s ∧ s ≤ G (g + M + s₀) ∧ ∃ T : ThetaConeRealization g M, BoundedConeDatum T s

def auxDegree2 (g n : ℕ) : ℕ := 100 * (g + 1) ^ 8 * (n + 1)

def SeparationWithHeights : Prop := HarmonicSeparation M₀ ∧ ∀ G G', IteratedLift 1 G G' → HarmonicHeightBound M₀ G' ∧ DeterminantHeightCondition M₀ G'
def SubstitutionHeightReduction : Prop := ∀ M₁ G G', Lift G G' → HarmonicSeparation M₁ → HarmonicHeightBound M₁ G → DeterminantHeightCondition M₁ G →
  SubstitutionHeightCondition (fun g n => M₁ g (auxDegree2 g n)) G'
def GradientRelationsLift : Prop := ∀ G G', Lift G G' → GradientRelationsExist G'
def ConeDataSizedLift : Prop := ∀ G G', Lift G G' → ConeDataSized G'
def ModelFrameLift : Prop := ∀ G G', Lift G G' → IsAdmissibleGrowth G → CechVanishingBound G → ModelFrameExists G'
def ColumnExchangeLift : Prop := atlasDataExists → existsAdmissibleRelations → columnExchangeOfGoodReduction →
  ∀ G G', Lift G G' → IsAdmissibleGrowth G → ModelFrameExists G → ColumnExchangeHolds G'
def LeftBaseConditionReduction : Prop := ThetaConeTangentParametrization → ∀ M₁ M₂ M₃ G G', Lift G G' →
  (diagonalLogSumBoundWith M₁ fun g n M d => G (g + n + M) * d) → DeterminantHeightCondition M₂ G → SubstitutionHeightCondition M₃ G →
    ScaledThetaLiftExistence (fun g n => M₁ g n * M₂ g n * M₃ g n) G'
def discriminantHeightBound3 : Prop := diagonalThetaFactorization → BoxEstimatesHold → ∀ M₁ M₂ G G', Lift G G' → (∀ g n, 2 ≤ g → 0 < M₂ g n) →
  AdmissibleConesExist G M₁ → GradientRelationsExist G → ConeDataSized G → ColumnExchangeHolds G → ScaledThetaLiftExistence M₂ G → UniformImportedBelow G →
    thetaHeightDiscriminantBound2 (fun g n => M₁ (max g 2) * M₂ (max g 2) (goodConditionParameter (max g 2) n)) fun g n M d => G' (g + n + M + d)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
