/- Reading edition
Declares the quantitative statements of a Witt-vector transfer argument, including Hensel
root weights, power-sum memberships, label counts and auxiliary transfers, with step
propositions deriving each statement from lifted growth functions.
-/

module
public import P.Vojta.E.EffectiveHeightTransferStatementsPart2
public import P.Vojta.U.UnramifiedPeriodReductionFrameworkPart2
public import P.Vojta.A.AuxiliaryTowerCriterionAssemblyPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module StatementData ArithmeticCore.V.PeriodRepresentation ArithmeticCore.V.AuxiliaryTower ArithmeticCore.V.WittConstruction
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement)
open ArithmeticCore.UniformSelection.SplitGadget (UniformCoordPolynomial QuantitativeInputs)
open ArithmeticCore.UniformSelection.Approximation3 (ChartTree)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def WittRootWeightedSpanBound : Prop := ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, WittWeightBound p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → WittWeightBound p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    WittWeightBound p K n x c (WittVector.teichmuller p u) → WittWeightBound p K n x c' θ

def LossWeightPowerSumFiltrationBound : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : CoordPolynomial K fun _ : ζ => n) (y : Ω),
    (∀ i, (lossWeight ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weightAtMost p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, lossWeight ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ evalSpace p K n x k'

def RootDerivativePowerSumBound : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Bounded2 (G (N + E)) τ ∧ RepresentsLossWeightPowerSum E τ

def LevelDownwardClosureBound : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → periodRepresentationBound g 𝒜 → Bounded2 g τ →
    ∃ ℬ, periodRepresentationBound (G g) ℬ ∧ IsTrivialReduction 𝒜 M τ ℬ

def PointwiseToCoordDualBound : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.Unramified2 I → RepresentsLossWeightPowerSum E τ → IsTrivialReduction 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) f Q₀, VanishesOnIdeal I c → HasWeightedCoordDualIdentity 𝒜 p n k c f Q₀ →
      ∃ R' ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k', ℬ.CoordDual p n c f Q₀ R'

def PeriodTransferOfLevelDownwardClosure : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.Unramified2 I → RepresentsLossWeightPowerSum E τ → IsTrivialReduction 𝒜 M τ ℬ →
    PeriodSmallAuxPolynomialBound ℬ I d e δ C r ρ → PeriodSmallAuxPolynomialBound 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def WittCoordinatePerturbationBound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ImportedModelSize g 𝓜 → ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → VanishesOnIdeal I c → ∃ ρ : CoordinateFamily p Φ (CoordPolynomial (UniformCoordPolynomial K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : CoordinateFamily p (Fin s) A) (Θ : WittVector p A) (v : CoordinateFamily p Φ A),
        IsPoint2 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : WittMultiIndex fun _ : Fin s => n, t ≤ indexWeight p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (thetaBase2 : WittVector p A) (v' : CoordinateFamily p Φ A),
          IsPoint2 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) thetaBase2 v' ∧ ∀ f, WittCoeffAgreement n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def CoordDualDerivativeBound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ImportedModelSize g 𝓜 →
  ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t), ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)), VanishesOnIdeal I c → ∀ (κ : FrameExponentData Φ B s) (l E k : ℕ) Q R,
    R ∈ weightAtMost p _ _ 1 k → κ.CoordDual 𝓜 l E p n c Q R → ∀ J, indexWeight p 1 J ≤ t →
      ∃ R', R' ∈ weightAtMost p _ _ 1 (k + D' : ℕ) ∧ κ.CoordDual 𝓜 l (E + D') p n c (D p _ J Q) R'

def FrobeniusLiftDerivativeSpanBound : Prop := ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : UniformCoordPolynomial K n (Fin s)), Q ≠ 0 → Q ∈ weightAtMost p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → WittMultiIndex fun _ : Fin s => n) (A : Fin m → UniformCoordPolynomial K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ wittFrobeniusSubstitution p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, indexWeight p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weightAtMost p _ K 1 e

def ScaledCoordDualBound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ImportedModelSize g 𝓜 →
  ∀ n : ℕ, 0 < n → ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p), VanishesOnIdeal I c → ∀ Q₀ : UniformCoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ weightAtMost p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → UniformCoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) n (Fin s))
      (h : MvPolynomial (Fin s) (PrimeCoordinates.PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ wittFrobeniusSubstitution p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weightAtMost p _ _ 1 e ∧ ∀ (κ : FrameExponentData Φ B s) (l E : ℕ) R₀, R₀ ∈ weightAtMost p _ _ 1 k → κ.CoordDual 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ weightAtMost p _ _ 1 e ∧ FrameExponentData.CoordDual 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def ChartTreeRealizationBound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B)
  (g₀ : ℕ), ImportedModelSize g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧ ∀ I : Ideal (MvPolynomial γ ℤ), ModelRelationsHold 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), VanishesOnIdeal I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : ChartTree Λ 𝒜 s g ρ Φ B), IsCompatibleChart 𝓜 c M

def labelBoundedBy (g : ℕ) {Φ B : Type} {s : ℕ} (κ : FrameExponentData Φ B s) : Prop := (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def TowerPeriodRepresentationBound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B)
  (φ : Type) [Fintype φ] (κ : φ → FrameExponentData Φ B s) (l D g : ℕ), ImportedModelSize g 𝓜 → l + D + card φ ≤ g →
  (∀ f, labelBoundedBy g (κ f)) → ∃ 𝒜 : PeriodRepresentation γ (Fin s ⊕ Bool) (TowerConstants2 Φ s) φ, periodRepresentationBound (G g) 𝒜 ∧
    (∀ I, ModelRelationsHold 𝓜 I → 𝒜.Unramified2 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (f : φ) Q R,
      (κ f).CoordDual 𝓜 l D p n c Q R → 𝒜.CoordDual p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 → (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      evaluationHom2 c x 𝒜.D ≠ 0 ∧ evalCoeffPoly c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalCoeffPoly c x ϑ (𝒜.z f i) / evaluationHom2 c x 𝒜.D = (κ f).expTower 𝓜 v u i) ∧
        ∀ f, evalCoeffPoly c x ϑ (𝒜.β f) / evaluationHom2 c x 𝒜.D = (κ f).evalFrameMonomial 𝓜 l D v u

def BoundedLabelCount : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
  {κ : FrameExponentData Φ B s | labelBoundedBy g κ}.Finite ∧ {κ : FrameExponentData Φ B s | labelBoundedBy g κ}.ncard ≤ G g

def TowerWittPolynomialBound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (g : ℕ),
  0 < s → ImportedModelSize g 𝓜 → ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
    ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), ModelRelationsHold 𝓜 I →
      StageSizeCondition 𝓜 I {κ | κ.Admissible3 l c W A} l D n k (max k A)

def SmallAuxPolynomialOfAuxiliaryTower : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ImportedModelSize g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (FrameExponentData Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ), g + l + D + p₀ + d ≤ g' → C' ≤ g' →
    1 ≤ g' * r → (∀ κ ∈ 𝒞, labelBoundedBy g' κ) → StageSizeCondition 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → FrameExponentData Φ B s) (b : FinitePlace F → FrameExponentData Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 →
          (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).expTower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).expTower 𝓜 v u i) ≤ 1) →
          d * J ≤ negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a b → HasBoundedRelation e (r * J) t

def henselRootWeightStep : Prop := ∀ G G', IteratedLift 1 G G' → WittRootWeightedSpanBound G'
def powerSumMembershipStep : Prop := ∀ G G', Lift G G' → WittRootWeightedSpanBound G → LossWeightPowerSumFiltrationBound G'
def powerSumPolynomialStep : Prop := ∀ G G', IteratedLift 1 G G' → RootDerivativePowerSumBound G'
def powerSumAuxiliaryStep : Prop := ∀ G G', Lift G G' → LevelDownwardClosureBound G'
def auxiliaryWittTransferStep : Prop := CoordinateExistence → ∀ G G', Lift G G' → LossWeightPowerSumFiltrationBound G → PointwiseToCoordDualBound G'
def AllDegreesTransferOfDegreeOne : Prop := PeriodTransferOfLevelDownwardClosure → ∀ G G', Lift G G' → RootDerivativePowerSumBound G → LevelDownwardClosureBound G →
  PointwiseToCoordDualBound G → PeriodTransferForDegrees G (· = 1) → PeriodTransferForDegrees G' fun _ => True
def perturbationFamilyStep : Prop := ApproxFixedPointExists → PolynomialRootLifting → ∀ G G', Lift G G' → WittCoordinatePerturbationBound G'
def derivativeCoordStabilityStep : Prop := HomogeneousClearing → ∀ G G', Lift G G' → WittCoordinatePerturbationBound G → CoordDualDerivativeBound G'
def derivativeIdealLiftStep : Prop := HomogeneousClearing → ∀ G G', IteratedLift 1 G G' → FrobeniusLiftDerivativeSpanBound G'
def derivativeShiftCoordStep : Prop := ∀ G G', Lift G G' → CoordDualDerivativeBound G → FrobeniusLiftDerivativeSpanBound G → ScaledCoordDualBound G'
def projectiveActionStep : Prop := ∀ G G', Lift G G' → ChartTreeRealizationBound G'
def auxiliaryFromLabelsStep : Prop := ∀ G G', Lift G G' → TowerPeriodRepresentationBound G'
def BoundedLabelCountOfLift : Prop := ∀ G G', Lift G G' → BoundedLabelCount G'
def labelFamilyEffectiveStep : Prop := frameConstructionStatement → (∀ (p : ℕ) [Fact p.Prime], UniformSelection.Approximation3.ChartTreeReductionBound p (PrimeCoordinates.PrimeFieldClosure p)) →
  ∀ G G', Lift G G' → ChartTreeRealizationBound G → TowerWittPolynomialBound G'
def labelHeightAlgebraicityStep : Prop := ∀ G G', Lift G G' → ScaledCoordDualBound G → TowerPeriodRepresentationBound G → BoundedLabelCount G →
  (PeriodTransferForDegrees G fun _ => True) → SmallAuxPolynomialOfAuxiliaryTower G'
def placeSumConclusionStep : Prop := AuxiliaryTowerChoice → ∀ G G', Lift G G' → TowerWittPolynomialBound G → SmallAuxPolynomialOfAuxiliaryTower G →
  ImportedModelRelationBound G'

end ArithmeticCore.V.Vojta.TransferCertificate
