/- Reading edition
States the quantitative steps passing from degree one to general degree via power sums of
roots, Hensel-type Witt bounds, derivative ideals, coordinate stability, and finite label
families, with implications chained through growth lifts.
-/

import P.ExplicitBounds.E.EffectiveHeightReductionStatements
import P.ExplicitBounds.W.WittFiltrationAndChartReductionStatements
import P.ExplicitBounds.W.WittPerturbationPrinciples

noncomputable section
namespace ArithBounds.EffectiveChain

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module _root_.StatementData
open Fintype (card)
open WittChartReduction Construction6 PeriodBounds WittPerturbations
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def henselRootWeightBound : Prop :=
  ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S)
      (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
      g.natDegree ≤ N → (∀ k, wittWeightAtMost p K n x c (g.coeff k)) → g.eval θ = 0 →
      u * ((derivative g).eval θ).coeff 0 = 1 →
      wittWeightAtMost p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
      wittWeightAtMost p K n x c (WittVector.teichmuller p u) → wittWeightAtMost p K n x c' θ

def powerSumWittMembership : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : CoordPolynomial K fun _ : ζ => n)
      (y : Ω),
      (∀ i, (rootDerivativeProduct ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weightAtMost p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, rootDerivativeProduct ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ evaluatedFiltration p K n x k'

def powerSumPolynomialExists : Prop :=
  ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, ArithmeticCore.V.Vojta.Bounded2 (G (N + E)) τ ∧ RepresentsRootDerivativePowerSum E τ

def powerSumAuxiliaryExists : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (M g : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g →
    complexityBounded g 𝒜 → ArithmeticCore.V.Vojta.Bounded2 g τ →
    ∃ ℬ, complexityBounded (G g) ℬ ∧ ChartReduction 𝒜 M τ ℬ

def auxiliaryWittTransfer : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
    ∀ (γ σ ν ζ φ : Type) (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
      𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) →
      𝒜.hasSimpleRootsOffDenominator I → RepresentsRootDerivativePowerSum E τ → ChartReduction 𝒜 M τ ℬ →
      ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) f Q₀,
        vanishesOnIdeal I c →
        pointwiseBoundedRepresentation 𝒜 p n k c f Q₀ →
          ∃ R' ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k', ℬ.wittEvaluationIdentity p n c f Q₀ R'

def auxiliaryHeightTransfer : Prop :=
  ∀ (γ σ ν ζ φ : Type) (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.hasSimpleRootsOffDenominator I → RepresentsRootDerivativePowerSum E τ →
        ChartReduction 𝒜 M τ ℬ →
    heightAlgebraicity ℬ I d e δ C r ρ → heightAlgebraicity 𝒜 I d e δ C r ρ

end Covers

open MvPolynomial

def wittPerturbationFamily : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : FrameSpecialization γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), satisfiesFrameIdentities 𝓜 I → hasRootAndInverseRepresentatives 𝓜 I →
    frameSpecializationBounded g 𝓜 → ∃ N ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K),
      0 < n → vanishesOnIdeal I c →
      ∃ ρ : CoordinateFamily p Φ (CoordPolynomial (TruncWittPoly K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : CoordinateFamily p (Fin s) A) (Θ : WittVector p A)
        (v : CoordinateFamily p Φ A),
        IsFrameSolution 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : WittMultiIndex fun _ : Fin s => n, t ≤ indexWeight p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (theta3 : WittVector p A) (v' : CoordinateFamily p Φ A),
          IsFrameSolution 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) theta3 v' ∧
          ∀ f, coeffsAgreeBelow n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def derivativeCoordStability : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : FrameSpecialization γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), satisfiesFrameIdentities 𝓜 I → hasRootAndInverseRepresentatives 𝓜 I →
    frameSpecializationBounded g 𝓜 → ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)), vanishesOnIdeal I c →
      ∀ (κ : TowerIndex Φ B s) (l E k : ℕ) Q R, R ∈ weightAtMost p _ _ 1 k → κ.CoordDual 𝓜 l E p n c Q R →
      ∀ J, indexWeight p 1 J ≤ t →
        ∃ R', R' ∈ weightAtMost p _ _ 1 (k + D' : ℕ) ∧ κ.CoordDual 𝓜 l (E + D') p n c (D p _ J Q) R'

def derivativeIdealContainsLift : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : TruncWittPoly K n (Fin s)), Q ≠ 0 →
    Q ∈ weightAtMost p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → WittMultiIndex fun _ : Fin s => n) (A : Fin m → TruncWittPoly K n (Fin s))
      (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ wittFrobeniusSubstitution p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, indexWeight p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weightAtMost p _ K 1 e

def derivativeShiftCoordBound : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : FrameSpecialization γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), satisfiesFrameIdentities 𝓜 I → hasRootAndInverseRepresentatives 𝓜 I →
    frameSpecializationBounded g 𝓜 → ∀ n : ℕ, 0 < n →
    ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p), vanishesOnIdeal I c →
      ∀ Q₀ : TruncWittPoly (PrimeCoordinates.PrimeFieldClosure p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ weightAtMost p _ _ 1 k →
      ∃ (m : ℕ) (Q A : Fin m → TruncWittPoly (PrimeCoordinates.PrimeFieldClosure p) n (Fin s))
        (h : MvPolynomial (Fin s) (PrimeCoordinates.PrimeFieldClosure p)),
        h ≠ 0 ∧ h.totalDegree ≤ e ∧ wittFrobeniusSubstitution p _ _ h = ∑ i, A i * Q i ∧
        ∀ i, A i ∈ weightAtMost p _ _ 1 e ∧
          ∀ (κ : TowerIndex Φ B s) (l E : ℕ) R₀, R₀ ∈ weightAtMost p _ _ 1 k → κ.CoordDual 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ weightAtMost p _ _ 1 e ∧
              TowerIndex.CoordDual 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def projectiveActionExists : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : FrameSpecialization γ s Φ B)
      (g₀ : ℕ),
    frameSpecializationBounded g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧
    ∀ I : Ideal (MvPolynomial γ ℤ), satisfiesFrameIdentities 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), vanishesOnIdeal I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : ProjectiveLineAction Λ 𝒜 s g ρ Φ B),
      IsUniversalProjectiveLineAction 𝓜 c M

def labelBounded (g : ℕ) {Φ B : Type} {s : ℕ} (κ : TowerIndex Φ B s) : Prop :=
  (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def auxiliaryFromLabels : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : FrameSpecialization γ s Φ B)
    (φ : Type) [Fintype φ] (κ : φ → TowerIndex Φ B s) (l D g : ℕ), frameSpecializationBounded g 𝓜 →
    l + D + card φ ≤ g → (∀ f, labelBounded g (κ f)) →
    ∃ 𝒜 : MonicEquationData γ (Fin s ⊕ Bool) (TowerConstants2 Φ s) φ, complexityBounded (G g) 𝒜 ∧
      (∀ I, satisfiesFrameIdentities 𝓜 I → 𝒜.hasSimpleRootsOffDenominator I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (f : φ) Q R,
        (κ f).CoordDual 𝓜 l D p n c Q R → 𝒜.wittEvaluationIdentity p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        evalParamsAndVars c t 𝓜.dl ≠ 0 → evalAtRoot c t ϑ 𝓜.W = 0 →
        (∀ f, evalParamsAndVars c t 𝓜.dl * v f = evalAtRoot c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        evalParamsAndVars c x 𝒜.D ≠ 0 ∧ evalAtRoot c x ϑ 𝒜.W = 0 ∧
          (∀ f i, evalAtRoot c x ϑ (𝒜.z f i) / evalParamsAndVars c x 𝒜.D =
              (κ f).expTower 𝓜 v u i) ∧
          ∀ f, evalAtRoot c x ϑ (𝒜.β f) / evalParamsAndVars c x 𝒜.D = (κ f).evalFrameMonomial 𝓜 l D v u

def FiniteBoundedConfigurations : Prop :=
  ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
    {κ : TowerIndex Φ B s | labelBounded g κ}.Finite ∧
      {κ : TowerIndex Φ B s | labelBounded g κ}.ncard ≤ G g

def labelFamilyEffective : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : FrameSpecialization γ s Φ B) (g : ℕ),
    0 < s → frameSpecializationBounded g 𝓜 →
    ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
      ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), satisfiesFrameIdentities 𝓜 I →
        HasCommonBoundedCoordinateDual 𝓜 I {κ | κ.IsAdmissible5 l c W A} l D n k (max k A)

def labelHeightAlgebraicity : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : FrameSpecialization γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (n k g : ℕ) (C : ℝ), satisfiesFrameIdentities 𝓜 I →
    hasRootAndInverseRepresentatives 𝓜 I → frameSpecializationBounded g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (TowerIndex Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ),
      g + l + D + p₀ + d ≤ g' → C' ≤ g' → 1 ≤ g' * r → (∀ κ ∈ 𝒞, labelBounded g' κ) →
      HasCommonBoundedCoordinateDual 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
        (a : InfinitePlace F → TowerIndex Φ B s) (b : FinitePlace F → TowerIndex Φ B s),
        1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) →
        ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
        evalParamsAndVars c t 𝓜.dl ≠ 0 → evalAtRoot c t ϑ 𝓜.W = 0 →
        (∀ f, evalParamsAndVars c t 𝓜.dl * v f = evalAtRoot c t ϑ (𝓜.el f)) →
        (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).expTower 𝓜 v u i) ≤ 1) →
        (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).expTower 𝓜 v u i) ≤ 1) →
        d * J ≤ ArithBounds.negativeLocalLogSum
            (fun κ : TowerIndex Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a b →
                ArithBounds.hasSmallHeightRelation e (r * J) t

def henselRoot_holds : Prop := ∀ G G', ArithmeticCore.V.Vojta.IteratedLift 1 G G' → henselRootWeightBound G'

def powerSum_of_hensel : Prop := ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → henselRootWeightBound G → powerSumWittMembership G'

def powerSumPolynomial_holds : Prop := ∀ G G', ArithmeticCore.V.Vojta.IteratedLift 1 G G' → powerSumPolynomialExists G'

def powerSumAuxiliary_holds : Prop := ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → powerSumAuxiliaryExists G'

def auxiliaryWitt_of_powerSum : Prop :=
  trivialChartDescentStatement → ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → powerSumWittMembership G → auxiliaryWittTransfer G'

def generalDegree_of_degreeOne : Prop :=
  auxiliaryHeightTransfer → ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → powerSumPolynomialExists G → powerSumAuxiliaryExists G →
    auxiliaryWittTransfer G → ArithmeticCore.V.Vojta.TransferCertificate.holdsForDegree G (· = 1) →
      ArithmeticCore.V.Vojta.TransferCertificate.holdsForDegree G' fun _ => True

def perturbation_holds : Prop :=
  FilteredApproximateFixedPoint → WittRootLifting2 → ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → wittPerturbationFamily G'

def coordStability_of_perturbation : Prop :=
  WittHomogenization → ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → wittPerturbationFamily G → derivativeCoordStability G'

def derivativeIdeal_holds : Prop :=
  WittHomogenization → ∀ G G', ArithmeticCore.V.Vojta.IteratedLift 1 G G' → derivativeIdealContainsLift G'

def shiftCoord_of_stability : Prop :=
  ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → derivativeCoordStability G → derivativeIdealContainsLift G → derivativeShiftCoordBound G'

def projectiveAction_holds : Prop := ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → projectiveActionExists G'

def auxiliaryFromLabels_holds : Prop := ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → auxiliaryFromLabels G'

def labelCount_holds : Prop := ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → FiniteBoundedConfigurations G'

def labelFamily_of_action : Prop :=
  WittCoordinateDualLifting → (∀ (p : ℕ) [Fact p.Prime], WittAuxiliaryPolynomialExists p (PrimeCoordinates.PrimeFieldClosure p)) →
    ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → projectiveActionExists G → labelFamilyEffective G'

def labelHeight_of_components : Prop :=
  ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → derivativeShiftCoordBound G → auxiliaryFromLabels G → FiniteBoundedConfigurations G →
    (ArithmeticCore.V.Vojta.TransferCertificate.holdsForDegree G fun _ => True) → labelHeightAlgebraicity G'

def final_of_labelFamily : Prop :=
  AuxiliaryLocalSumLowerBound → ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → labelFamilyEffective G → labelHeightAlgebraicity G →
      ArithmeticCore.V.Vojta.FrameDegreeBound G'

end ArithBounds.EffectiveChain
