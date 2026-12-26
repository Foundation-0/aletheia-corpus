/- Reading edition
Defines quantitative bounds and reductions linking Witt evaluations, model construction,
specialization, number field approximation, and descent to uniform polynomial relations
with controlled degree and coefficient heights.
-/

import P.Arithmetic.N.NormProductsAndDifferentIdealBoundsPart2
import P.AdditionalResults.P.PublicTriadModuleReexport
import P.Vojta.H.HeightTransferAndDerivationBounds

noncomputable section
namespace ArithmeticCore.GridBoundary.Height5
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Height Module StatementData V V.AuxiliaryTower V.Vojta V.Vojta.Field V.Vojta.TransferCertificate
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)
variable (G : ℕ → ℕ)

def UniformHeightAlgebraicity (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.Unramified2 I →
    boundedFrobeniusRepresentation 𝒜 I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → periodRepresentationBound g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ PeriodSmallAuxPolynomialBound 𝒜 I d e δ C r ρ

def UniformModelFrobeniusCertificate : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype B] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n g : ℕ),
  ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ImportedModelSize g 𝓜 → 0 < n →
  ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (PrimeFieldClosure p), VanishesOnIdeal I c → modelHomogeneousWitnesses 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ weightAtMost p _ _ 1 e ∧ ∀ f, R i f ∈ weightAtMost p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] T Θ (v : CoordinateFamily p Φ S),
          WittConstruction.IsPoint2 𝓜 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = normalizedWittEval (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (PrimeFieldClosure p) _ T (wittFrobeniusSubstitution p (fun _ : Fin s => n) _ h) = ∑ i, ev (PrimeFieldClosure p) _ T (A i) * q i

def BoundedModelConstruction : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (𝒢 : Finset X.K), Sized2 g X y c w → IsAdmissible8 g y 𝒢 → 0 < X.s →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ImportedModel γ X.s Φ Unit) (ϑ : X.K) (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A)
      (hWitness : ∀ f, v f ∈ A), ImportedModelSize (G g) 𝓜 ∧ AlgOfSize2 (G g) y ϑ ∧ (∀ f, AlgOfSize2 (G g) y (v f)) ∧
      ModelRelationsHold 𝓜 (Derivations2.differenceChartEquations c) ∧ HasCoordinateWitnesses 𝓜 (Derivations2.differenceChartEquations c) ∧ WittConstruction.IsPoint2 𝓜 c X.T ϑ v ∧
      (∀ x ∈ 𝒢, x = 0 ∨ ∃ f, v f = x) ∧
      ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), VanishesOnIdeal (Derivations2.differenceChartEquations c) c' →
        WittConstruction.IsPoint2 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, hWitness f⟩ = v' f

def CommonWittEvaluationWitnesses (X : DerivationFrame) (S 𝒢 : Finset X.K) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (PrimeFieldClosure p),
    ∃ (m : ℕ) (R : Fin m → ψ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n), (∀ i f, R i f ∈ weightAtMost p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeFieldClosure p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ 𝒢, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = normalizedWittEval (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def UniformRelationFromWittWitnesses : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ ι ψ ζ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Fintype ψ] [Fintype ζ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ)
  (S 𝒢 : Finset X.K), Sized2 g X y c w → n + k + card ψ + card ζ ≤ g → IsAdmissible8 g y S → IsAdmissible8 g y 𝒢 →
    (∀ f, β f ≠ 0 ∧ AlgOfSize2 g y (β f) ∧ ∀ j, AlgOfSize2 g y (z f j)) → 0 < n → CommonWittEvaluationWitnesses X S 𝒢 β z n k →
    ∃ 𝒢' : Finset X.K, IsAdmissible8 (G g) y 𝒢' ∧ ∀ (E : Type) [Field E] [NumberField E] (g₁ g₂ : ℕ) (δ C r : ℝ),
      g + finrank ℚ E ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ → g₁ ≤ g₂ → 1 ≤ g₂ * r → ∀ (x : RationalPoint2 X.K E) (J : ℝ)
        (a : InfinitePlace E → ψ) (b : FinitePlace E → ψ), (∀ f ∈ 𝒢', f ∈ x.A) →
        G g₂ * (1 + Real.log |(discr E : ℝ)|) ≤ J → (∀ j, G g₂ * ht (x.val (c j)) ≤ J) → (∀ l, ht (x.val (w l)) ≤ C * J) →
        (∀ (v : FinitePlace E) j, v (x.val (z (b v) j)) ≤ 1) → (∀ (v : InfinitePlace E) j, v (x.val (z (a v) j)) ≤ 1) →
        δ * J ≤ negativeLocalLogSum (fun f => x.val (β f)) a b → HasBoundedRelation (G g₁) (r * J) fun i => x.val (X.T i)

def UniformWittRootFiltrationBound : Prop := ∀ n d : ℕ, ∃ c ≤ G (n + d), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      PeriodRepresentation.evalSpace p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def UniformWittRootProductWeightBound : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' ≤ G (n + d + k), ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : CoordPolynomial (PrimeFieldClosure p) fun _ : η => n), R ∈ weightAtMost p _ _ 1 k → ∃ R' : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ weightAtMost p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, normalizedWittEval ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (PrimeFieldClosure p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'

def PowerBasisCoefficientSizeBound : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ ι L : Type) [Fintype τ] [Fintype γ] [Fintype ι] [Field L]
  [Algebra X.K L] [FiniteDimensional X.K L] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (θ : L), Sized2 g X y c w →
    finrank X.K L ≤ g → IntermediateField.adjoin X.K {θ} = ⊤ → AlgOfSize2 g (algebraMap X.K L ∘ y) θ →
    ∀ a : Fin (finrank X.K L) → X.K, AlgOfSize2 g (algebraMap X.K L ∘ y) (∑ j, a j • θ ^ (j : ℕ)) →
      ∀ j, AlgOfSize2 (G g) y (a j)

def BoundedDependenceOrSpecialization : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ ι L μ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Field L] [Algebra X.K L] [FiniteDimensional X.K L] [Fintype μ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (x : μ → L),
  Sized2 g X y c w → card μ ≤ g → (∀ i, AlgOfSize2 g (algebraMap X.K L ∘ y) (x i)) →
    (∃ (h : μ → L) (i₀ : μ), h i₀ = 1 ∧ ∑ i, h i * x i = 0 ∧ ∀ i, AlgOfSize2 (G g) (algebraMap X.K L ∘ y) (h i) ∧
      ∃ q : Polynomial X.κ, q.Monic ∧ q.natDegree ≤ G g ∧ (∀ j, AlgOfSize2 (G g) y (q.coeff j : X.K)) ∧
        (q.map X.κ.subtype).aeval (h i) = 0) ∨
    (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * x i = 0 → h = 0) ∧
    ∃ H : Finset L, IsAdmissible8 (G g) (algebraMap X.K L ∘ y) H ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : RationalPoint2 L Ω), (∀ f ∈ H, f ∈ z.A) → (∀ j, z.val (algebraMap _ L (c j)) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (x i)

def UniformChartNormWittBound : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (X : DerivationFrame) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L)
  (τ γ' ι : Type) [Fintype τ] [Fintype γ'] [Fintype ι] (y : τ → X.K) (c₀ : γ' → X.K) (w : ι → X.K), Sized2 g X y c₀ w →
    n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ + card ψ ≤ g → periodRepresentationBound g 𝒜 →
    (∀ j, AlgOfSize2 g y (c j)) → (∀ l, AlgOfSize2 g (algebraMap X.K L ∘ y) (t l)) → AlgOfSize2 g (algebraMap X.K L ∘ y) ϑ →
    0 < n → 0 < d → 𝒜.Unramified2 I → BoundedFrobeniusDualCertificate 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → VanishesOnIdeal I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => evalCoeffPoly c' t ϑ (𝒜.β f) / evaluationHom2 c' t 𝒜.D
    evalCoeffPoly c' t ϑ 𝒜.W = 0 → evaluationHom2 c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → GaussianRayAgreement X.K L d fun f i => evalCoeffPoly c' t ϑ (𝒜.z f i) / evaluationHom2 c' t 𝒜.D, (∀ j, (κ j).lossWeight β (n * k) ≠ 0) →
      (∀ j i, AlgOfSize2 g y ((κ j).expTower i)) → ∃ k' ≤ G g, ∃ S 𝒢, IsAdmissible8 (G g) y S ∧ IsAdmissible8 (G g) y 𝒢 ∧
        CommonWittEvaluationWitnesses X S 𝒢 (fun j => (κ j).inverseNormProduct β (n * k) (n ^ 3 * k)) (fun j => (κ j).expTower) n k'

def IdealApproximationBound : Prop := ∀ d : ℕ, ∃ C ≤ (G d : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def UniformChartApproximationBound : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M g : ℕ) (C : ℝ), 0 < N →
  card φ + card ζ + d₀ + N + M ≤ g → C ≤ g → ∃ C' ≤ (G g : ℝ),
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → GaussianRayAgreement E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).lossWeight β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).expTower i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).expTower i) ≤ 1) ∧
      negativeLocalLogSum β a b - M * Real.log |(discr F : ℝ)| - C' ≤ negativeLocalLogSum (fun j => (κ j).inverseNormProduct β N M) (fun _ => 0) b'

def UniformPowerBasisDiscriminantBounds : Prop := ∀ d₀ : ℕ, ∃ C ≤ (G d₀ : ℝ), ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def SumProductStateReduction : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : SumProductState σ)
  (c : S.γ → F) (t : σ → F), card σ ≤ g → S.Size2 g → S.FieldInequalityAt c t →
  (Exceptional2 g (S.restrictedCoordinates c t) → ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G g) ∧ S'.FieldInequalityAt c' t ∧
    Set.range c' = Set.range c ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (HasBoundedRelation g r fun i : S.T => t i) → ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G g) ∧ S'.FieldInequalityAt c' t ∧
    (∀ j, ∃ j', c' j' = c j) ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def SumProductUniformDichotomy : Prop := ∀ G G', IteratedLift 2 G G' → SumProductStateReduction G → ∀ (g₀ : ℕ) (γ τ E : Type) [Fintype γ] [Fintype τ]
  [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), card γ + card τ ≤ g₀ → (∀ j, G' g₀ * ht (c j) ≤ J) → 0 ≤ J →
    ¬ ∀ (g g' : ℕ) (r : ℝ) (S : SumProductState τ) (c' : S.γ → E), g₀ ≤ g → g ≤ g' → G g' ≤ G' g₀ → 1 ≤ g' * r → S.Size2 g →
      S.FieldInequalityAt c' y → (∀ j, ∃ j', c' j' = c j) → (∀ j', G g' * ht (c' j') ≤ J) →
      Exceptional2 (G g) (S.restrictedCoordinates c' y) ∨ HasBoundedRelation (G g) (r * J) fun i : S.T => y i

def LocalLogSumRelationAtScale {γ σ ν ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C r ρ : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → evaluationHom2 c t 𝒜.D ≠ 0 → evalCoeffPoly c t ϑ 𝒜.W = 0 → (∀ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalCoeffPoly c t ϑ (𝒜.z (b w) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalCoeffPoly c t ϑ (𝒜.z (a v) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ negativeLocalLogSum (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b →
      HasBoundedRelation e (r * J) fun l => t (.inl l)

def HasBoundedIdealGenerators (g : ℕ) {γ : Type} (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ s : Set (MvPolynomial γ ℤ), (∀ f ∈ s, Bounded2 g f) ∧ I = Ideal.span s

def UniformWittCertificateRelationBound (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (δ C r : ℝ), 0 < n → 0 < k → 𝒜.Unramified2 I →
    BoundedFrobeniusDualCertificate 𝒜 I n k e p₀ → n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ ≤ g → periodRepresentationBound g 𝒜 → HasBoundedIdealGenerators g I →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ LocalLogSumRelationAtScale 𝒜 I d e (n ^ 3 * k) δ C r ρ good

def DegreeOneHeightAlgebraicityReduction : Prop := ∀ G G', Lift G G' → weightedCopiesToRelation G → AuxiliaryLinearCombinationNormBound G → LinearPeriodPolynomialEncodingBound G →
  SpecializationDegreeAndLogHouseBounds G → QuotientHeightBound G → UniformHeightAlgebraicity G' (· = 1)
def HeightAlgebraicityFromDegreeOne : Prop := ∀ G G', Lift G G' → WittRootWeightedSpanBound G → RootDerivativePowerSumBound G → LevelDownwardClosureBound G →
  UniformHeightAlgebraicity G (· = 1) → UniformHeightAlgebraicity G' fun _ => True
def ModelCertificateFromPerturbation : Prop := ∀ G G', Lift G G' → WittRootWeightedSpanBound G → WittCoordinatePerturbationBound G → FrobeniusLiftDerivativeSpanBound G →
  UniformModelFrobeniusCertificate G'
def ModelConstructionFromChartDescent : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → ChartDescentStatement G → BoundedModelConstruction G'
def WittRelationFromModelConstruction : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → finiteSetHeightStatement G → BoundedModelConstruction G →
  UniformModelFrobeniusCertificate G → (UniformHeightAlgebraicity G fun _ => True) → UniformRelationFromWittWitnesses G'
def UniformBoundsFromParameterComplexity : Prop := ∀ G G', IteratedLift 1 G G' → ReducedRepresentativeLogHouseBound G → Size2.BoxEstimates G → parameterComplexityStatement G →
  UniformWittRootFiltrationBound G' ∧ UniformWittRootProductWeightBound G' ∧ PowerBasisCoefficientSizeBound G' ∧ BoundedDependenceOrSpecialization G' ∧ IdealApproximationBound G' ∧ UniformChartApproximationBound G' ∧
    UniformPowerBasisDiscriminantBounds G' ∧ SumProductStateReduction G'
def ChartNormFromUniformRootProducts : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → UniformWittRootProductWeightBound G → PowerBasisCoefficientSizeBound G →
  BoundedDependenceOrSpecialization G → UniformChartNormWittBound G'
def UniformPrimitiveRootRelationReduction : Prop := SumProductUniformDichotomy → ∀ G G', IteratedLift 3 G G' → Size2.BoxEstimates G →
  V.Main7.HeightTransfer2.AlgebraicRootSizeBound G → FieldGenusBound G → finiteFamilyBounds G →
  finiteSetHeightStatement G → QuotientHeightBound G → UniformRelationFromWittWitnesses G → UniformChartNormWittBound G → PowerBasisCoefficientSizeBound G →
  BoundedDependenceOrSpecialization G → UniformChartApproximationBound G → UniformPowerBasisDiscriminantBounds G → HoldsAbove G SumProductStateReduction → UniformWittCertificateRelationBound G' HasLargePrimePrimitiveRoot
def UniformPrimitiveRootRemoval : Prop := ∀ G G', Lift G G' → UniformWittCertificateRelationBound G HasLargePrimePrimitiveRoot → UniformWittCertificateRelationBound G' fun _ _ _ => True

end ArithmeticCore.GridBoundary.Height5
