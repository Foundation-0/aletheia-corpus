/- Reading edition
Defines bounded Frobenius dual certificates and formulates reductions through Witt root
products, chart norms, specialization, and number field approximation to bounded
polynomial relations.
-/

import P.Arithmetic.W.WittGridBoundaryReductions
import P.Vojta.U.UnramifiedPeriodReductionFramework
import P.Vojta.P.PolynomialRelationsAndTowerHeights
import P.Arithmetic.S.SuperellipticHeightBoundReductions

noncomputable section
namespace ArithmeticCore.GridBoundary
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData V
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def BoundedFrobeniusDualCertificate {γ σ ν ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (PrimeFieldClosure p), VanishesOnIdeal I c →
    ∃ (m : ℕ) (Q A : Fin m → CoordPolynomial (PrimeFieldClosure p) fun _ : σ => n) (R : Fin m → φ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n)
      (h : MvPolynomial σ (PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ wittFrobeniusSubstitution p _ _ h = ∑ i, A i * Q i ∧
      ∀ i f, R i f ∈ weightAtMost p _ _ 1 k ∧ 𝒜.CoordDual p n c f (Q i) (R i f)

def LocalLogSumRelationBound {γ σ ν ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → evaluationHom2 c t 𝒜.D ≠ 0 → evalCoeffPoly c t ϑ 𝒜.W = 0 → (∀ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalCoeffPoly c t ϑ (𝒜.z (b w) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalCoeffPoly c t ϑ (𝒜.z (a v) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ negativeLocalLogSum (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b →
      HasBoundedRelation e (r * J) fun l => t (.inl l)

def LocalLogSumBoundStatement (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ), 0 < n → 0 < k → 𝒜.Unramified2 I → BoundedFrobeniusDualCertificate 𝒜 I n k e p₀ →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, LocalLogSumRelationBound 𝒜 I d e (n ^ 3 * k) δ C good

def HasLargePrimePrimitiveRoot (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (m j : ℕ) (ζ : F), m.Prime ∧ IsPrimitiveRoot ζ m ∧ finrank ℚ F = j * (m - 1) ∧ j ^ 2 < m
def RemovePrimitiveRootRestriction : Prop := WittRelations2.SimpleRootDiscriminantBound → LocalLogSumBoundStatement HasLargePrimePrimitiveRoot → LocalLogSumBoundStatement fun _ _ _ => True

structure GaussianRayAgreement (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type} (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  hPrimitive11 : IntermediateField.adjoin E {θ} = ⊤
  hDecomp57 : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace GaussianRayAgreement
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ] {z : φ → ζ → F}
  (κ : GaussianRayAgreement E F d z)
def lossWeight (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def derivAtRoot : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def inverseNormProduct (β : φ → F) (N M : ℕ) : E := (Algebra.norm E (κ.lossWeight β N) * Algebra.norm E κ.derivAtRoot ^ M)⁻¹
def expTower : Fin d ⊕ (φ × Option ζ) × Fin d → E := Sum.elim κ.g fun q => κ.a q.1 q.2
end GaussianRayAgreement

def WittRootCoordinateFiltrationBound : Prop := ∀ n d : ℕ, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      PeriodRepresentation.evalSpace p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def WittRootProductWeightBound : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : CoordPolynomial (PrimeFieldClosure p) fun _ : η => n), R ∈ weightAtMost p _ _ 1 k → ∃ R' : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ weightAtMost p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, normalizedWittEval ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (PrimeFieldClosure p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'
def RootProductFromFiltration : Prop := PeriodRepresentation.weightedSpanLawsStatement → PeriodRepresentation.rootSumWeightStatement → WittRootCoordinateFiltrationBound → WittRootProductWeightBound

def PrimitiveElementSpecialization : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (θ : L) (H : Finset L),
  IntermediateField.adjoin K {θ} = ⊤ → ∃ G : Finset K, ∀ A : Subring K, (∀ y ∈ G, y ∈ A) →
    ∃ (g : Polynomial A) (A' : Subring L) (hθ : θ ∈ A') (hA : ∀ y : A, algebraMap K L y ∈ A'),
      g.map A.subtype = minpoly K θ ∧ (∀ y ∈ H, y ∈ A') ∧ ∀ (S : Type) [CommRing S] (χ : A →+* S) (θ' : S),
        g.eval₂ χ θ' = 0 → ∃ χ' : A' →+* S, χ' ⟨θ, hθ⟩ = θ' ∧ ∀ y : A, χ' ⟨_, hA y⟩ = χ y

def LinearIndependenceSpecialization : Prop := ∀ (X : DerivationFrame) (L μ : Type) [Field L] [Algebra X.K L] [FiniteDimensional X.K L]
  [Fintype μ] (y : μ → L),
  (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * y i = 0 → h = 0) →
    ∃ (S : Finset X.K) (H : Finset L), (∀ s ∈ S, s ∈ X.κ) ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : RationalPoint2 L Ω), (∀ g ∈ H, g ∈ z.A) → (∀ s ∈ S, z.val (algebraMap _ L s) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (y i)

def GridBoundaryHypothesis : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ) (X : DerivationFrame) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L), 0 < n → 0 < d → 𝒜.Unramified2 I →
    BoundedFrobeniusDualCertificate 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → VanishesOnIdeal I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => evalCoeffPoly c' t ϑ (𝒜.β f) / evaluationHom2 c' t 𝒜.D
    evalCoeffPoly c' t ϑ 𝒜.W = 0 → evaluationHom2 c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → GaussianRayAgreement X.K L d fun f i => evalCoeffPoly c' t ϑ (𝒜.z f i) / evaluationHom2 c' t 𝒜.D, (∀ j, (κ j).lossWeight β (n * k) ≠ 0) →
      ∃ k', specializedHomogeneousWitnesses X (fun j => (κ j).inverseNormProduct β (n * k) (n ^ 3 * k)) (fun j => (κ j).expTower) n k'
def ChartNormBoundFromRootProduct : Prop :=
  WittConstruction.HomogeneousClearing → PeriodRepresentation.WittSplittingOfSeparableReduction → WittRootProductWeightBound → PrimitiveElementSpecialization → LinearIndependenceSpecialization → GridBoundaryHypothesis

def NumberFieldApproximationBounds : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def MonogenicModuloLargePrime : Prop := ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  (𝔭 : Ideal (𝓞 E)), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭 →
    ∃ θ : 𝓞 F, (Algebra.adjoin (𝓞 E) {θ}).toSubmodule ⊔ 𝔭 • ⊤ = ⊤

def importedCharts : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M : ℕ) (C : ℝ), 0 < N → ∃ C' : ℝ,
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → GaussianRayAgreement E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).lossWeight β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).expTower i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).expTower i) ≤ 1) ∧
      negativeLocalLogSum β a b - M * Real.log |(discr F : ℝ)| - C' ≤ negativeLocalLogSum (fun j => (κ j).inverseNormProduct β N M) (fun _ => 0) b'
def HeightToPairBoundStep : Prop := NumberFieldApproximationBounds → MonogenicModuloLargePrime → importedCharts

def PowerBasisAndDiscriminantBounds : Prop := ∀ d₀ : ℕ, ∃ C : ℝ, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def UniformExclusionFromSpecialization : Prop := ∀ (γ τ : Type) [Fintype γ] [Fintype τ]
  (AffineWeightedSystem : ℝ → ∀ (E : Type) [Field E] [NumberField E], ℝ → (γ → E) → (τ → E) → Prop),
  (∀ ρ ρ', ρ ≤ ρ' → ∀ (E : Type) [Field E] [NumberField E] J c y, AffineWeightedSystem ρ E J c y → AffineWeightedSystem ρ' E J c y) →
  (∀ (γ' : Type) [Fintype γ'] (X : DerivationFrame) (c : γ ⊕ γ' → X.K) (y : τ → X.K) (T₀ : Fin X.s → τ),
    X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = y ∘ T₀ →
    IntermediateField.adjoin ℚ (Set.range (Sum.elim c y)) = ⊤ → ∃ (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (z : RationalPoint2 X.K E), (∀ g ∈ G, g ∈ z.A) →
        (∀ j, ht (z.val (c j)) ≤ ρ * J) → AffineWeightedSystem ρ E J (fun j => z.val (c (.inl j))) (fun l => z.val (y l)) →
        HasBoundedRelation e (η * J) fun i => z.val (X.T i)) →
  ∃ ρ > (0 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), 0 ≤ J →
    (∀ j, ht (c j) ≤ ρ * J) → ¬ AffineWeightedSystem ρ E J c y
def ExclusionFromDerivationAndLifting : Prop :=
  DualDerivationsExist → SmallHeight.OpenLocusPointLifting → SmallHeight.OpenLocusAlgebraicityTransfer → SmallHeight.AlgebraicDependenceTransfer → UniformExclusionFromSpecialization

def PrimitiveRootRelationReduction : Prop := gridBoundaryHeightStatement → GridBoundaryHypothesis → PrimitiveElementSpecialization → importedCharts → PowerBasisAndDiscriminantBounds → UniformExclusionFromSpecialization →
  SmallHeight.GeneratedFieldHeightBound → LocalLogSumBoundStatement HasLargePrimePrimitiveRoot

end ArithmeticCore.GridBoundary
