/- Reading edition
Packages Prop statements for a Hecke-orbit zero argument. Conjugate theta coordinates
transfer vanishing orders and weights, and these combine to give a zero of auxiliary
functions at a bounded Hecke translate.
-/

import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AlgebraicIdempotentExists
open Matrix Complex Filter Topology Asymptotics
open Transfer4 (RulePiece queryKey Lower2 Eqv logT IsAdaptedPoint ForwardStep)
open W (reindexRat AdmissibleExtension isIrreducibleDatum IntegralBoundedRelation IsBoundedAlgebraic HasBoundedRepresentative Le ExplicitAbc CoordinateRankEmbedding scaledOrbitSet GaussianRayAgreement)
open SubdataAndModularForms (hasBoundedRepresentationData)
open E (ComplexSubfield absoluteGaloisGroup)
open GeometricPointStabilizers (SymplecticGrowth isAutomorphicOfWeight GradingRep IsSeparatedSet ThetaHeightUnderHeckeBound)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (AlgNumbers)

def ValuationDecayExponentBound : Prop := ∀ p (v : RulePiece p) (k : ComplexSubfield) (ι κ : Type) [Fintype κ] (s : Finset ι) (a : ι → ℂ) (b : ι → κ → ℂ) (w : ℕ)
  (B H T : ℝ), FiniteDimensional ℚ k → 0 ≤ B → 0 ≤ H → (∀ i ∈ s, a i ≠ 0 ∧ Le B w (a i) (b i) ∧ HasBoundedRepresentative H (b i)) →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ k, σ z = z) → ∃ i ∈ s, v.ν (σ (a i)) ≤ (⨆ j, v.ν (σ (b i j))) ^ w * (p : ℝ) ^ (-T)) →
    T ≤ 2 * Module.finrank ℚ k * s.card * (B + w * H)
def GaloisStableDenominatorBound : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ), W.Int X Set.univ k a b →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ AlgNumbers, σ z = z) → ∀ x ∈ X, ∃ x' ∈ X, ∃ s : ℂ, σ ∘ b x = s • b x' ∧ σ (a x) = s ^ k * a x') →
    ∃ (d : ℕ) (B : ℝ), 0 < d ∧ IntegralBoundedRelation X B k (fun x => d * a x) b
def VanishingOrderBigOCharacterization : Prop := (∀ (D : Datum2) (c : FunctionalTranscendence.ThetaCoordinateChange D) f, ∀ v ∈ c.Ω, ∀ m,
    IsAdaptedPoint D f (c.pt v) m ↔ (fun w => f (c.pt w)) =O[𝓝 v] fun w => ‖w - v‖ ^ m) ∧
  ∀ N (φ : (Fin N → ℂ) → ℂ) v m, AnalyticAt ℂ φ v → (φ =O[𝓝 v] (fun w => ‖w - v‖ ^ (m + 1)) ↔
    φ v = 0 ∧ ∀ a, (fun w => fderiv ℂ φ w (Pi.single a 1)) =O[𝓝 v] fun w => ‖w - v‖ ^ m)

def AdaptedPointTransferByGaloisCompatibility : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y y' u (N m w : ℕ) (ι : Type) (F F' : ι → Vec2 D.n ℝ → ℂ), 0 < N → 3 ∣ N →
  σ (C.ζ 3) = C.ζ 3 → C.GaloisCompatibleData σ y y' u → (∀ i, D.IsAutomorphicForm N w (F i) ∧ D.IsAutomorphicForm N w (F' i)) → (∀ x ∈ D.X, ∃ i, F i x ≠ 0) →
  (∀ x x', C.IsConjugateAtLevel σ u N x x' → NonzeroScalarProportional (fun i => σ (F i x)) fun i => F' i x') → ∀ i, IsAdaptedPoint D (F i) y m → IsAdaptedPoint D (F' i) y' m
def ConjugateModularFormTransfer : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) N k, 0 < N → 3 ∣ N → HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k → ∃ r, 0 < r ∧ ∀ σ y y' u κ B f,
  σ (C.ζ 3) = C.ζ 3 → C.GaloisCompatibleData σ y y' u → D.IsAutomorphicForm N (k * (r * κ)) f → (∀ x ∈ D.X, Le B (r * κ) (f x) (C.θ 3 x)) →
    ∃ f', D.IsAutomorphicForm N (k * (r * κ)) f' ∧ ∀ x x', C.IsConjugateAtLevel σ u N x x' →
      ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ f' x' = s ^ (r * κ) * σ (f x)
def integralHomogeneousDescent : Prop := ∀ (D : Datum2) (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) N k w n B (ψ : Fin n → Vec2 D.n ℝ → ℂ),
  (∀ i, D.IsAutomorphicForm N k fun x => θ x i) → (∀ i, D.IsHolomorphicAtIdentity (ψ i) ∧ IntegralBoundedRelation D.X B w (ψ i) θ) → ∀ r, 0 < r → ∃ (e : ℕ) (f : Vec2 D.n ℝ → ℂ), 0 < e ∧
    D.IsAutomorphicForm N (k * (r * (e * n * w))) f ∧ ∀ x ∈ D.X, Le (r * (e * n * B)) (r * (e * n * w)) (f x) (θ x) ∧
      (f x = 0 → ∃ γ ∈ D.level2 N, ∃ i, ψ i (act2 γ x) = 0) ∧
      ∀ m, (∀ γ ∈ D.level2 N, ∃ i, IsAdaptedPoint D (ψ i) (act2 γ x) m) → IsAdaptedPoint D f x (r * (e * m))
def approxClosure (D : Datum2) (p E N : ℕ) : Set (SquareMatrix D.n ℚ) := {g | D.Hom D g ∧ (∃ j, p ^ j ≤ E ∧ Lower2 (p ^ j) g) ∧ Eqv p N g 1}
def SchemeClassFromZeroBound : Prop := ∀ (D : Datum2) (p E N : ℕ), p.Prime → N.Coprime p →
  (∀ g ∈ approxClosure D p E N, ∀ γ ∈ D.level2 3, queryKey γ.1 * g * queryKey γ⁻¹.1 ∈ approxClosure D p E N ∧ (γ ∈ D.level2 N → queryKey γ.1 * g ∈ approxClosure D p E N)) ∧
  ∃ s : Finset (SquareMatrix D.n ℚ), s.card ≤ E ^ (2 * D.n ^ 2) ∧ ↑s ⊆ approxClosure D p E N ∧
    ∀ g ∈ approxClosure D p E N, ∃ γ ∈ D.level2 N, ∃ g₀ ∈ s, g = queryKey γ.1 * g₀
def transferAcrossDomain : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y u (p E N : ℕ), p.Prime → logT p N → C.GaloisCompatibleData σ y y u →
  ∀ g' ∈ approxClosure D p E N, ∃ g ∈ approxClosure D p E N, C.IsConjugateAtLevel σ u N (reindexRat g y) (reindexRat g' y)

variable (S : Scheme2)
def HeckeTranslateZeroStatement : Prop := ∀ D, hasBoundedRepresentationData D → ∃ c : ℕ, ∀ (X B : ℝ) N k x y p (v : RulePiece p) (E n w m : ℕ) (ψ : Fin n → Vec2 D.n ℝ → ℂ), logT p N →
  (S.C D).Support2 k x → (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y X → (Module.finrank ℚ k + E : ℝ) ≤ X → 0 ≤ B →
  ForwardStep (S.C D) v E N x y → (∀ i, D.IsHolomorphicAtIdentity (ψ i) ∧ IntegralBoundedRelation D.X B w (ψ i) ((S.C D).θ 3)) →
  (∀ γ ∈ D.level2 3, ∀ u u₀, absoluteGaloisGroup (S.C D) k y u → absoluteGaloisGroup (S.C D) k x u₀ → sameValueAt N (u N * γ.1) (u₀ N) →
    ∃ i, IsAdaptedPoint D (ψ i) (act2 γ x) m) → n * (w + B) * (X + 2) ^ c < m → ∃ g ∈ approxClosure D p E N, ∃ i, ψ i (reindexRat g y) = 0
def HeckeZeroFromIngredients : Prop := ValuationDecayExponentBound → AdaptedPointTransferByGaloisCompatibility → ConjugateModularFormTransfer → integralHomogeneousDescent → SchemeClassFromZeroBound → transferAcrossDomain → ThetaHeightUnderHeckeBound S → HeckeTranslateZeroStatement S

def encodedChartWitness {D₀ D : Datum2} {thetaIndex κ : Type} [Fintype thetaIndex] (θ : Vec2 D₀.n ℝ → thetaIndex → ℂ) (z : Vec2 D.n ℝ → κ → ℂ) (α : SymplecticGrowth D₀ D) (w w' : ℕ)
    (B : ℝ) : Prop := D₀.Hom D α ∧ 0 < w ∧ 0 < w' ∧ 0 ≤ B ∧ ∃ j, D₀.IsHolomorphicAtIdentity j ∧ (∀ x ∈ D₀.X, j x ≠ 0) ∧
  ∀ i, IntegralBoundedRelation D₀.X B w' (fun x => j x * z (reindexRat α x) i ^ w) θ
def FaithfulEmbeddingsFromColumns : Prop := ∀ (D₀ D : Datum2) (thetaIndex κ : Type) [Fintype thetaIndex] [Fintype κ] (θ : _ → thetaIndex → ℂ) (z : _ → κ → ℂ) (α : SymplecticGrowth D₀ D) w w' B,
  encodedChartWitness θ z α w w' B → (∀ x ∈ D₀.X, ∀ η, 0 ≤ η → z (reindexRat α x) ≠ 0 → HasBoundedRepresentative η (θ x) → HasBoundedRepresentative (B + w' * η) (z (reindexRat α x))) ∧
    ∀ k B' F, D.IsHolomorphicAtIdentity F → IntegralBoundedRelation D.X B' k F z → ∃ ψ, D₀.IsHolomorphicAtIdentity ψ ∧ IntegralBoundedRelation D₀.X (w * B' + k * B) (k * w') ψ θ ∧
      ∀ x ∈ D₀.X, (ψ x = 0 → F (reindexRat α x) = 0) ∧ ∀ m, IsAdaptedPoint D F (reindexRat α x) m → IsAdaptedPoint D₀ ψ x m
def HasBoundedAnnihilatingPolynomial {D : Datum2} (C : D.ThetaFamilyData) : Prop := ∃ y ∈ D.X, ∃ η, HasBoundedRepresentative η (C.θ 3 y)
def thetaComparisonOfDegreeBounds : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) r w (z : Vec2 D.n ℝ → Fin r → ℂ) Δ, HasBoundedAnnihilatingPolynomial C → CoordinateRankEmbedding D 3 w z Δ → scaledOrbitSet D 3 w (C.θ 3) z →
  ∃ (ρ : ℂ) (d k : ℕ) (B : ℝ), ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ ExplicitAbc D.X B d k w (fun x => ρ • z x) (C.θ 3)
def consequencesOfThetaComparison : Prop := ∀ D₀, hasBoundedRepresentationData D₀ → HasBoundedAnnihilatingPolynomial (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X →
  ∃ (r w : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ), CoordinateRankEmbedding D 3 w z ((X + 2) ^ c) ∧ scaledOrbitSet D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, GaussianRayAgreement D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, AdmissibleExtension D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      encodedChartWitness ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def ThetaComparisonAssembly : Prop := SubdataAndModularForms.boundedIntegralityClosure → thetaComparisonOfDegreeBounds → FaithfulEmbeddingsFromColumns → SubdataAndModularForms.ModelProjectiveEmbeddingBounds S → consequencesOfThetaComparison S ∧ ThetaHeightUnderHeckeBound S

def modularFormSpanningBound : Prop := ∀ n, ∃ c : ℕ, ∀ (D : Datum2) Γ M Z Ξ, D.n ≤ n → GradingRep D Γ M → IsSeparatedSet D Γ Z Ξ → ∀ j k : ℕ, (Z + 2) ^ c * (j + 1) ≤ k →
  ∃ f : Fin (Ξ.card * j ^ complexDimension2 D.L D.y₀) → Vec2 D.n ℝ → ℂ, (∀ i, isAutomorphicOfWeight D Γ k (f i)) ∧
    ∀ a : _ → ℂ, (∀ y ∈ Ξ, IsAdaptedPoint D (fun x => ∑ i, a i * f i x) y k) → a = 0

end PureShimura2.AlgebraicIdempotentExists
