/- Reading edition
States analytic convergence, injectivity stability, trace-algebra extension, trace-ball
and Galois deformation hypotheses for theta families, together with rigidity, conjugate
existence and level transport properties used in the main construction.
-/

import P.PureShimura.V.VectorFieldJetsAndConjugationAxioms
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5
open Matrix Complex Filter Topology
open Siegel2 (NonzeroScalarProportional)
open EntrywiseAnalyticAt (domainActionMatrix)

def LocallyUniformPropagation : Prop := ∀ (N : ℕ) (ι : Type) (𝓕 : Filter ι) (S : Set (Fin N → ℂ)) (F : ι → (Fin N → ℂ) → ℂ) f (C : ℝ), IsOpen S →
  IsPreconnected S → AnalyticOnNhd ℂ f S → (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (F i) S ∧ ∀ v ∈ S, ‖F i v‖ ≤ C) →
  ∀ p ∈ S, ∀ O ∈ 𝓝 p, TendstoUniformlyOn F f 𝓕 O → TendstoLocallyUniformlyOn F f 𝓕 S
def ApproximableFamily {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (𝓕 : Filter ι) (O : Set E)
    (Φ' : ι → E → F) (Φ : E → F) : Prop := AnalyticOnNhd ℂ Φ O ∧ (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (Φ' i) O) ∧ TendstoUniformlyOn Φ' Φ 𝓕 O
def InjectiveLimitStability : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (n : ℕ) (𝓕 : Filter ι) (a : E),
  ∀ O ∈ 𝓝 a, ∀ (Φ : E → Fin n → ℂ) Φ', Module.finrank ℂ E = n → Function.Injective (fderiv ℂ Φ a) → ApproximableFamily 𝓕 O Φ' Φ →
  (∃ O' ∈ 𝓝 a, ∀ᶠ i in 𝓕, Set.InjOn (Φ' i) O') ∧ ∀ liftedPhi, ApproximableFamily 𝓕 O liftedPhi Φ → ∃ x : ι → E, Tendsto x 𝓕 (𝓝 a) ∧
    (∀ᶠ i in 𝓕, Φ' i (x i) = liftedPhi i a) ∧ ∀ (r : E → ℂ) r' r'' (P : MvPolynomial (Option (Fin n)) ℂ) (P' : ι → MvPolynomial (Option (Fin n)) ℂ),
      ApproximableFamily 𝓕 O r' r → ApproximableFamily 𝓕 O r'' r → (∀ i, (P' i).support ⊆ P.support) → (∀ m, Tendsto (fun i => (P' i).coeff m) 𝓕 (𝓝 (P.coeff m))) →
      (∀ᶠ i in 𝓕, ∀ p ∈ O, MvPolynomial.eval (fun b => b.elim (r' i p) (Φ' i p)) (P' i) = 0 ∧
        MvPolynomial.eval (fun b => b.elim (r'' i p) (liftedPhi i p)) (P' i) = 0) →
      (∃ᶠ p in 𝓝 a, MvPolynomial.eval (fun b => b.elim (r p) (Φ p)) (MvPolynomial.pderiv none P) ≠ 0) → ∀ᶠ i in 𝓕, r' i (x i) = r'' i a
def RootExponentialApproximation : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ (d : ℕ) (P : ℕ → Polynomial ℚ), 0 < d ∧ ∀ a ∈ f.rootSet ℂ,
  Tendsto (fun n : ℕ => (n : ℂ) * (Polynomial.aeval a (P n) - 1)) atTop (𝓝 (d * a)) ∧ ∀ᶠ n in atTop, ∀ b ∈ f.rootSet ℂ,
    a + b ∈ f.rootSet ℂ → Polynomial.aeval (a + b) (P n) = Polynomial.aeval a (P n) * Polynomial.aeval b (P n)
def SpecialPointStructure2 : Prop := ∀ D : Datum2, (∀ y, D.IsSpecialPoint y → (∀ i, IsAlgebraic ℚ (y i)) ∧ (∀ x ∈ D.partner y, ∀ O ∈ 𝓝 (1 : SquareMatrix D.n ℝ), ∃ α, SubmoduleReindexing D α y x ∧ realMatrix α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (realMatrix '' {α | ∃ x ∈ D.partner y, EuclideanPlane D α y x})) ∧
  (∀ g, padicGL D g → padicGL D g⁻¹ ∧ EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (realMatrix g) ∧ (∀ g', padicGL D g' → padicGL D (g * g')) ∧
    ∀ α y x, SubmoduleReindexing D α y x → SubmoduleReindexing D (g * α * g⁻¹) (realMatrix g *ᵥ y) (g *ᵥ x)) ∧ (∀ γ ∈ D.level2 3, padicGL D (castMap2 γ)) ∧
  (∀ c ∈ D.X, ∀ Z ∈ D.pp c, NormedSpace.exp (ad D.L ℝ Z) ∈ closure (realMatrix '' {g | padicGL D g})) ∧ ∀ U, D.IsMinimalLie U D.y₀ → D.subspaceSlice U D.y₀ = D.X →
    ∀ c ∈ D.X, D.partner c ≤ U ∧ ∀ S ∈ 𝓝[D.X] c, ∀ V, D.Sub V → (∀ y ∈ S, D.IsSpecialPoint y → D.partner y ≤ V) → U ≤ V
def TraceAlgebraExtension : Prop := ∀ (F K ι Λ : Type) [Field F] [CommRing K] [Algebra F K] (n : ℕ) (a : ι → SquareMatrix n F) (a' : ι → SquareMatrix n K)
  (l : Λ → SquareMatrix n F) (l' : Λ → SquareMatrix n K), let B := Submodule.span F (Set.range a)
  let spanK := Submodule.span K (Set.range fun i => (a i).map (algebraMap F K))
  (∀ i j, a i * a j ∈ B) → (∀ b ∈ B, (∀ m, (l m * b).trace = 0) → b = 0) → (∀ i, a' i ∈ spanK) →
  (∀ m i j, (l' m * a' i).trace = algebraMap F K (l m * a i).trace ∧
    (l' m * (a' i * a' j)).trace = algebraMap F K (l m * (a i * a j)).trace) → ∃ ψ : SquareMatrix n K ≃ₗ[K] SquareMatrix n K,
    (∀ i, ψ ((a i).map (algebraMap F K)) = a' i) ∧ ∀ b ∈ spanK, ∀ b' ∈ spanK, ψ (b * b') = ψ b * ψ b'
def LiftingStatement3 : Prop := ∀ (D : Datum2) U (F K : Type) [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] (π : SquareMatrix D.n F),
  D.IsMinimalLie U D.y₀ → D.subspaceSlice U D.y₀ = D.X → π * π = π → (∀ x, π * ad D.L F x = ad D.L F (π *ᵥ x) ∧ ad D.L F x * π = ad D.L F (π *ᵥ x) ∧
    π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (Vec2 D.n ℚ)))) →
  ∀ c ∈ D.X, ∀ S ∈ 𝓝[D.X] c, ∀ O ∈ 𝓝 (1 : SquareMatrix D.n ℝ), let p := π.map (algebraMap F K)
  let 𝒜 := {α | (∃ y ∈ S, ∃ x, SubmoduleReindexing D α y x) ∧ realMatrix α ∈ O}
  let B := Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x))
  (∀ z, N.isAutomorphismMatrix D z → (∀ α ∈ 𝒜, z * (p * α.map (algebraMap ℚ K)) = p * α.map (algebraMap ℚ K) * z) → z * p = p * z → z * p = p) ∧
  ∀ (ℰ : Set (SquareMatrix D.n F)) (δ : SquareMatrix D.n ℚ) (δ' : SquareMatrix D.n K) (ρ : SquareMatrix D.n ℚ → SquareMatrix D.n K), IsUnit δ →
    δ ∈ Algebra.adjoin ℚ (ad D.L ℚ '' U) → (∀ b ∈ B, (∀ ε ∈ ℰ, ∀ b' ∈ B, (ε * π * b' * b).trace = 0) → π * b = 0) →
    (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, SubmoduleReindexing D α y x → ∃ x', ∀ P : Polynomial ℚ, (α = Polynomial.aeval (ad D.L ℚ x) P →
      ρ α = p * Polynomial.aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = Polynomial.aeval α P → p * ad D.L K x' = p * Polynomial.aeval (ρ α) P)) →
    (∀ ε ∈ ℰ, ∀ w : List (SquareMatrix D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 → (ε.map (algebraMap F K) * δ' * p * (w.map ρ).prod).trace =
      algebraMap F K (ε * π * (δ * w.prod).map (algebraMap ℚ F)).trace) →
    ∃ u, N.isAutomorphismMatrix D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ α ∈ 𝒜, ρ α * u = u * p * α.map (algebraMap ℚ K)
def CocycleCorrection : Prop := ∀ (D : Datum2) e (ι : Type) (𝓕 : Filter ι) (h : Vec2 D.n ℝ → ι → SquareMatrix D.n ℂ) c, IsCompactFactorProjection D e → D.IsSpecialPoint c → ∀ U ∈ 𝓝[D.X] c, U ⊆ D.X →
  (∀ q ∈ U, Tendsto (h q) 𝓕 (𝓝 1) ∧ ∀ᶠ i in 𝓕, N.isAutomorphismMatrix D (h q i) ∧ h q i * e.map ofReal = e.map ofReal * h q i) →
  (∀ g, padicGL D g → ∀ q ∈ U, realMatrix g *ᵥ q ∈ U → realMatrix g *ᵥ c ∈ U → ∀ᶠ i in 𝓕,
    h (realMatrix g *ᵥ q) i * ratMatrixToComplex D g * (h q i)⁻¹ * e.map ofReal = h (realMatrix g *ᵥ c) i * ratMatrixToComplex D g * (h c i)⁻¹ * e.map ofReal) →
  ∃ u : ι → SquareMatrix D.n ℂ, Tendsto u 𝓕 (𝓝 1) ∧ (∀ᶠ i in 𝓕, N.isAutomorphismMatrix D (u i) ∧ u i * e.map ofReal = e.map ofReal * u i) ∧ ∀ g, padicGL D g →
    U ∈ 𝓝[D.X] (realMatrix g *ᵥ c) → ∀ᶠ i in 𝓕, h (realMatrix g *ᵥ c) i * ratMatrixToComplex D g * (h c i)⁻¹ * u i * e.map ofReal = u i * ratMatrixToComplex D g * e.map ofReal
section
variable {D : Datum2} (K : LocalAlgebraicChart D) (k : ℕ) {r : ℕ} (θ : Vec2 D.n ℝ → Fin r → ℂ)
structure WeightControlled (p : Vec2 D.n ℝ) (U : Set (Vec2 D.n ℝ)) (S : (ℂ ≃+* ℂ) → ℕ → ComplexFunction2 D → ComplexFunction2 D) (d : Vec2 D.n ℝ → (ℂ ≃+* ℂ) → HasBoundedDuplicationModel D) : Prop where
  binaryEquiv : ∀ q ∈ U, (∀ᶠ σ in hProd5, (d q σ).σ = σ ∧ (d q σ).y = q ∧ K.lam (d q σ) ^ k = K.lam (d p σ) ^ k) ∧
    Tendsto (fun σ => (d q σ).y') hProd5 (𝓝 q) ∧ Tendsto (fun σ => (d q σ).h) hProd5 (𝓝 1) ∧
    (∀ w f, k ∣ w → TaggedMatrixRank D w f → ∀ᶠ σ in hProd5, K.J (d q σ) w f (S σ w f)) ∧
    ∃ O ∈ 𝓝[D.X] q, ∀ᶠ σ in hProd5, ∀ x ∈ O, ∀ x' ∈ O, NonzeroScalarProportional (fun i => S σ k (θ · i) x) (fun i => S σ k (θ · i) x') → x = x'
  all : ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → ComplexFunction2 D), (∀ i, TaggedMatrixRank D (k * j i) (f i)) → ∀ᶠ σ in hProd5, ∀ x ∈ U,
    ∃ c, FieldInequalityAt K k θ (fun y i => S σ k (θ · i) y) σ x c ∧ ∀ i, K.J c (k * j i) (f i) (S σ (k * j i) (f i))
def Eqv (d : HasBoundedDuplicationModel D) (θ' : Vec2 D.n ℝ → Fin r → ℂ) {ι : Type} (j : ι → ℕ) (f f' : ι → ComplexFunction2 D) (g : SquareMatrix D.n ℚ) : Prop :=
  K.IsComponentwiseRelated d k (translateFamily D g k θ) (translateFamily D g k θ') ∧ ∀ i, K.J d (k * j i) (certificateBoxes D (realMatrix g) (k * j i) (f i)) (certificateBoxes D (realMatrix g) (k * j i) (f' i))
end
def frameTransportUnderBasisChange : Prop := ForAllExpansions fun {D} K k {_} θ => ∀ p, D.IsSpecialPoint p → ∃ ρ S d, (D.n : ℝ) < ρ ∧ WeightControlled K k θ p (shiftedVertexProduct D p ρ) S d
def TraceBallProperties : Prop := ∀ D : Datum2, ∀ c ∈ D.X, ∀ ρ, PolynomialAction D (shiftedVertexProduct D c ρ) ∧ ((D.n : ℝ) < ρ → c ∈ shiftedVertexProduct D c ρ ∧ ContractibleSpace (shiftedVertexProduct D c ρ)) ∧ (∀ g, EntrywiseAnalyticAt.hasFamilySizeWithAdvice D g → g.mulVec '' shiftedVertexProduct D c ρ = shiftedVertexProduct D (g *ᵥ c) ρ) ∧
  (∀ ρ' > ρ, ∃ T, IsCompact T ∧ shiftedVertexProduct D c ρ ⊆ T ∧ T ⊆ shiftedVertexProduct D c ρ') ∧ (∀ y ∈ D.X, y ∈ shiftedVertexProduct D c ρ ↔ c ∈ shiftedVertexProduct D y ρ) ∧
  ∃ C : ℝ, ∀ y ∈ D.X, y ∈ shiftedVertexProduct D c (C * (1 + ‖y‖) ^ 2) ∧ ∀ t, y ∈ shiftedVertexProduct D c t → ‖y‖ ≤ C * t
def LocalGaloisDeformation : Prop := ForAllExpansions fun {D} K k {_} θ => ∀ p, D.IsSpecialPoint p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → ComplexFunction2 D)
  (𝒢 : Set (SquareMatrix D.n ℚ)), (∀ i, TaggedMatrixRank D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, padicGL D g ∧ realMatrix g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite →
  (∀ q ∈ Q, D.IsSpecialPoint q) → ∀ᶠ σ in hProd5, ∃ θ' f', ∀ x ∈ U, ∃ d, FieldInequalityAt K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ (x = p → ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g)
def ThetaAnalyticContinuation2 : Prop := ForAllExpansions fun {D} K k {_} θ => ∀ (c : HasBoundedDuplicationModel D) θ' (r₀ l : ℝ) (𝒜 : Set (SquareMatrix D.n ℚ)), D.n < r₀ → 1 < l → 𝒜.Finite → 1 ∈ 𝒜 →
  K.IsComponentwiseRelated c k θ θ' → (∀ a ∈ 𝒜, padicGL D a ∧ realMatrix a *ᵥ c.y' ∈ shiftedVertexProduct D c.y' r₀ ∧ K.IsComponentwiseRelated c k (translateFamily D a k θ) (translateFamily D a k θ')) →
  (∀ r ≥ r₀, shiftedVertexProduct D c.y' (l * r) ⊆ ⋃ a ∈ 𝒜, (realMatrix a).mulVec '' shiftedVertexProduct D c.y' r) → (∀ x ∈ shiftedVertexProduct D c.y' r₀, ∃ d, FieldInequalityAt K k θ θ' c.σ x d) →
  ∃ thetaNext, Set.EqOn thetaNext θ' (shiftedVertexProduct D c.y' r₀) ∧ (∀ i, (thetaNext · i) ∈ D.polynomialGrowthFunctions) ∧ ∀ x ∈ D.X, ∃ d, FieldInequalityAt K k θ thetaNext c.σ x d
def GlobalGaloisDeformation : Prop := ForAllExpansions fun {D} K k {_} θ => ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → ComplexFunction2 D) (𝒢 : Set (SquareMatrix D.n ℚ))
  (Q : Set (Vec2 D.n ℝ)), (∀ i, TaggedMatrixRank D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, padicGL D g) → Q.Finite → (∀ q ∈ Q, D.IsSpecialPoint q) →
  ∀ᶠ σ in hProd5, ∃ θ' f', (∀ i, (θ' · i) ∈ D.polynomialGrowthFunctions) ∧ (∀ i, f' i ∈ D.polynomialGrowthFunctions) ∧ ∀ x ∈ D.X, (∃ d, FieldInequalityAt K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    ∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∃ d, FieldInequalityAt K k θ θ' σ x d ∧ (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g

def ProjectiveRigidity {D : Datum2} {r : ℕ} (η : Vec2 D.n ℝ → Fin r → ℂ) : Prop := ∃ Q : Set (Vec2 D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.IsSpecialPoint q) ∧
  ∀ (σ : ℂ ≃+* ℂ) (A : Matrix (Fin r) (Fin r) ℂ), (∀ x ∈ D.X, ∃ y ∈ D.X, NonzeroScalarProportional (A *ᵥ η x) (σ ∘ η y) ∧ (x ∈ Q → y = x)) →
    (∀ j (P : MvPolynomial (Fin r) ℂ), P.IsHomogeneous j → ((∀ x ∈ D.X, MvPolynomial.eval (η x) P = 0) ↔
      ∀ x ∈ D.X, MvPolynomial.eval (A *ᵥ η x) (P.map (σ : ℂ →+* ℂ)) = 0)) → ∃ t : ℂ, t ≠ 0 ∧ A = t • 1
structure depth4 (D : Datum2) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, Vec2 D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ ExpansionTermIndex M (w M) (η M) ∧ ProjectiveRigidity (η M)
def GaloisEquivThetaRatios : Prop := ∀ D : Datum2, Nonempty (depth4 D)
def TaggedIndex {D : Datum2} (K : LocalAlgebraicChart D) (Y : depth4 D) (N : ℕ) (c : HasBoundedDuplicationModel D) : Prop := K.IsComponentwiseRelated c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.level2 3, ∀ i, K.J c (Y.w M) (EntrywiseAnalyticAt.certificateBoxes D γ (Y.w M) (Y.η M · i)) (t • EntrywiseAnalyticAt.certificateBoxes D γ (Y.w M) (Y.η M · i))
def EventualGaloisConjugates : Prop := ∀ (D : Datum2) (K : LocalAlgebraicChart D) Y N, 0 < N → ∀ᶠ σ in hProd5, ∀ x ∈ D.X, ∃ c : HasBoundedDuplicationModel D, c.σ = σ ∧ c.y' = x ∧ TaggedIndex K Y N c
def compatibleLevelsExist : Prop := ∀ (H : Subgroup (RingAut ℂ)) (b : Finset ℂ), (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → σ ∈ H) → (∀ᶠ σ in hProd5, σ ∈ H) →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ ∈ H
def ParameterFiberPair {D : Datum2} (σ : ℂ ≃+* ℂ) (P : HasBoundedDuplicationModel D → Prop) : Prop :=
  ∀ y ∈ D.X, (∃ c : HasBoundedDuplicationModel D, c.σ = σ ∧ c.y = y ∧ P c) ∧ ∃ c : HasBoundedDuplicationModel D, c.σ = σ ∧ c.y' = y ∧ P c
def AlgebraicFieldOfDefinition : Prop := ∀ (D : Datum2) (K : LocalAlgebraicChart D) Y N, 0 < N → ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ParameterFiberPair σ (TaggedIndex K Y N)

def discLiftingCriterion : Prop := ForAllExpansions fun {D} K k {_} θ => ∀ e (c : HasBoundedDuplicationModel D), IsCompactFactorProjection D e → (∀ i j, c.σ (e i j) = e i j) → K.IsComponentwiseRelated c k θ θ →
  ParameterFiberPair c.σ (K.IsComponentwiseRelated · k θ θ) → (∀ j f, TaggedMatrixRank D (k * j) f → (∃ f', TaggedMatrixRank D (k * j) f' ∧ K.J c (k * j) f f') ∧ ∃ f', TaggedMatrixRank D (k * j) f' ∧ K.J c (k * j) f' f) ∧
  ∀ g (d : HasBoundedDuplicationModel D), padicGL D g → d.σ = c.σ → d.y = realMatrix g *ᵥ c.y → K.IsComponentwiseRelated d k θ θ → ∃ a, padicGL D a ∧ realMatrix a *ᵥ c.y' = d.y' ∧
    ratMatrixToComplex D a * c.h * e.map ofReal = d.h * ratMatrixToComplex D g * e.map ofReal ∧
    ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (certificateBoxes D (realMatrix g) (k * j) f) (certificateBoxes D (realMatrix a) (k * j) f')
def LevelTransport : Prop := ForAllExpansions fun {D} K k {_} θ => ∀ e (c : HasBoundedDuplicationModel D), IsCompactFactorProjection D e → (∀ i j, c.σ (e i j) = e i j) → K.IsComponentwiseRelated c k θ θ →
  ParameterFiberPair c.σ (K.IsComponentwiseRelated · k θ θ) → ∃ ν, AuxiliaryBounds D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → padicGL D g → TaggedMatrixRank D (k * j) f → D.IsAutomorphicForm N (k * j) f' →
    K.J c (k * j) f f' → K.J c (k * j) (certificateBoxes D (realMatrix g) (k * j) f) (certificateBoxes D (realMatrix (ν N g)) (k * j) f')
def GenusTransferExists : Prop := ∀ D : Datum2, Nonempty D.ThetaFamilyData

end PureShimura2.scaleFactor5
