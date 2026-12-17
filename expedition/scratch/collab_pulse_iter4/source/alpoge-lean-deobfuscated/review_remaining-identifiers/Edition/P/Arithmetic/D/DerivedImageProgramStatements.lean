/- Reading edition
Defines the propositions of a program on tensor norms, Riemann–Roch type axioms,
derivation behaviour at places, square models and lead coefficient costs, together with
implication steps linking them.
-/

import P.Arithmetic.T.TensorNormsAndSquareModels

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

def IndependentTensorDecomposition : Prop := forAllVectorSpacePairs fun k V V' _ _ _ _ _ => ∀ (U : Submodule k V) (U' : Submodule k V'), ∀ s ∈ box U U',
  ∃ (r : ℕ) (u : Fin r → V) (q : Fin r → V'), LinearIndependent k u ∧ LinearIndependent k q ∧ (∀ l, u l ∈ U) ∧
    (∀ l, q l ∈ U') ∧ s = ∑ l, u l ⊗ₜ[k] q l

def Inter : Prop := forAllVectorSpacePairs fun k V V' _ _ _ _ _ => ∀ U' : Submodule k V',
  (∀ (I : Type) (U : I → Submodule k V), ∀ s ∈ box ⊤ U', (∀ p, s ∈ box (U p) U') → s ∈ box (⨅ p, U p) U') ∧
  ∀ U : Submodule k V, finrank k (box U U') = finrank k U * finrank k U' ∧
    (Module.Finite k U → Module.Finite k U' → Module.Finite k (box U U'))

def InjectiveNonvanishingChoice : Prop := ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [Finite I] (r : ℕ) (v : Fin r → V)
  (J : I → V →ₗ[k] k), (∀ t : I → k, ∃ y ∈ Submodule.span k (Set.range v), ∀ p, J p y = t p) →
    ∃ φ : I → Fin r, Function.Injective φ ∧ ∀ p, J p (v (φ p)) ≠ 0

def OrthonormalTensorBasis2 : Prop := forAllVectorSpacePairs fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (r r' : ℕ) (e : Fin r → V) (e' : Fin r' → V'), IsOrthonormal2 b ν e → IsOrthonormal2 b ν' e' →
    IsOrthonormal2 b (tensorNorm b ν ν' (.span k (Set.range e)) (.span k (Set.range e')))
      (fun p : Fin (r * r') => e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) ∧
    Submodule.span k (Set.range fun p : Fin (r * r') =>
      e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) =
        box (.span k (Set.range e)) (.span k (Set.range e'))

def TensorNormUnitBall : Prop := forAllVectorSpacePairs fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), HasOrthogonalBasis b ν W → HasOrthogonalBasis b ν' W' → HasOrthogonalBasis b (tensorNorm b ν ν' W W') (box W W') ∧
    (∀ s ∈ box W W', tensorNorm b ν ν' W W' s ≤ 1 → s ∈ tensorClosure k (unitBall ν W) (unitBall ν' W')) ∧
    ∀ v ∈ W, ∀ v' ∈ W', tensorNorm b ν ν' W W' (v ⊗ₜ[k] v') ≤ ν v * ν' v'

def TensorGaloisOrthonormal : Prop := forAllVectorSpacePairs fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  FunctionFieldBase L t → ∀ (ν : NormalizedPlace L t → V → ℝ≥0) (ν' : NormalizedPlace L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    HasGaloisOrthonormalBasis ν W → HasGaloisOrthonormalBasis ν' W' → HasGaloisOrthonormalBasis (fun b => tensorNorm b.1 (ν b) (ν' b) W W') (box W W')

def NormalizedTensorExpansion : Prop := forAllVectorSpacePairs fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν μ : V → ℝ≥0) (ν' μ' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), HasOrthogonalBasis b ν W → HasOrthogonalBasis b μ W → HasOrthogonalBasis b ν' W' → HasOrthogonalBasis b μ' W' →
  (∀ v ∈ W, μ v ≤ ν v) → (∀ v ∈ W', μ' v ≤ ν' v) → ∀ s ∈ tensorClosure k (unitBall ν W) (unitBall ν' W'), s ≠ 0 →
    ∃ (r r' : ℕ) (f : Fin r → V) (f' : Fin r' → V') (γ : Fin r → Fin r' → k) (c : k), (∀ l, f l ∈ W) ∧
      (∀ l, f' l ∈ W') ∧ IsOrthonormal2 b μ f ∧ IsOrthonormal2 b μ' f' ∧ c ≠ 0 ∧ s = c • ∑ l, ∑ l', (γ l l' • f l) ⊗ₜ[k] f' l' ∧
      (∀ l l', b (γ l l') ≤ 1) ∧ (∃ l l', b (γ l l') = 1) ∧
      ∀ l l', b (γ l l') = 1 → b c * ν (f l) ≤ 1 ∧ b c * ν' (f' l') ≤ 1

def WeightedMeanBoundByImageDegrees : Prop := forAllVectorSpacePairs fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  FunctionFieldBase L t → ∀ (τ : NormalizedPlace L t → V → ℝ≥0) (ν : ℕ → NormalizedPlace L t → V' → ℝ≥0) (S : ℕ → Submodule Ω V)
  (f : ℕ → V →ₗ[Ω] V') (p : NormalizedPlace L t → ℝ) (w : ℕ → ℝ) (α : ℝ) (n : ℕ), HasGaloisOrthonormalBasis τ (S 0) →
  (∀ i, S (i + 1) = S i ⊓ LinearMap.ker (f i)) → IsSlopeBounded τ (S 0) α → IsAdmissiblePlaceFunction p →
  (∀ i < n, HasGaloisOrthonormalBasis (ν i) ((S i).map (f i)) ∧
    ∀ b, p b * w i ≤ drop (ν i b) (quotientNorm2 (τ b) (f i) (S i)) ((S i).map (f i))) →
    mean2 p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, avgLogCovolume (ν i) ((S i).map (f i)) + |α| * finrank Ω (S 0)

def AsymptoticQuadraticSumBound : Prop := ∀ (P twelveLambdaSubMeanDelta la G : ℝ) (j c : ℕ), 0 ≤ twelveLambdaSubMeanDelta → 10 ^ 6 ≤ j →
  (∀ ε > (0 : ℝ), ∃ c' : ℝ, ∀ n : ℕ,
    P * ∑ i ∈ Finset.range (n * j), ((i * (i - (12 * n + c)) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range (n * j), (la + (24 * n + c + 24 + i : ℝ) * (24 * n + c + 24 + i - 1) / 2 * twelveLambdaSubMeanDelta) +
        (ε * (24 * n + c + 24) + c') * (G * (12 * n + c) * (12 * n + 24))) → P ≤ (1 + 1 / 1000) * twelveLambdaSubMeanDelta

def JetMapRescaling : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (w u u' : F) (i : ℕ),
  ∀ s ∈ jetFiltration D i, u ⊗ₜ[k] u' * s ∈ jetFiltration (w • D) i ∧ jetMap (w • D) i (u ⊗ₜ[k] u' * s) = u * u' * w ^ i * jetMap D i s

def MomentBoundOfLowerMoments : Prop := ∀ (k : Type) [Field k] (b : Valuation k ℝ≥0) (ρ : ℝ≥0) (N : ℤ) (i : ℕ) (T : Finset ℤ) (γ : ℤ → k),
  ρ ≤ 1 → (∀ l, b (γ l) ≤ ρ ^ ((N - l).natAbs + l.natAbs)) → (∀ j < i, b (∑ l ∈ T, (l : k) ^ j * γ l) ≤ ρ ^ i) →
    b (∑ l ∈ T, (l : k) ^ i * γ l) ≤ ρ ^ i

def RecursiveApproxClosure : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (c : k) (A : Set F), (∀ e, m (algebraMap k F e) = b e) → m ξ = 1 → b c ≤ 1 → (∀ a ∈ A, m a ≤ 1) →
  (∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap k F e + c • ξ * a' + c • ξ⁻¹ * a'') →
    ∀ n, A ⊆ laurentApproximationSet b m ξ (b c) n

def DerivedProductApproxBound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (ρ : ℝ≥0) (δ : Derivation k F F) (i : ℕ), ρ ≤ 1 → δ ξ = ξ → (∀ f, m (δ f) ≤ m f) →
  (∀ (T : Finset ℤ) (c : ℤ → k), m (∑ l ∈ T, c l • ξ ^ l) = T.sup fun l => b (c l)) →
    ∀ s ∈ tensorClosure k (laurentApproximationSet b m ξ ρ i) (laurentApproximationSet b m ξ ρ i), s ∈ jetFiltration δ i → m (jetMap δ i s) ≤ ρ ^ i

def GaloisBasis : Prop := forAllCurveFunctionFields fun k F _ _ _ _ _ =>
  (∀ (P : Place5 k F) n f, f ∈ orderFiltration P n ↔ P.OrderAtLeast3 n f) ∧ ∀ E : Divisor2 k F,
  riemannRochSpace2 k E = (⨅ P, orderFiltration P (-E P)) ∧ (∀ E', ∀ f ∈ riemannRochSpace2 k E, ∀ f' ∈ riemannRochSpace2 k E', f * f' ∈ riemannRochSpace2 k (E + E')) ∧
  (∀ f : F, {P : Place5 k F | ¬P.OrderAtLeast3 (-E P) f}.Finite) ∧ ((genus2 k F : ℤ) ≤ E.indexWeight → ∃ f ∈ riemannRochSpace2 k E, f ≠ 0) ∧
  (2 * (genus2 k F : ℤ) ≤ E.indexWeight → ∀ P : Place5 k F, ∃ f ∈ riemannRochSpace2 k E, f ≠ 0 ∧ P.order3 f + E P = 0) ∧
  (∀ f ∈ riemannRochSpace2 k E, f ≠ 0 → ∀ T : Finset (Place5 k F), ∑ P ∈ T, (P.order3 f + E P) ≤ E.indexWeight) ∧
  (2 * (genus2 k F : ℤ) - 2 < E.indexWeight → ∀ (P : Place5 k F) (h : F),
    ∃ f, P.OrderAtLeast3 (-E P) (f - h) ∧ ∀ P' ≠ P, P'.OrderAtLeast3 (-E P') f)

def LocalDerivationBehavior : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (P : Place5 k F) (z : F), P.order3 z = 1 →
  (∀ (d : Derivation ℤ k k) a, ExtendsDerivation d a → (∀ e ≤ (1 : ℤ), P.OrderAtLeast3 e (a z) → ∀ n f, P.OrderAtLeast3 n f → P.OrderAtLeast3 (n + e - 1) (a f)) ∧
    (P.OrderAtLeast3 0 (a z) → ∀ f, P.OrderAtLeast3 0 f → P.OrderAtLeast3 0 (a f)) ∧
    (a z ≠ 0 → P.order3 (a z) = 0 → ∀ f, P.order3 f ≠ 0 → a f ≠ 0 ∧ P.order3 (a f) = P.order3 f - 1)) ∧
  ∀ f, P.OrderAtLeast3 0 f → (∀ j : ℕ, P.OrderAtLeast3 0 (((X.D z)⁻¹ • X.D)^[j] f)) ∧
    ∀ n : ℕ, P.OrderAtLeast3 n f ↔ ∀ j < n, P.val (((X.D z)⁻¹ • X.D)^[j] f) = 0

def JetMapOrderAndDivisorBounds : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (i : ℕ), ∀ s ∈ jetFiltration X.D i,
  (∀ (P : Place5 k F) e e', s ∈ box (orderFiltration P e) (orderFiltration P e') → P.OrderAtLeast3 (e + e' - i * X.K P) (jetMap X.D i s)) ∧
  ∀ E E' : Divisor2 k F, s ∈ box (riemannRochSpace2 k E) (riemannRochSpace2 k E') → jetMap X.D i s ∈ riemannRochSpace2 k (E + E' + (i : ℤ) • X.K)

def ExistsNonzeroJetTensor : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (j : ℕ) (E : Divisor2 k F), j ^ 2 + 6 * j + 9 < 9 * genus2 k F →
  E.indexWeight = 4 * genus2 k F - 4 → ∃ s ∈ box (riemannRochSpace2 k E) (riemannRochSpace2 k E) ⊓ jetFiltration X.D j, s ≠ 0

def SectionProductSurjectivity : Prop := forAllCurveFunctionFields fun k F _ _ _ _ _ => ∀ (A B : Divisor2 k F) (M : Submodule k F), M ≤ riemannRochSpace2 k A →
  (∀ P : Place5 k F, ∃ s ∈ M, s ≠ 0 ∧ P.order3 s + A P = 0) → 2 * (genus2 k F : ℤ) - 2 < (B - A).indexWeight →
    riemannRochSpace2 k (A + B) ≤ M * riemannRochSpace2 k B

def UnitDerivedProductExists : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (E : Divisor2 k F) (i : ℕ) (P : Place5 k F),
  (i : ℤ) + 2 * genus2 k F ≤ E.indexWeight → ∃ s ∈ box (orderFiltration P (E P + i * X.K P)) (riemannRochSpace2 k E) ⊓ jetFiltration X.D i, jetMap X.D i s = 1

def SpanToFullDerivedImage : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (a b : ℤ) (i : ℕ), 2 ≤ genus2 k F →
  (i : ℤ) + 2 * genus2 k F ≤ b * (2 * genus2 k F - 2) → JetTensorsSpanOverField X a b (i + 1) → JetMapSurjective X (a + 2) b i

def EventualSpanCondition : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (b : ℤ) (i : ℕ), 2 ≤ genus2 k F →
  ∃ c : ℤ, ∀ a ≥ c, JetTensorsSpanOverField X a b i

def EmbeddingsSeparatedByDerivation : Prop := forAllCurveFunctionFields fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] [IsCurveFunctionField k E]
  (i θ : F →ₐ[k] E), i ≠ θ → ∃ y : Place5 k F, ∀ d a (a' : Derivation ℤ E E), IsPoleDerivationAt y d a →
    (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def DisjointSupport : Prop := forAllCurveFunctionFields fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] (i θ : F →ₐ[k] E),
  (∀ c : E, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0) → i ≠ θ →
    ∃ y : Place5 k F, ∀ d a (a' : Derivation ℤ E E), IsPoleDerivationAt y d a →
      (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def GenusOneAutomorphismWithFixedPlaces : Prop := forAllCurveFunctionFields fun k F _ _ _ _ _ => genus2 k F = 1 → ∀ P Q : Place5 k F, P ≠ Q →
  ∃ σ : F ≃ₐ[k] F, (∀ f, P.order3 (σ f) = Q.order3 f) ∧
    ∃ T : Finset (Place5 k F), 4 ≤ T.card ∧ ∀ R ∈ T, ∀ f, R.order3 (σ f) = R.order3 f

def TwistedProductOrderBound : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (σ : F →ₐ[k] F) (R : Place5 k F) (e e' : ℤ) (i : ℕ),
  (∀ f, R.order3 (σ f) = R.order3 f) → ∀ s ∈ box (orderFiltration R e) (orderFiltration R e') ⊓ jetFiltration X.D i,
    R.OrderAtLeast3 (e + e' + i) (Algebra.TensorProduct.productMap (AlgHom.id k F) σ s)

def GenusOneDerivedDegreeBound : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => genus2 k F = 1 → ∀ (E E' : Divisor2 k F) (i : ℕ),
  ∀ s ∈ box (riemannRochSpace2 k E) (riemannRochSpace2 k E') ⊓ jetFiltration X.D i, s ≠ 0 → 4 * (i : ℤ) ≤ E.indexWeight + E'.indexWeight

def InterpolationWeightBound : Prop := forAllCurveFunctionFields fun k F _ _ _ _ _ => ∀ (E : Divisor2 k F) (T : Finset (Place5 k F)) (M : Place5 k F → ℕ)
  (u : Place5 k F → F) (t : Place5 k F → ℕ → k), (∀ P ∈ T, u P ≠ 0 ∧ P.order3 (u P) = E P + 1) →
  2 * (genus2 k F : ℤ) - 2 < E.indexWeight - ∑ P ∈ T, M P →
    ∃ f ∈ riemannRochSpace2 k E, ∀ P ∈ T, ∀ N ∈ Finset.Icc 1 (M P), P.laurentCoeff P.uniformizer5 N (f * u P) = t P N

def SquareModelExists : Prop := forAllCurveFunctionFields fun _ _ _ _ _ _ X => Nonempty (BaseChangeData X)

def SquareModelPlaceComparison : Prop := forAllSquareModels fun k F _ _ _ _ X Q =>
  (∀ P' P, Q.LiesOverPlace P' P → Q.Y.K P' = X.K P ∧ ¬Q.IsRegularOnSecondFactor P' ∧
    ∀ f, P.OrderAtLeast3 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f)) ∧
  ∀ P', Q.IsRegularOnSecondFactor P' → Q.Y.K P' = 0 ∧ P'.order3 (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) = 1 ∧
    (∀ f, P'.order3 (Q.j f) = 0) ∧ ∃ θ : F →ₐ[k] Q.Φ, ∀ f, θ f = P'.val (Q.j f)

def SquareModelSectionEmbedding : Prop := forAllSquareModels fun _ _ _ _ _ _ X Q => Function.Injective Q.ι ∧
  (∀ n : ℤ, ∀ s ∈ box ⊤ (X.R n 0), Q.ι s ∈ Q.Y.R n 0) ∧
  ∀ n ≥ (2 : ℤ), Q.Y.R n 0 = .span Q.Φ (Q.j '' X.R n 0)

def UniqueDiagonalPlace : Prop := forAllSquareModels fun _ _ _ _ _ _ _ Q => ∃! Δ, Q.IsDiagonalPlace Δ

def DiagonalVanishingCriterion : Prop := forAllSquareModels fun _ F _ _ _ _ X Q => ∀ Δ, Q.IsDiagonalPlace Δ → ∀ n : ℕ,
  (∀ s, s ∈ jetFiltration X.D n ↔ Δ.OrderAtLeast3 n (Q.ι s)) ∧ ∀ (r : ℕ) (c : Fin r → Q.Φ) (q : Fin r → F),
    Δ.OrderAtLeast3 n (∑ l, c l • Q.j (q l)) ↔ ∀ m < n, ∑ l, c l * Q.i (X.D^[m] (q l)) = 0

def DiagonalTwistedSpanInclusion : Prop := forAllSquareModels fun _ _ _ _ _ _ X Q => ∀ Δ, Q.IsDiagonalPlace Δ → ∀ (a b : ℤ) (i : ℕ), 2 ≤ b →
  JetTensorsSpanOverField X a b i → Q.Y.R b (-Finsupp.single Δ (i : ℤ)) ≤ .span Q.Φ (Q.ι '' jetTensorSpace X a b i)

def TensorSpanDescent : Prop := forAllSquareModels fun k F _ _ _ _ _ Q => ∀ (A : Set (F ⊗[k] F)) (e : F ⊗[k] F),
  Q.ι e ∈ Submodule.span Q.Φ (Q.ι '' A) → e ∈ Submodule.span F A

def SpanConditionPropagation : Prop := forAllSquareModels fun k F _ _ _ _ X Q => ∀ Δ, Q.IsDiagonalPlace Δ → ∀ (a b a' b' : ℤ) (i i' : ℕ), 2 ≤ b →
  2 * (genus2 k F : ℤ) - 2 < (b - b') * (2 * genus2 k F - 2) - i + i' → Q.BasePointFree Δ a' b' i' → JetTensorsSpanOverField X a b i →
    JetTensorsSpanOverField X (a + a') (b + b') (i + i')

def LowDegreeOrderTransfer : Prop := forAllSquareModels fun k F _ _ _ _ X Q => ∀ (E : Divisor2 k F) (i : ℕ), E.indexWeight ≤ 4 * genus2 k F - 4 →
  ∀ s ∈ box (riemannRochSpace2 k E) (riemannRochSpace2 k E) ⊓ jetFiltration X.D i, s ≠ 0 → ∀ P' P, Q.LiesOverPlace P' P →
    ∃ s' ∈ jetTensorSpace X 12 12 i, s' ≠ 0 ∧ P'.order3 (Q.ι s') + 12 * X.K P = 0

def DerivationRaisesSectionLevel : Prop := forAllSquareModels fun k F _ _ _ _ _ Q => ∀ (o y : Place5 k F) d a a' A, IsPoleDerivationAt y d a → Q.CompatibleDerivations a a' A →
  ∀ (m m' : ℤ), ∀ s ∈ box (riemannRochSpace2 k (.single o m + .single y m')) (riemannRochSpace2 k (.single o m + .single y m')),
    ∃ s' ∈ box (riemannRochSpace2 k (.single o (m + 1) + .single y (m' + 2))) (riemannRochSpace2 k (.single o (m + 1) + .single y (m' + 2))),
      Q.ι s' = A (Q.ι s)

def DiagonalAndOffDiagonalDerivationOrders : Prop := forAllSquareModels fun k F _ _ _ _ _ Q => ∀ Δ, Q.IsDiagonalPlace Δ →
  (∀ a a' A, Q.CompatibleDerivations a a' A → ∀ n f, Δ.OrderAtLeast3 n f → Δ.OrderAtLeast3 n (A f)) ∧
  ∀ P', Q.IsRegularOnSecondFactor P' → P' ≠ Δ → ∃ y : Place5 k F, ∀ d a a' A, IsPoleDerivationAt y d a → Q.CompatibleDerivations a a' A →
    ∀ f, P'.order3 f ≠ 0 → A f ≠ 0 ∧ P'.order3 (A f) = P'.order3 f - 1

def DiagonalOrderEstimates : Prop := forAllSquareModels fun k F _ _ _ _ X Q => (∀ y : Place5 k F, ∃ d a, IsPoleDerivationAt y d a) →
  ∀ Δ, Q.IsDiagonalPlace Δ → ∀ (o : Place5 k F) (m : ℤ) (i : ℕ), m ≤ 4 * genus2 k F - 4 →
  ∀ s ∈ box (riemannRochSpace2 k (.single o m)) (riemannRochSpace2 k (.single o m)) ⊓ jetFiltration X.D i, s ≠ 0 → ∀ P', Q.IsRegularOnSecondFactor P' →
    (0 ≤ P'.order3 (Q.ι s) ∧ P'.order3 (Q.ι s) ≤ 6 * genus2 k F - 6) ∧
    (∃ s' ∈ jetTensorSpace X 12 12 i, s' ≠ 0 ∧ P'.order3 (Q.ι s') = P'.order3 (Q.ι s)) ∧
    (P' ≠ Δ → ∃ s' ∈ jetTensorSpace X 12 12 i, s' ≠ 0 ∧ P'.order3 (Q.ι s') = 0)

def TwistedBoundarySections : Prop := forAllSquareModels fun k F _ _ _ _ _ Q => (∀ y : Place5 k F, ∃ d a, IsPoleDerivationAt y d a) →
  ∀ Δ, Q.IsDiagonalPlace Δ → Q.BasePointFree Δ 12 12 0 ∧ ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * genus2 k F →
    ∃ j₀ ≥ j, j₀ + 6 ≤ 6 * genus2 k F ∧ Q.BasePointFree Δ 12 12 j₀

def EventualFullDerivedImage : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => (∀ y : Place5 k F, ∃ d a, IsPoleDerivationAt y d a) →
  ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * genus2 k F → ∃ j₀ ≥ j, ∃ c ≥ 24, ∀ n i : ℕ, i < n * j₀ →
    JetMapSurjective X (12 * n + c : ℕ) (12 * n + 24 : ℕ) i

def ReductionCompatibility2 : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X _ S M => ∀ (a a' : ℤ) (i : ℕ) v,
  (∀ s ∈ tensorClosure Ω {q | M.differentialNorm X a v q ≤ 1} {q | M.differentialNorm X a' v q ≤ 1}, s ∈ jetFiltration X.D i →
    M.differentialNorm X (a + a' + i) v (jetMap X.D i s) ≤ 1) ∧
  ∀ (I : Type) [Fintype I] (q q' : I → F), (∀ l, M.differentialNorm X a v (q l) ≤ 1) → (∀ l, M.differentialNorm X a' v (q' l) ≤ 1) →
    ∑ l, q l ⊗ₜ[Ω] q' l ∈ jetFiltration X.D i → ∑ l, M.reduceQuotientByDerivPow X a (q l) v ⊗ₜ[L] M.reduceQuotientByDerivPow X a' (q' l) v ∈ jetFiltration (S.X v).D i

def EquivariantReduction : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b _ M => (∀ c, b c ≤ 1 → ∃ c', b (c - algebraMap L Ω c') < 1) ∧
  ∀ (n : ℤ) v, HasOrthogonalBasis b (M.differentialNorm X n v) (X.R n 0) ∧ (∀ (c : Ω) q, M.differentialNorm X n v (c • q) = b c * M.differentialNorm X n v q) ∧
  (∀ q, M.differentialNorm X n v q ≤ 1 → (M.reduceQuotientByDerivPow X n q v ≠ 0 ↔ M.differentialNorm X n v q = 1)) ∧
  (1 ≤ n → HasOrthogonalBasis b (gaussSupNorm X n b) (X.R n 0) ∧ ∀ q ∈ X.R n 0, M.differentialNorm X n v q ≤ gaussSupNorm X n b q) ∧
  ∀ (r : ℕ) (e : Fin r → F), (IsOrthonormal2 b (M.differentialNorm X n v) e → LinearIndependent L fun l => M.reduceQuotientByDerivPow X n (e l) v) ∧
    ∀ (c : Fin r → Ω) (c' : Fin r → L), (∀ l, M.differentialNorm X n v (e l) ≤ 1) → (∀ l, b (c l - algebraMap L Ω (c' l)) < 1) →
      M.reduceQuotientByDerivPow X n (∑ l, c l • e l) v = ∑ l, c' l • M.reduceQuotientByDerivPow X n (e l) v

def LeadCoefficientValuationBound : Prop := forAllImportedModels fun _ Ω _ _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ β ∈ S.positiveDegreeBranches, ∀ (a a' : ℤ) (i N : ℕ),
  2 ≤ a → 2 ≤ a' → ∀ s ∈ integralJetTensors X b a a' i, ∀ (c : Ω), ∀ y ∈ unitBall (gaussSupNorm X (a + a' + i) b) (X.R (a + a' + i) 0),
  c ≠ 0 → jetMap X.D i s = c • y → M.reduceQuotientByDerivPow X (a + a' + i) y β.1 ≠ 0 →
  β.2.order3 (M.reduceQuotientByDerivPow X (a + a' + i) y β.1 * S.gen β ^ (a + a' + i)) ≤ N → (i - N : ℝ) * M.branchLengthPairSum β / 2 ≤ size2 (b c)

def GenusZeroReductionDivisor : Prop := forAllImportedModels fun L _ _ _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ β ∈ S.positiveDegreeBranches, genus2 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (n : ℤ) (μ : ℝ≥0), 1 ≤ n → μ ≠ 0 → ∃ E : Divisor2 L (S.K β.1),
    (E.indexWeight - n : ℝ) * M.branchLengthPairSum β ≤ size2 μ ∧
      ∀ q ∈ X.R n 0, M.differentialNorm X n β.1 q = 1 → μ * gaussSupNorm X n b q ≤ 1 → M.reduceQuotientByDerivPow X n q β.1 ∈ riemannRochSpace2 L E

def GenusZeroLeadBound : Prop := forAllImportedModels fun L Ω _ _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ β ∈ S.positiveDegreeBranches, genus2 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → ∀ s ∈ integralJetTensors X b a a' i, ∀ (c : Ω) y, c ≠ 0 →
  jetMap X.D i s = c • y → M.differentialNorm X (a + a' + i) β.1 y = 1 → (4 * i - a - a' : ℝ) * M.branchLengthPairSum β / 2 ≤ size2 (b c)

def InterpolationOnFibers : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L) (n : ℤ) (m : S.ComponentPlace → ℕ) (t : S.ComponentPlace → ℕ → L),
  (∀ v, 0 < S.d v → ∑ β ∈ S.positiveDegreeBranches with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ y ∈ S.gluedDifferentials n 0, ∀ β ∈ S.positiveDegreeBranches, ∀ N ∈ Finset.Icc 1 (m β), β.2.laurentCoeff β.2.uniformizer5 N (y β.1 * S.gen β ^ n) = t β N

def InjectiveSectionSelection : Prop := forAllImportedModels fun _ Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ (n : ℤ) (m : S.ComponentPlace → ℕ) (r : ℕ) (e : Fin r → F),
  2 ≤ n → Submodule.span Ω (Set.range e) = X.R n 0 → IsOrthonormal2 b (gaussSupNorm X n b) e →
  (∀ v, 0 < S.d v → ∑ β ∈ S.positiveDegreeBranches with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ φ : {p : S.ComponentPlace × ℕ // p.1 ∈ S.positiveDegreeBranches ∧ p.2 ∈ Finset.Icc 1 (m p.1)} → Fin r, Function.Injective φ ∧
      ∀ p, M.reduceQuotientByDerivPow X n (e (φ p)) p.1.1.1 ≠ 0 ∧ p.1.1.2.order3 (M.reduceQuotientByDerivPow X n (e (φ p)) p.1.1.1 * S.gen p.1.1 ^ n) ≤ p.1.2

def JetNormDropFormula : Prop := forAllImportedModels fun _ Ω F _ _ _ _ _ _ X b _ _ => ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → JetMapSurjective X a a' i →
  ∃ (r : ℕ) (e : Fin r → F) (c : Fin r → Ω), OrthonormalJetLifts X b a a' i e c ∧ jetNormDrop X b a a' i = ∑ l, size2 (b (c l))

def AveragedLeadCostBound : Prop := forAllImportedModels fun _ Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F)
  (c : Fin r → Ω) (τ : S.ComponentPlace → ℝ), 3 ≤ a → 3 ≤ a' → OrthonormalJetLifts X b a a' i e c → (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) →
  (∀ v, ∑ β ∈ S.positiveDegreeBranches with β.1 = v, τ β ≤ S.d v) →
    (∑ β ∈ S.positiveDegreeBranches, (2 * τ β - τ β ^ 2) * M.branchLengthPairSum β / 2) * (i * (i - 1) / 2) ≤ ∑ l, size2 (b (c l))

def GenusZeroLeadCostBound : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ β ∈ S.positiveDegreeBranches, genus2 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F) (c : Fin r → Ω), 2 ≤ a → 2 ≤ a' → OrthonormalJetLifts X b a a' i e c →
    i * ((4 * i - a - a') * M.branchLengthPairSum β / 2) ≤ ∑ l, size2 (b (c l))

def TransferCostQuadraticBound : Prop := holdsForAllPlaces fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genus2 Ω F → ∀ p, admitsChainWeightBound L X b p →
  ∀ a a' i : ℕ, 3 ≤ a' → a' ≤ a → JetMapSurjective X a a' i → p * (((i * (i - a) : ℕ) : ℝ) / 2) ≤ jetNormDrop X b a a' i

def WeightedJetDegreeBound : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ p : NormalizedPlace L t → ℝ, IsAdmissiblePlaceFunction p →
  (∀ b, admitsChainWeightBound L C.X b.1 (p b)) → ∀ (a a' n : ℕ) (α α' : ℝ), 3 ≤ a' → a' ≤ a → (∀ i < n, JetMapSurjective C.X a a' i) →
  IsSlopeBounded (C.ν a) (C.X.R a 0) α → IsSlopeBounded (C.ν a') (C.X.R a' 0) α' →
    mean2 p * ∑ i ∈ Finset.range n, ((i * (i - a) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range n, avgLogCovolume (C.ν (a + a' + i)) (C.X.R (a + a' + i) 0) +
        |α + α'| * (4 * genus2 Ω F ^ 2 * a * a')

def IndependentTensorDecompositionHypothesis : Prop := IndependentTensorDecomposition
def IntersectionHypothesis : Prop := Inter
def InjectiveChoiceStep : Prop := InjectiveNonvanishingChoice
def OrthonormalTensorStep : Prop := OrthonormalTensorBasis2
def TensorUnitBallStep : Prop := OrthonormalTensorBasis2 → TensorNormUnitBall
def TensorGaloisStep : Prop := NormMeanDegreeAxioms → OrthonormalTensorBasis2 → TensorNormUnitBall → TensorGaloisOrthonormal
def ExponentialFrameStep : Prop := NormMeanDegreeAxioms → NormalizedTensorExpansion
def WeightedMeanBoundOfInputs : Prop := NormMeanDegreeAxioms → WeightedMeanBoundByImageDegrees
def AsymptoticSumBoundHypothesis : Prop := AsymptoticQuadraticSumBound
def ScaledDerivationStep : Prop := JetMapRescaling
def MomentBoundHypothesis : Prop := MomentBoundOfLowerMoments
def RecursiveApproxStep : Prop := RecursiveApproxClosure
def DerivedProductApproxStep : Prop := MomentBoundOfLowerMoments → DerivedProductApproxBound
def RiemannRochStep : Prop := FunctionFieldInputs → GaloisBasis
def LocalDerivationStep : Prop := FunctionFieldInputs → LocalDerivationBehavior
def MapsIntoLevelsStep : Prop := FunctionFieldInputs → GaloisBasis → LocalDerivationBehavior → JetMapRescaling → JetMapOrderAndDivisorBounds
def NonzeroJetTensorOfInputs : Prop := FunctionFieldInputs → Inter → JetMapOrderAndDivisorBounds → ExistsNonzeroJetTensor
def SectionProductStep : Prop := FunctionFieldInputs → GaloisBasis → SectionProductSurjectivity
def UnitDerivedProductStep : Prop := FunctionFieldInputs → GaloisBasis → LocalDerivationBehavior → JetMapRescaling → UnitDerivedProductExists
def FullDerivedImageStep : Prop := FunctionFieldInputs → GaloisBasis → IndependentTensorDecomposition → Inter → JetMapOrderAndDivisorBounds → UnitDerivedProductExists → SpanToFullDerivedImage
def EventualSpanStep : Prop := FunctionFieldInputs → GaloisBasis → IndependentTensorDecomposition → EventualSpanCondition
def EmbeddingSeparationStep : Prop := FunctionFieldInputs → LocalDerivationBehavior → EmbeddingsSeparatedByDerivation
def DisjointSupportStep : Prop := FunctionFieldInputs → EmbeddingsSeparatedByDerivation → DisjointSupport
def GenusOneAutomorphismStep : Prop := FunctionFieldInputs → GaloisBasis → LocalDerivationBehavior → GenusOneAutomorphismWithFixedPlaces
def FixedPlaceOrderStep : Prop := FunctionFieldInputs → GaloisBasis → LocalDerivationBehavior → JetMapRescaling → TwistedProductOrderBound
def GenusOneDegreeStep : Prop := FunctionFieldInputs → GaloisBasis → IndependentTensorDecomposition → GenusOneAutomorphismWithFixedPlaces → TwistedProductOrderBound → GenusOneDerivedDegreeBound
def CombinationSystemOfInputs : Prop := FunctionFieldInputs → GaloisBasis → InterpolationWeightBound
def SquareModelExistsStep : Prop := FunctionFieldInputs → SquareModelExists
def PlaceComparisonStep : Prop := FunctionFieldInputs → LocalDerivationBehavior → SquareModelPlaceComparison
def SectionEmbeddingStep : Prop := FunctionFieldInputs → SquareModelPlaceComparison → SquareModelSectionEmbedding
def UniqueDiagonalPlaceOfInputs : Prop := FunctionFieldInputs → GaloisBasis → SquareModelPlaceComparison → SquareModelSectionEmbedding → UniqueDiagonalPlace
def DiagonalVanishingStep : Prop := FunctionFieldInputs → LocalDerivationBehavior → SquareModelPlaceComparison → DiagonalVanishingCriterion
def TwistedSpanStep : Prop := FunctionFieldInputs → SquareModelPlaceComparison → SquareModelSectionEmbedding → DiagonalVanishingCriterion → DiagonalTwistedSpanInclusion
def TensorSpanDescentHypothesis : Prop := TensorSpanDescent
def SpanPropagationStep : Prop := FunctionFieldInputs → GaloisBasis → SectionProductSurjectivity → SquareModelPlaceComparison → SquareModelSectionEmbedding → DiagonalVanishingCriterion → DiagonalTwistedSpanInclusion → TensorSpanDescent → SpanConditionPropagation
def OrderTransferStep : Prop := FunctionFieldInputs → GaloisBasis → IndependentTensorDecomposition → JetMapRescaling → SquareModelPlaceComparison → SquareModelSectionEmbedding → LowDegreeOrderTransfer
def LevelRaisingStep : Prop := FunctionFieldInputs → LocalDerivationBehavior → DerivationRaisesSectionLevel
def BoundedRepresentationStep2 : Prop := FunctionFieldInputs → LocalDerivationBehavior → DisjointSupport → SquareModelPlaceComparison → UniqueDiagonalPlace → DiagonalAndOffDiagonalDerivationOrders
def DiagonalOrderStep : Prop := FunctionFieldInputs → GaloisBasis → SquareModelPlaceComparison → SquareModelSectionEmbedding → DiagonalVanishingCriterion → DerivationRaisesSectionLevel → DiagonalAndOffDiagonalDerivationOrders → DiagonalOrderEstimates
def TwistedBoundaryStep : Prop := FunctionFieldInputs → ExistsNonzeroJetTensor → SquareModelPlaceComparison → SquareModelSectionEmbedding → DiagonalVanishingCriterion → LowDegreeOrderTransfer → DiagonalOrderEstimates → TwistedBoundarySections
def EventualFullImageStep : Prop := SquareModelExists → UniqueDiagonalPlace → TwistedBoundarySections → EventualSpanCondition → SpanConditionPropagation → SpanToFullDerivedImage → EventualFullDerivedImage
def ReductionCompatibilityStep : Prop := ModelProperties → Approximation3 → JetMapRescaling → ReductionCompatibility2
def SeparableSpecializationOfInputs : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → ModelProperties → Approximation3 → EquivariantReduction
def LeadValuationStep : Prop := FunctionFieldInputs → ModelProperties → BooleanVertexApprox → JetMapRescaling → RecursiveApproxClosure → DerivedProductApproxBound → LeadCoefficientValuationBound
def GenusZeroDivisorStep : Prop := FunctionFieldInputs → ModelProperties → EquivariantReduction → GenusZeroReductionDivisor
def GenusZeroLeadStep : Prop := ModelProperties → NormalizedTensorExpansion → GenusOneDerivedDegreeBound → ReductionCompatibility2 → EquivariantReduction → GenusZeroReductionDivisor → GenusZeroLeadBound
def FiberInterpolationStep : Prop := FunctionFieldInputs → ModelProperties → InterpolationWeightBound → InterpolationOnFibers
def SectionSelectionOfInputs : Prop := FunctionFieldInputs → ModelProperties → InjectiveNonvanishingChoice → EquivariantReduction → InterpolationOnFibers → InjectiveSectionSelection
def ForwardChainStep : Prop := NormMeanDegreeAxioms → Approximation3 → TensorNormUnitBall → ReductionCompatibility2 → EquivariantReduction → JetNormDropFormula
def AveragedLeadCostStep : Prop := ModelProperties → LeadCoefficientValuationBound → InjectiveSectionSelection → AveragedLeadCostBound
def GenusZeroLeadCostStep : Prop := EquivariantReduction → GenusZeroLeadBound → InjectiveSectionSelection → GenusZeroLeadCostBound
def TransferCostStep : Prop := ModelProperties → JetNormDropFormula → AveragedLeadCostBound → GenusZeroLeadCostBound → TransferCostQuadraticBound
def WeightedJetBoundOfInputs : Prop :=
  FunctionFieldInputs → NormMeanDegreeAxioms → MainResults → Inter → TensorNormUnitBall → TensorGaloisOrthonormal → WeightedMeanBoundByImageDegrees → TransferCostQuadraticBound → WeightedJetDegreeBound
def WeightBoundOfAsymptoticEstimate : Prop := DerivationLiftProperty → DeltaQuadraticGrowth → HeightGrowthBounds → EventualFullDerivedImage → WeightedJetDegreeBound → AsymptoticQuadraticSumBound → WittWeightAtLeast

end ArithmeticCore.ValuedFunctionFields.riemannRoch
