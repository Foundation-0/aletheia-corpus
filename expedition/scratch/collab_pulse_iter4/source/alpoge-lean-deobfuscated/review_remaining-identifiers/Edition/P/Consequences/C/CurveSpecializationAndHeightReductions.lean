/- Reading edition
Defines specialization and height estimates for curve models and combines conditional
reductions for point counts, bounded models, and discriminant estimates into arithmetic
corollaries.
-/

module
public import P.Consequences.C.CurveDifferentialsAndTaylorDeterminants
public import P.Vojta.P.PolynomialRelationsAndTowerHeights

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V StatementData Finset

structure Base (σ : Type) : Type 1 where
  k : Type
  [field : Field k]
  [charZero : CharZero k]
  b : σ → k
  adjoin_eq : adjoin ℚ (Set.range b) = ⊤

attribute [instance] Base.field Base.charZero

section Defs
variable {k F : Type} [Field k] [Field F]

def HasFiniteFieldModel (z : RationalPoint2 k F) (Γ : Finset k) : Prop := (∀ g ∈ Γ, g ∈ z.A) ∧ ∀ q : ℚ, (q : k) ∈ z.A

def specializePolynomial (z : RationalPoint2 k F) (B : k[X]) : F[X] := ∑ j ∈ B.support, monomial j (z.val (B.coeff j))

def spec (z : RationalPoint2 k F) (G : k[X][X]) : F[X][X] := ∑ i ∈ G.support, monomial i (specializePolynomial z (G.coeff i))

def Over {L : Type} [Field L] [Algebra k L] (z : RationalPoint2 L F) (z₀ : RationalPoint2 k F) : Prop :=
  ∀ c ∈ z₀.A, algebraMap k L c ∈ z.A ∧ z.val (algebraMap k L c) = z₀.val c

def Birational2 (G G' : k[X][X]) : Prop := ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y t' y' : K),
  importedIsModel G t y ∧ importedIsModel G' t' y'

def IsLocallyBounded (w : AbsoluteValue F ℝ) (N : ℕ) (x : F) (B : ℝ) : Prop := w x ≤ N * B ∧ (IsNonarchimedean w → w x ≤ B)

def normalizedPlaceLogSum [NumberField F] (a : InfinitePlace F → F) (b : FinitePlace F → F) : ℝ :=
  (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ w : FinitePlace F, Real.log (w (b w))) / finrank ℚ F

def Small2 {L M : Type} [Field L] [Algebra k L] [Fintype M] [NumberField F] (D : M → Derivation k L L) (z : RationalPoint2 L F)
    (S : Finset L) (Ξ : M → Finset L) (E : ℝ) : Prop :=
  ∀ (a : M → InfinitePlace F → L) (b : M → FinitePlace F → L), (∀ i v, a i v ∈ Ξ i) → (∀ i w, b i w ∈ Ξ i) →
    (∀ w : FinitePlace F, (∀ c ∈ S, w (z.val c) = 1) → ∀ i, w (z.val (b i w)) = 1) →
      ∑ i, normalizedPlaceLogSum (fun v => z.val (D i (a i v) / a i v)) (fun w => z.val (D i (b i w) / b i w)) ≤ E

def Basic2 {L M : Type} [Field L] [Algebra k L] (D : M → Derivation k L L) (Ξ : M → Finset L) : Prop :=
  ∃ r : M → ℕ, Function.Injective r ∧ ∀ i, ∀ u ∈ Ξ i, D i u ≠ 0 ∧ ∀ j, r i < r j → D j u = 0

variable {K : Type} [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {M : Type} [DecidableEq M]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M)

def inverseEvaluationEntry (a b : 𝓑.Index2) : P.L := (Matrix.of fun b' c => coordinateValue P (.inr (j c)) b')⁻¹ a b

def normalizedEvaluation (a : 𝓑.Index2) (i : M) : P.L := ∑ b, inverseEvaluationEntry P j a b * coordinateValue P (.inr i) b

def relativeEvalRatio (o : M) (a₀ a : 𝓑.Index2) (i : M) : P.L :=
  normalizedEvaluation P j a i / normalizedEvaluation P j a o / (normalizedEvaluation P j a₀ i / normalizedEvaluation P j a₀ o)

def normalizedFactor2 (o : M) (a₀ a₁ : 𝓑.Index2) (i : M) : P.L := P.pd (.inr i) (relativeEvalRatio P j o a₀ a₁ i) / normalizedEvaluation P j a₀ i
end Defs

def HasBoundedFibers : Prop := ∀ (σ : Type) [Finite σ] (Γ : (X : Base σ) → Finset X.k), ∃ (n : ℕ) (X : Fin n → Base σ),
  ∀ (F : Type) [Field F] [CharZero F] (b : σ → F), ∃ (i : Fin n) (z : RationalPoint2 (X i).k F), HasFiniteFieldModel z (Γ (X i)) ∧
    ∀ s, (X i).b s ∈ z.A ∧ z.val ((X i).b s) = b s

def ForwardStep : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), importedIsModel G t y → ∀ Γ : Finset K, ∃ (Γ₀ : Finset k) (B : k[X]), B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : RationalPoint2 k F), HasFiniteFieldModel z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (specializePolynomial z₀ B).eval t' ≠ 0 → ∃ z : RationalPoint2 K F, HasFiniteFieldModel z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y' ∧ ∀ D' : Derivation ℤ F F, D t = 1 → (∀ c, D' (z₀.val c) = 0) →
          ∀ g ∈ Γ, D' (z.val g) = z.val (D g) * D' t'

def SimultaneousPointSpecialization : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), importedIsModel G t y → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : IndependentCurveCopies D ι)
    (Γ : Finset P.L), ∃ (Γ₀ : Finset k) (N : ℕ), ∀ (F : Type) [Field F] (z₀ : RationalPoint2 k F), HasFiniteFieldModel z₀ Γ₀ →
      ∀ T : Set (F × F), (∀ p ∈ T, (spec z₀ G).evalEval p.1 p.2 = 0) → N < (Prod.fst '' T).encard →
        ∃ z : RationalPoint2 P.L F, HasFiniteFieldModel z Γ ∧ Over z z₀ ∧ ∀ i, (z.val (P.x i t), z.val (P.x i y)) ∈ T

def CurveModelSpecializationDichotomy : Prop := ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]),
  (∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), IsCurveFunctionField k K ∧ importedIsModel G t y) ∨
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : RationalPoint2 k F), HasFiniteFieldModel z Γ →
      ∀ (K : Type) [Field K] [Algebra F K] (t y : K), IsCurveFunctionField F K → ¬ importedIsModel (spec z G) t y

def GenusPreservedBySpecialization : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  IsCurveFunctionField k K → importedIsModel G t y → ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : RationalPoint2 k F), HasFiniteFieldModel z Γ →
    ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), importedIsModel (spec z G) t' y' → genus2 F K' = genus2 k K

def BirationalModelSpecialization : Prop := ∀ (k : Type) [Field k] [CharZero k] (G G' : k[X][X]), Birational2 G G' → ∃ Γ : Finset k,
  ∀ (F : Type) [Field F] (z : RationalPoint2 k F), HasFiniteFieldModel z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K),
    importedIsModel (spec z G) t y → ∃ t' y' : K, importedIsModel (spec z G') t' y'

def AlgebraicSpecializationHeightBound : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (f : K),
  IsAlgebraic (adjoin ℚ (Set.range y)) f → ∃ (Γ : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K F), HasFiniteFieldModel z Γ → ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def CoefficientDescentFromPoints : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K) (n : ℕ),
  importedIsModel G t y → G.IsPrimitive → DegreeLe2 G n → ∀ (k₀ : Subfield k) (p : Fin (2 * n ^ 2 + 1) → k × k),
    Function.Injective (Prod.fst ∘ p) → (∀ i, (p i).1 ∈ k₀ ∧ (p i).2 ∈ k₀ ∧ G.evalEval (p i).1 (p i).2 = 0) →
      ∃ c : k, c ≠ 0 ∧ ∀ i j, c * (G.coeff i).coeff j ∈ k₀

def PlanePointAndGenusBounds : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), IsCurveFunctionField k K → importedIsModel G t y → DegreeLe2 G n →
    (points2 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (points2 k K).encard + c) ∧ genus2 k K ≤ c

def HasPlaneModelOfBoundedDegree (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  2 ≤ genus2 k K → ∃ (G : k[X][X]) (t y : K), importedIsModel G t y ∧ DegreeLe2 G (n (genus2 k K))

def TowerConstants2 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ), ∃ T : Finset X.k, 0 ∉ T ∧
  ∀ (K : Type) [Field K] [Algebra X.k K] (G : X.k[X][X]) (t y : K) (D : Derivation X.k K K), importedIsModel G t y → D t = 1 →
    ∀ (A M : Type) [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M] (P : IndependentCurveCopies D (A ⊕ M)) (S : Finset P.L)
      (Ξ : M → Finset P.L), 0 ∉ S → (∀ c ∈ T, algebraMap X.k P.L c ∈ S) → (∀ a, P.x (.inl a) t ∈ S) →
      Basic2 (P.pd ∘ Sum.inr) Ξ → ∀ ε > (0 : ℝ), ∃ Γ : Finset P.L, ∀ d ∈ 𝒟, ∃ C : ℝ,
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : RationalPoint2 P.L F) (H : ℝ), HasFiniteFieldModel z Γ → 0 ≤ H →
          (∀ s, ht (z.val (algebraMap X.k P.L (X.b s))) ≤ H) → (∀ i, ht (z.val (P.x i t)) + ht (z.val (P.x i y)) ≤ H) →
            Small2 (P.pd ∘ Sum.inr) z S Ξ (2 * ∑ c ∈ S, ht (z.val c) + ε * H + err C (Real.log |(discr F : ℝ)|) / d)

def PointHeightBound : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ) (K : Type) [Field K] [Algebra X.k K]
  (𝓑 : IntegralBasisData X.k K) (y : K), IsCurveFunctionField X.k K → 2 ≤ genus2 X.k K →
    ∃ (Ξ Γ : Finset K) (S : Finset X.k) (C : ℝ), (∀ u ∈ Ξ, 𝓑.D u ≠ 0) ∧ 0 ∉ S ∧ 0 ≤ C ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K F) (E : ℝ) (S' : Finset K), HasFiniteFieldModel z Γ → 0 ≤ E →
        (∀ c ∈ S, algebraMap X.k K c ∈ S') → Small2 (fun _ : Unit => 𝓑.D) z S' (fun _ => Ξ) E →
          ht (z.val 𝓑.t) + ht (z.val y) ≤ C * (1 + ∑ s, ht (z.val (algebraMap X.k K (X.b s))) + E)

def EvaluationRatioDerivativeProperties : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (𝓑 : IntegralBasisData k K) (M : Type) [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M),
    (∀ a, ∀ i ∉ Set.range j, normalizedEvaluation P j a i ≠ 0) ∧ ∀ o ∉ Set.range j, ∀ a₀ a₁, a₀ ≠ a₁ →
      ∀ i ∉ insert o (Set.range j), normalizedFactor2 P j o a₀ a₁ i ≠ 0 ∧
        ∀ i' ∉ insert o (Set.range j), i' ≠ i → P.pd (.inr i') (relativeEvalRatio P j o a₀ a₁ i) = 0

def LocalEvaluationPowerBounds : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ 𝓑 : IntegralBasisData k K, 𝓑.Smooth2 → Nonempty 𝓑.Index2 → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M), ∃ Γ₁ : Finset P.L, ∀ η > (0 : ℝ),
      ∃ (S Γ : Finset P.L) (Ξ : M → Finset P.L) (c : 𝓑.Index2 → P.L) (h : M → P.L) (m : 𝓑.Index2 → ℕ)
        (e : 𝓑.Index2 → 𝓑.Index2 → ℕ) (n N : ℕ), (∀ g ∈ S, g ∈ P.sub2 (Set.range Sum.inl)) ∧
        (∀ i, ∀ u ∈ Ξ i, u ∈ P.sub2 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) ∧
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.Index2 * m a) ∧ (∀ i, h i ≠ 0) ∧ 0 < n ∧
        ∀ (F : Type) [Field F] (z : RationalPoint2 P.L F), HasFiniteFieldModel z Γ → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ g ∈ Γ₁, w (z.val g) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, IsLocallyBounded w N (z.val (h i)) (μ i ^ n * ν ^ (η * n))) ∧
            ((∀ i l, w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)⁻¹) ≤ μ i) → ∀ a i,
              IsLocallyBounded w N (z.val (c a * normalizedEvaluation P j a i ^ m a))
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ (η * m a)))) ∧
          (IsNonarchimedean w → (∀ g ∈ S, w (z.val g) ≤ 1) → (∀ i a, w (z.val (coordinateValue P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ n) ∧
              ∀ a b, w (z.val (c a * inverseEvaluationEntry P j a b ^ m a)) ≤ ∏ b', μ (j b') ^ e a b')

def EvaluationRatioHeightBounds : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ 𝓑 : IntegralBasisData k K, 𝓑.Smooth2 → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M))
    (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2), o ∉ Set.range j → a₀ ≠ a₁ → ∃ (Γ₁ : Finset P.L) (C₁ : ℝ), 0 ≤ C₁ ∧
      ∀ η > (0 : ℝ), ∀ candidates : Finset K, (∀ u ∈ candidates, 𝓑.D u ≠ 0) → ∃ (S₀ Γ : Finset P.L) (Ξ targetFiltration : M → Finset P.L) (C : ℝ),
        0 ∉ S₀ ∧ (∀ g ∈ S₀, g ∈ P.sub2 (Set.range Sum.inl)) ∧ Basic2 (P.pd ∘ Sum.inr) Ξ ∧
        Basic2 (P.pd ∘ Sum.inr) targetFiltration ∧ ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.L F) (S : Finset P.L)
          (E H : ℝ), HasFiniteFieldModel z Γ → S₀ ⊆ S → 0 ≤ E → 0 ≤ H → (∀ g ∈ Γ₁, ht (z.val g) ≤ H) →
          Small2 (P.pd ∘ Sum.inr) z S Ξ E → Small2 (P.pd ∘ Sum.inr) z S targetFiltration E →
            (∀ i, Small2 (fun _ : Unit => P.pd (.inr i)) z S (fun _ => candidates.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
              (C₁ * (E + η * H) + C)) ∧
            ∀ i i', i ∉ insert o (Set.range j) → i' ∉ insert o (Set.range j) →
              (∀ a, ht (z.val (relativeEvalRatio P j o a₀ a i)) ≤ C₁ * (E + η * H) + C) ∧
                ht (z.val (normalizedFactor2 P j o a₀ a₁ i / normalizedFactor2 P j o a₀ a₁ i')) ≤ C₁ * (E + η * H) + C

def BoundedModelOverRatioField (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (𝓑 : IntegralBasisData k K) (G : k[X][X]) (y : K), 𝓑.Smooth2 → importedIsModel G 𝓑.t y → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2), o ∉ Set.range j → a₀ ≠ a₁ →
    genus2 k K + 2 * n (genus2 k K) ^ 2 + 2 ≤ Fintype.card M →
      ∃ G' : P.L[X][X], Birational2 (G.map (mapRingHom (algebraMap k P.L))) G' ∧ DegreeLe2 G' (n (genus2 k K)) ∧
        ∀ l l', (G'.coeff l).coeff l' ∈ adjoin ℚ {g | ∃ i i' a, i ∉ insert o (Set.range j) ∧
          i' ∉ insert o (Set.range j) ∧ (g = relativeEvalRatio P j o a₀ a i ∨ g = normalizedFactor2 P j o a₀ a₁ i / normalizedFactor2 P j o a₀ a₁ i')}

def LargeHeightPointFiniteness (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → IsCurveFunctionField F K → 2 ≤ genus2 F K → importedIsModel (G.map (mapRingHom (algebraMap F₀ F))) t y →
    DegreeLe2 G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + height2 G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def ErrorBoundedPointCount (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∀ η > (0 : ℝ), ∃ (C₁ : ℝ) (N : ℕ),
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → IsCurveFunctionField F K → genus2 F K = g →
    importedIsModel (G.map (mapRingHom (algebraMap F₀ F))) t y → DegreeLe2 G (n g) → height2 G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), importedIsModel (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ DegreeLe2 G' (n g) ∧
        height2 G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * height2 G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def NumberFieldHeightFacts : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def FiniteBaseCoverReduction : Prop := SmallHeight.OpenLocusPointLifting → HasBoundedFibers
def SimultaneousSpecializationReduction : Prop := ForwardStep → SimultaneousPointSpecialization
def ModelDichotomyOfBaseChange : Prop := CurveBaseChangeWithDerivations → CurveModelSpecializationDichotomy
def GenusSpecializationReduction : Prop := RegularDualBasisExistence → DifferentialBasisProperties → PeriodRepresentation → ForwardStep → GenusPreservedBySpecialization
def BirationalSpecializationReduction : Prop := ForwardStep → BirationalModelSpecialization
def AlgebraicHeightReduction : Prop := SmallHeight.GeneratedFieldHeightBound → AlgebraicSpecializationHeightBound
def PlanePointBoundsOfTraceCriterion : Prop := TraceDualCriterion → PlanePointAndGenusBounds
def BoundedModelOfDifferentialModel : Prop := RegularDualBasisExistence → DifferentialBasisProperties → ∀ n, Constructions3 n → HasPlaneModelOfBoundedDegree n
def TowerEstimateReduction : Prop := DualDerivationsExist → ∀ 𝒟 err, LogJacobianHeightBound3 𝒟 err → TowerConstants2 𝒟 err
def PointHeightBoundReduction : Prop := DifferentialBasisProperties → PeriodRepresentation → AlgebraicSpecializationHeightBound → PointHeightBound
def RatioDerivativeReduction : Prop := DifferentialBasisProperties → IndependentEvaluationDetNonzero → EvaluationRatioDerivativeProperties
def LocalEvaluationPowerReduction : Prop := DifferentialBasisProperties → IndependentEvaluationDetNonzero → TaylorHomAndHankelProperties → HankelCommonZeroRigidity → RestrictedHankelGrowthBound → WeightedFiltrationPolynomialExtension →
  FiniteCommonDegreeSystem → BoundedShearElimination → FiniteSpecializationBound → LocalEvaluationPowerBounds
def EvaluationRatioHeightReduction : Prop := EvaluationRatioDerivativeProperties → PeriodRepresentation → LocalEvaluationPowerBounds → EvaluationRatioHeightBounds
def RatioFieldModelReduction : Prop := CurveBaseChangeWithDerivations → DifferentialBasisProperties → IndependentEvaluationDetNonzero → EvaluationRatioDerivativeProperties → GenusPreservedBySpecialization → CoefficientDescentFromPoints →
  ∀ n, Constructions3 n → BoundedModelOverRatioField n
def LargePointBoundReduction : Prop := HasBoundedFibers → CurveModelSpecializationDichotomy → GenusPreservedBySpecialization → RegularDualBasisExistence → ForwardStep → PointHeightBound → SmallHeight.GeneratedFieldHeightBound →
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstants2 𝒟 err → LargeHeightPointFiniteness 𝒟 err
def SmallModelAndPointReduction : Prop := HasBoundedFibers → CurveModelSpecializationDichotomy → GenusPreservedBySpecialization → RegularDualBasisExistence → DifferentialBasisProperties → IndependentCurveCopiesExistence → CurveCopiesEmbedding →
  SimultaneousPointSpecialization → BirationalModelSpecialization → PointHeightBound → EvaluationRatioHeightBounds → SmallHeight.GeneratedFieldHeightBound → ∀ n, BoundedModelOverRatioField n →
    ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstants2 𝒟 err → ErrorBoundedPointCount n 𝒟 err
def FixedFieldCorollaryReduction : Prop := PlanePointAndGenusBounds → NumberFieldHeightFacts → ∀ n, HasPlaneModelOfBoundedDegree n →
  (∀ d, LargeHeightPointFiniteness {d} fun C L => C * (1 + L)) → (∀ d, ErrorBoundedPointCount n {d} fun C L => C * (1 + L)) → UniformPlaceCountBound
def DiscriminantModelBoundReduction : Prop := PlanePointAndGenusBounds → ∀ n, HasPlaneModelOfBoundedDegree n →
  (LargeHeightPointFiniteness Set.univ fun C L => C * (1 + L)) → (ErrorBoundedPointCount n Set.univ fun C L => C * (1 + L)) → SmallHeightModelExists
def DiscriminantModelCorollaryReduction : Prop := NumberFieldHeightFacts → SmallHeightModelExists → LargeCurvesFinitelyMany
def FixedDegreePointBoundReduction : Prop := PlanePointAndGenusBounds → NumberFieldHeightFacts → ∀ n, HasPlaneModelOfBoundedDegree n →
  (∀ d, LargeHeightPointFiniteness {d} fun C L => L + C) → (∀ d, ErrorBoundedPointCount n {d} fun C L => L + C) → DegreeUniformPlaceBound
def PlaneCorollaryOfDegreePointBound : Prop := PlanePointAndGenusBounds → DegreeUniformPlaceBound → PlaneModelZeroCountBound

theorem assemble_integral_and_thue_corollaries {n : ℕ → ℕ} (compare : PlanePointAndGenusBounds) (facts : NumberFieldHeightFacts) (model : HasPlaneModelOfBoundedDegree n)
    (expTower : ∀ 𝒟 err, LogJacobianHeightBound3 𝒟 err → TowerConstants2 𝒟 err)
    (hMonotoneTransfer : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstants2 𝒟 err → LargeHeightPointFiniteness 𝒟 err)
    (key : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstants2 𝒟 err → ErrorBoundedPointCount n 𝒟 err)
    (field : FixedFieldCorollaryReduction) (twice_score_sub_norm_sq_le : DiscriminantModelBoundReduction) (hPartialStep : DiscriminantModelCorollaryReduction) (degree : FixedDegreePointBoundReduction)
    (hPlaneCorollary : PlaneCorollaryOfDegreePointBound) : IntegralAndThueCorollaries := by
  have weak : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => C * (1 + L) := fun L hL _ _ h =>
    mul_le_mul_of_nonneg_right h (by linarith)
  have hAddMono : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => L + C := fun L _ _ _ h => by simpa using h
  refine ⟨fun h => field compare facts n model (fun d => hMonotoneTransfer _ _ weak (expTower _ _ (h d)))
    fun d => key _ _ weak (expTower _ _ (h d)), fun h => ?_, fun h => ?_⟩
  · have hs := twice_score_sub_norm_sq_le compare n model (hMonotoneTransfer _ _ weak (expTower _ _ h)) (key _ _ weak (expTower _ _ h))
    exact ⟨hs, hPartialStep facts hs⟩
  · have hd := degree compare facts n model (fun d => hMonotoneTransfer _ _ hAddMono (expTower _ _ (h d)))
      fun d => key _ _ hAddMono (expTower _ _ (h d))
    exact ⟨hd, hPlaneCorollary compare hd⟩

end ArithmeticResults.Curves2
