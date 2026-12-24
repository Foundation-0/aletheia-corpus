/- Reading edition
Defines normalized Weil heights on algebraic numbers, an adelic distance structure with
averaging functional, Zariski-dense specialization predicates, and the hypothesis
statements combining them to bound heights of iterates.
-/

import P.AdditionalResults.H.HeightReductionStatementsForMaps
import P.AdditionalResults.E.EffectiveAlgebraicGeometryHypotheses
import P.AdditionalResults.A.ArithmeticAndBivariateIngredientStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.K
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)

variable {N : ℕ}
instance binaryEquiv {ι : Type} [Fintype ι] (x : ι → Qbar) : NumberField (IntermediateField.adjoin ℚ (Set.range x)) :=
  { to_finiteDimensional :=
      IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral }
def absLogHeight2 {ι : Type} [Fintype ι] (x : ι → Qbar) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
    IntermediateField.adjoin ℚ (Set.range x))) / finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
def logHeightOne (u : Qbar) : ℝ := absLogHeight2 ![u, 1]
def projLogHeight (a : Fin N → Qbar) : ℝ := absLogHeight2 (consOne a)
structure AdelicMeasure (E : IntermediateField ℚ Qbar) (p₀ D : ℕ) (θ : ℝ) where
  X : Type
  v : X → AbsoluteValue Qbar ℝ
  τ : X → Qbar ≃+* Qbar
  M : (X → ℝ) →ₗ[ℝ] ℝ
  nonarchimedean2 : ∀ x, IsNonarchimedean (v x)
  int : ∀ x (n : ℕ), 1 ≤ n → n ≤ p₀ → v x n = 1
  law : ∀ x a, τ x a ∈ E → v x a ≤ 1 → v x (τ x a - a) < 1
  valuationGap : ∀ x a, (minpoly ℚ a).natDegree ≤ D → v x a < 1 → v x a ≤ Real.exp (-1)
  exists_uniform_multiplier_of_lifts : ∀ x, ∃ ϖ, v x ϖ = Real.exp (-1)
  one : M 1 = 1
  pos : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) → 0 ≤ M f
  hDetBounded2 : ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) Qbar) (f : X → ℝ), A.det ≠ 0 → (∃ C, ∀ x, |f x| ≤ C) →
    (∀ x, f x ≤ TwoEmbeddingInterpolation.logDetDefect2 (v x) A) → θ * M f ≤ ∑ i, absLogHeight2 (A i) + r * Real.log r
def localChordalLog (v : AbsoluteValue Qbar ℝ) (u u' : Qbar) : ℝ :=
  Real.log (max 1 (Real.exp 1 * (v (u - u') / (max (v u) 1 * max (v u') 1))))
variable {E : IntermediateField ℚ Qbar} {p₀ D : ℕ} {θ : ℝ}
def AdelicMeasure.averageDistance (μ : AdelicMeasure E p₀ D θ) (a b : μ.X → Qbar) : ℝ := μ.M fun x => localChordalLog (μ.v x) (a x) (b x)
def AdelicMeasure.pairDistance (μ : AdelicMeasure E p₀ D θ) (c : μ.X → Qbar) (ψ : (Fin N → Qbar) → Qbar) (a b : Fin N → Qbar) : ℝ :=
  μ.averageDistance (fun x => (μ.τ x).symm (c x * ψ (μ.τ x ∘ a))) fun x => c x * ψ b
def IsRationalOver (E : IntermediateField ℚ Qbar) (T : ℕ) (ψ : (Fin N → Qbar) → Qbar) (B : hMulBound6 N) : Prop := ∃ A : hMulBound6 N, Corresponds E A ∧ Corresponds E B ∧
  A.totalDegree ≤ T ∧ B.totalDegree ≤ T ∧ ∀ y, eval y B ≠ 0 → ψ y = eval y A / eval y B
def denseSpecializations {Ω : Type} [Field Ω] [Algebra Qbar Ω] (ξ η : Fin N → Ω) (k : ℕ) (P : (Fin N → Qbar) → (Fin N → Qbar) → Prop) : Prop :=
  ∀ q : BinaryPolynomial2 N, q.totalDegree ≤ k → aeval (Sum.elim ξ η) q ≠ 0 → ∃ a b, P a b ∧
    defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b) ∧ eval (Sum.elim a b) q ≠ 0
def Condition (Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N) (H : ℝ) (a : Fin N → Qbar) : Prop := den Φ a ≠ 0 ∧ projLogHeight a ≤ H ∧ projLogHeight (act2 Φ a) ≤ H
def HeightNondecreasing (Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N) (U : ℝ) (a : Fin N → Qbar) : Prop := den Φ a ≠ 0 ∧ projLogHeight a ≤ projLogHeight (act2 Φ a) + U
def totalVariationDistance (f : ArithmeticBackground.HomogeneousSelfMap Qbar N) (A : hMulBound6 N) (m : ℕ) (y : Fin N → Qbar) : Qbar := eval y A / den f y ^ m
def SeparatedByPoints (f : ArithmeticBackground.HomogeneousSelfMap Qbar N) (n₀ : ℕ) {n : ℕ} (A : Fin n → hMulBound6 N) (m : ℕ) : Prop := ∀ v : AbsoluteValue Qbar ℝ,
  IsNonarchimedean v → (∀ j : ℕ, 1 ≤ j → j ≤ n₀ → v j = 1) → ∀ y y', den f y ≠ 0 → den f y' ≠ 0 → act2 f y = act2 f y' →
    (∀ i, ∃ u, v (totalVariationDistance f (A i) m y - u) < v u ∧ v (totalVariationDistance f (A i) m y' - u) < v u) → y = y'
def Lift {K : Type} [Field K] {e : ℕ} (σ : K →+* Qbar) (f : HomogeneousSelfMap K N e) (g : ArithmeticBackground.HomogeneousSelfMap Qbar N) : Prop :=
  g.d = e ∧ ∀ i, g.F i = map σ (f.F i)

structure CongruencePlaces2 (L : Type) [Field L] [NumberField L] (p₀ : ℕ) where
  S : Finset (NumberField.FinitePlace L)
  p : NumberField.FinitePlace L → ℕ
  τ : NumberField.FinitePlace L → L ≃+* L
  prime : ∀ w ∈ S, (p w).Prime ∧ p₀ < p w ∧ w (p w : L) < 1
  law : ∀ w ∈ S, ∀ a, w (τ w a) = w a ∧ (w a ≤ 1 → w (τ w a - a) < 1)
def AdelicallyClose {K : Type} [Field K] (σ σ' : K →+* Qbar) (p₀ : ℕ) (θ : ℝ) : Prop := ∀ Y : Finset Qbar,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* Qbar) (s s' : K →+* L), j.comp s = σ ∧ j.comp s' = σ' ∧
    (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : CongruencePlaces2 L p₀, (∀ w ∈ Λ.S, ∀ a, Λ.τ w (s a) = s' a) ∧
      θ * finrank ℚ L ≤ ∑ w ∈ Λ.S, -Real.log (w (Λ.p w : L))

def HeightAxioms2 : Prop := (∀ (L ι : Type) [Field L] [NumberField L] [Fintype ι] (j : L →+* Qbar) (x : ι → L),
    absLogHeight2 (j ∘ x) = Height.logHeight x / finrank ℚ L) ∧
  (∀ N (a : Fin N → Qbar), 0 ≤ projLogHeight a ∧ (∀ l, logHeightOne (a l) ≤ projLogHeight a) ∧ ∀ H : ℝ, (∀ l, logHeightOne (a l) ≤ H) → projLogHeight a ≤ N * H) ∧
  ∀ (ι : Type) (s : Finset ι) (u : Qbar) (t : ι → Qbar) (H : ℝ), logHeightOne u ≤ H → (∀ i ∈ s, logHeightOne (t i) ≤ H) →
    logHeightOne (∑ i ∈ s, (u - t i)) ≤ s.card * (2 * H + 2)
def AdelicMeasureExists : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* Qbar) (p₀ D : ℕ) (θ : ℝ)
  (E : IntermediateField ℚ Qbar) [FiniteDimensional ℚ E], 0 < θ → 1 ≤ D → AdelicallyClose σ σ' p₀ θ → ∃ μ : AdelicMeasure E p₀ D (θ / D), ∀ x a, μ.τ x (σ a) = σ' a
def AdelicCloseSymm : Prop := ∀ (K : Type) [Field K] (p₀ : ℕ) (θ : ℝ) (σ σ' : K →+* Qbar), AdelicallyClose σ σ' p₀ θ → AdelicallyClose σ' σ p₀ θ
def AgreementFieldBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ) (K₁ : IntermediateField ℚ K), 0 ≤ θ →
  (∀ σ σ' : K →+* Qbar, AdelicallyClose σ σ' p₀ θ → ∀ a ∈ K₁, σ a = σ' a) →
    logDiscr K₁ ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)
def AdelicDistancePseudometric : Prop := ∀ E p₀ D θ (μ : AdelicMeasure E p₀ D θ), (∀ a b, μ.averageDistance a b = μ.averageDistance b a) ∧
  (∀ a b c, μ.averageDistance a c ≤ μ.averageDistance a b + μ.averageDistance b c) ∧ ∀ [FiniteDimensional ℚ E],
    finrank ℚ E ^ 2 ≤ D → ∀ u : μ.X → Qbar, (∀ x, u x ∈ E) → μ.averageDistance (fun x => (μ.τ x).symm (u x)) u = 0
def PigeonholeApproximation : Prop := ∀ E p₀ D θ (μ : AdelicMeasure E p₀ D θ) [FiniteDimensional ℚ E] (M : ℕ), 0 < θ → 1 ≤ M →
  finrank ℚ E ≤ D → ∃ c : Fin (2 * M + 1) → μ.X → Qbar, (∀ i x, c i x ∈ E) ∧ ∀ (J : Type) (s : Finset J) (u t : J → Qbar)
    (H ε : ℝ), (∀ j ∈ s, u j ∈ E ∧ u j ≠ 0 ∧ logHeightOne (u j) ≤ H ∧ ∀ i, μ.averageDistance (fun x => c i x * u j) (fun x => c i x * t j) ≤ ε) →
    s.card * ((2 * M + 1) * ε + (2 * H + 4) / (θ * M)) < 1 → ∃ x, ∀ j ∈ s, μ.v x (t j - u j) < μ.v x (u j)
def ProximityReduction : Prop := ∀ N, ∃ c : ℕ, ∀ E p₀ D θ (μ : AdelicMeasure E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : ArithmeticBackground.HomogeneousSelfMap Qbar N) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → Qbar) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → AlgIndependent ξ → IsRationalOver E R ψ B → aeval η B ≠ 0 →
  denseSpecializations ξ η (Φ.d ^ c) (fun a b => Condition Φ H a ∧ Condition Φ' H b ∧ μ.pairDistance cc ψ a b ≤ β₀) → ∃ q : BinaryPolynomial2 N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      Condition Φ H a → Condition Φ' H b → μ.pairDistance cc ψ a b ≤ β₀ + 1 / R
def HeightTransfer5 : Prop := ∀ N, ∃ c : ℕ, ∀ (S : Set (BinaryPolynomial2 N)) (Φ Φ' : ArithmeticBackground.HomogeneousSelfMap Qbar N) (Ω : Type) [Field Ω] [Algebra Qbar Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → filtrationScore S R → Top S (Sum.elim ξ η) →
  AlgIndependent ξ → (∀ l, IsAlgebraicOverAdjoin3 Qbar ξ (η l)) →
  denseSpecializations ξ η (Φ.d ^ c) (fun a b => HeightNondecreasing Φ U a ∧ HeightNondecreasing Φ' U b ∧ projLogHeight (act2 Φ a) ≤ U ∧ ∀ l, logHeightOne (act2 Φ' b l) ≤ h₀) →
  ∃ q : BinaryPolynomial2 N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → HeightNondecreasing Φ U a → HeightNondecreasing Φ' U b →
      ∀ l, logHeightOne (act2 Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + projLogHeight (act2 Φ a))
def LiftHeightGrowth : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : HomogeneousSelfMap K N e) (X Y : Set (CoordSpace K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.MapsToProj X Y → ActiveKeysBounded U X → ActiveKeysBounded U Y → GeneralPosition2 (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * projLogHeight a ≤ projLogHeight (act2 g a) + e ^ c * U
def AuxiliaryPolynomialBound : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : HomogeneousSelfMap K N e) (X Y : Set (CoordSpace K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.MapsToProj X Y → ActiveKeysBounded U X → ActiveKeysBounded U Y → GeneralPosition2 (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      SeparatedByPoints g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • consOne a ∈ X → ∀ i,
        logHeightOne (totalVariationDistance g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U

def shiftedOrbit {Ω : Type} [Field Ω] [Algebra Qbar Ω] (f : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N) (j : ℕ) (a : Fin N → Ω) (n : ℕ) : Fin N → Ω :=
  Nat.rec a (fun n b => act2 (f (j + n)) b) n
def withinBounds {Ω : Type} [Field Ω] [Algebra Qbar Ω] (f : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N) (j n : ℕ) (a : Fin N → Ω) : Prop :=
  ∀ i < n, den (f (j + i)) (shiftedOrbit f j a i) ≠ 0
structure OrbitPairSetup (N L W c₀ p₀ : ℕ) where
  (D : ℕ) (θ U : ℝ)
  E : IntermediateField ℚ Qbar
  μ : AdelicMeasure E p₀ D θ
  fin : FiniteDimensional ℚ E
  (f f' : ℕ → ArithmeticBackground.HomogeneousSelfMap Qbar N)
  Dg : (Fin N → Qbar) → (Fin N → Qbar) → Prop
  (n m : ℕ → ℕ)
  A : ∀ j, Fin (n j) → hMulBound6 N
  hDegreeBounds : finrank ℚ E ≤ W ∧ finrank ℚ E ^ 2 ≤ D
  hU : 1 ≤ U ∧ U ≤ θ * W ^ c₀
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2 ∧ (f' j).d = (f j).d ∧ ∀ i, Corresponds E ((f' j).F i)
  cr : ∀ j < L, ∀ a, (den (f j) a ≠ 0 → W * projLogHeight a ≤ projLogHeight (act2 (f j) a) + U) ∧
    (den (f' j) a ≠ 0 → W * projLogHeight a ≤ projLogHeight (act2 (f' j) a) + U)
  stageBounds : ∀ j < L, n j ≤ W ^ c₀ ∧ m j ≤ W ^ c₀ ∧ SeparatedByPoints (f' j) (W ^ c₀) (A j) (m j) ∧
    ∀ i, Corresponds E (A j i) ∧ (A j i).totalDegree ≤ W ^ c₀
  dg : ∀ a b, Dg a b → withinBounds f 0 L a ∧ withinBounds f' 0 L b ∧ ∀ j ≤ L, projLogHeight (shiftedOrbit f 0 a j) ≤ U ∧ projLogHeight (shiftedOrbit f' 0 b j) ≤ U ∧
    (∀ l, shiftedOrbit f 0 a j l ∈ E ∧ shiftedOrbit f' 0 b j l ∈ E) ∧ (∀ x, μ.τ x ∘ shiftedOrbit f 0 a j = shiftedOrbit f' 0 b j) ∧
    (j < L → ∀ i, eval (shiftedOrbit f' 0 b j) (A j i) ≠ 0 ∧ logHeightOne (totalVariationDistance (f' j) (A j i) (m j) (shiftedOrbit f' 0 b j)) ≤ U)
def LinearRelationExists : Prop := ∀ N c₀, ∃ L k : ℕ, ∀ W, k ≤ W → ∀ w : OrbitPairSetup N L W c₀ (W ^ k), ∃ (q q' : hMulBound6 N) (G : Fin N → hMulBound6 N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
def MainImplication10 : Prop := GenericSpecializationBound2 → IntegralityDegreeBound → AlgebraicFiberCountBound2 → GenericPointLifting → MapAlgebraicOverSource → DegreeBoundOfNonAlgebraic → GaloisFixedDescent → FieldEnlargementBound → SpecializationExtension → HeightAxioms2 → AdelicDistancePseudometric → PigeonholeApproximation → ProximityReduction → HeightTransfer5 → LinearRelationExists
def OrbitRigidityReduction : Prop := HeightAxioms2 → AdelicMeasureExists → AdelicCloseSymm → AgreementFieldBound → LiftHeightGrowth → AuxiliaryPolynomialBound → LinearRelationExists → ∀ N, OrbitRigidity N

end SupplementaryConditions.K
