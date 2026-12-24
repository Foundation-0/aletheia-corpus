/- Reading edition
Introduces germs of function fields with a transcendence basis and dual derivations, sized
algebraic elements, and statement predicates for closure, matrix, dual frame, integrality
and extension properties, with their reduction implications.
-/

module
public import P.Vojta.A.AdelicLogTangentHeightStatements
public import P.Vojta.Q.QuantitativeEliminationInterfaces
public import P.Vojta.L.LogJacobianSpecializationFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open ArithmeticCore.UniformSelection.PolyNorms (Small2)
open ArithmeticCore.V.Main7 (InvMemOfValNeZero)
open ArithmeticCore.V.Main7.SubstMap (subst RegularSystemExtension RegularSystemDerivativeElimination)
open Fintype (card)

def size (L : ℕ) : ℕ := 2 ^ 2 ^ L

def endpointCutWeight (a k : ℕ) : ℕ := (1000 * (a + 1)) ^ k

def Sized2 (X L : ℕ) {σ K : Type} [CommRing K] (y : σ → K) (f : K) : Prop :=
  ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ Small2 X (size L) P ∧ aeval (fun o : Option σ => o.elim f y) P = 0

structure Germ (F : Type) [Field F] : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis ℚ T
  D : Fin s → Derivation ℚ K K
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
  z : RationalPoint2 K F
  isLocal : InvMemOfValNeZero z
  bound28 : Subfield.closure (z.A : Set K) = ⊤
  mem : ∀ i, T i ∈ z.A

attribute [instance] Germ.field Germ.charZero

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def weightedSimplex (X L : ℕ) (f : 𝒢.K) : Prop := f ∈ 𝒢.z.A ∧ Sized2 X L 𝒢.T f

def GridBoundary (X L : ℕ) {κ : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  LinearIndependent 𝒢.K v ∧ ∀ a i, 𝒢.weightedSimplex X L (v a (𝒢.T i))

def CompleteDerivationFrame (X L : ℕ) {κ β : Type} [Fintype κ] [Fintype β] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop := 𝒢.GridBoundary X L (Sum.elim v u) ∧ card κ + card β = 𝒢.s

def derivationEvalMatrix {κ ι : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) : Matrix κ ι F :=
  Matrix.of fun a l => 𝒢.z.val (v a (f l))

def Admissible4 (a X L k : ℕ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 2 ≤ X ∧
  ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → Small2 X (size (L + endpointCutWeight a k)) H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def StronglyAdmissible (a X L L' : ℕ) (J : ℝ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 0 < L ∧ 2 ≤ X ∧
  ∃ m : ℕ, ((m + 2) ^ size L' : ℕ) * Real.log X ≤ J ∧
    ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → ArithmeticCore.SmallHeight (size L') m J H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def NonexceptionalSUnitValuationBound (a X L : ℕ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  card ι ≤ a ∧ ∀ l, 𝒢.weightedSimplex X L (f l) ∧ 𝒢.z.val (f l) ≠ 0

def HeightBoundedValues (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  𝒢.NonexceptionalSUnitValuationBound a X L f ∧ ∑ l, logHeight₁ (𝒢.z.val (f l)) ≤ a * J

structure Extension3 {F' : Type} [Field F'] [Algebra F F'] (𝒢' : Germ F') where
  j : 𝒢.K →+* 𝒢'.K
  e : Fin 𝒢.s ↪ Fin 𝒢'.s
  coord : ∀ i, 𝒢'.T (e i) = j (𝒢.T i)
  val : ∀ x ∈ 𝒢.z.A, j x ∈ 𝒢'.z.A ∧ 𝒢'.z.val (j x) = algebraMap F F' (𝒢.z.val x)
  deriv : ∀ x, (∀ i, 𝒢'.D (e i) (j x) = j (𝒢.D i x)) ∧ ∀ k ∉ Set.range e, 𝒢'.D k (j x) = 0
end Germ

def RegularSystemValueBound : Prop := ∀ (a X L : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (h : MvPolynomial ι ℤ) (x : ι → K), card ι ≤ 2 ^ (a + 2) → a ≤ L → 2 ≤ X →
  (∀ i, Small2 X (size L) (ρ i)) → Small2 X (size L) h → IsRegularSystemAt T ρ x →
    Sized2 X (L + 900 * (a + 1)) (fun t : T => x t) (aeval x h)

def SizedClosureProperties : Prop := ∀ (a X L s : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Fin s → K) (y : ι → K),
  IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a → (∀ l, Sized2 X L T (y l)) →
    (∀ P, Small2 X (size L) P → Sized2 X (L + endpointCutWeight a 1) T (aeval y P)) ∧ ∀ f, Sized2 X L T f → AlgebraicIndependent ℚ y →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f → Sized2 X (L + endpointCutWeight a 1) y f

def IntegralRelationBound : Prop := ∀ (a X L s : ℕ) (K μ : Type) [Field K] [CharZero K] [Fintype μ] (T : Fin s → K) (y : μ → K)
  (b : K), IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, Sized2 X L T (y m)) → Sized2 X L T b →
  IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → ∃ (P : Polynomial (MvPolynomial μ ℤ)) (N : ℕ), 0 < N ∧
    P.leadingCoeff = C (N : ℤ) ∧ UniformSelection.PolyNorms.SmallUnivariate X (size (L + endpointCutWeight a 3)) P ∧ P.eval₂ (aeval y).toRingHom b = 0

def GermBasicProperties : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.weightedSimplex X L f → 𝒢.weightedSimplex X' L' f) ∧ (2 ≤ X → 𝒢.GridBoundary X L 𝒢.D ∧ ∀ i, 𝒢.weightedSimplex X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a →
    (∀ l, 𝒢.weightedSimplex X L (y l)) → Small2 X (size L) P → 𝒢.weightedSimplex X (L + endpointCutWeight a 1) (aeval y P)) ∧
  (∀ f, 𝒢.Admissible4 a X L 0 → 𝒢.weightedSimplex X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.weightedSimplex X (L + 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.Admissible4 a X L 2 → 𝒢.weightedSimplex X L f → (∀ i, 𝒢.weightedSimplex X L (v (𝒢.T i))) →
    𝒢.weightedSimplex X (L + endpointCutWeight a 2) (v f)) ∧
  ∀ L' J, 𝒢.StronglyAdmissible a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧ ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ →
    (L₁' ≤ L' → 𝒢.StronglyAdmissible a₁ X L₁ L₁' J) ∧ (∀ k, L₁ + endpointCutWeight a₁ k ≤ L' → 𝒢.Admissible4 a₁ X L₁ k) ∧
    ∀ k, L₁ + endpointCutWeight a₁ k < L' → 𝒢.Admissible4 a₁ (X ^ 2 ^ size L₁) L₁ k

def PerturbationStabilityStatement : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ), 𝒢.Admissible4 a X L 2 →
  (∀ (μ ν : Type) [Fintype μ] [Fintype ν] (M : Matrix μ ν 𝒢.K), card ν ≤ a → (∀ i j, 𝒢.weightedSimplex X L (M i j)) →
    (M.map 𝒢.z.val).rank = M.rank) ∧
  (∀ (μ : Type) [Fintype μ] [DecidableEq μ] (M : Matrix μ μ 𝒢.K), card μ ≤ a → (∀ i j, 𝒢.weightedSimplex X L (M i j)) →
    𝒢.weightedSimplex X (L + endpointCutWeight a 2) M.det ∧ (∀ i j, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (M⁻¹ i j)) ∧ M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹) ∧
  ∀ (κ : Type) [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.GridBoundary X L v → card κ ≤ 𝒢.s ∧
    (∀ c : κ → 𝒢.K, (∀ i, 𝒢.weightedSimplex X L ((∑ b, c b • v b) (𝒢.T i))) → ∀ b, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (c b)) ∧
    ∀ (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K), (∀ m i, 𝒢.weightedSimplex X L (A m i)) → (∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.GridBoundary X (L + endpointCutWeight a 2) (Sum.elim v u) ∧ ∀ d : Derivation ℚ 𝒢.K 𝒢.K,
        d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔ ∀ m, ∑ i, A m i * d (𝒢.T i) = 0

def DualFrameNormalization : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (t : κ → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.Admissible4 a X L 3 → 𝒢.NonexceptionalSUnitValuationBound a X L t → 𝒢.GridBoundary X L v →
  logJacobianDet v t ≠ 0 → ∃ P : Matrix κ κ 𝒢.K, let v' := fun i => ∑ b, P i b • v b
    (∀ i b, 𝒢.weightedSimplex X (L + endpointCutWeight a 3) (P i b)) ∧ P.map 𝒢.z.val = (ratioMinorMatrix (𝒢.z.val ∘ t) (𝒢.derivationEvalMatrix v t) id)⁻¹ ∧
    (ratioMinorMatrix (𝒢.z.val ∘ t) (𝒢.derivationEvalMatrix v t) id).det ≠ 0 ∧ 𝒢.GridBoundary X (L + endpointCutWeight a 3) v' ∧
    (∀ i k, v' i (t k) = if i = k then t k else 0) ∧
    (IsLieClosed (Submodule.span 𝒢.K (Set.range v)) → ∀ i k, ⁅v' i, v' k⁆ = 0)

def HasTranscendenceBound : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (β : Type) [Fintype β] (y : β → 𝒢.K),
  (AlgebraicIndependent ℚ y ↔ LinearIndependent 𝒢.K fun b i => 𝒢.D i (y b)) ∧ ∀ (a X L : ℕ) (f : 𝒢.K),
    𝒢.Admissible4 a X L 2 → AlgebraicIndependent ℚ y → (∀ b, 𝒢.weightedSimplex X L (y b)) → 𝒢.weightedSimplex X L f →
    (∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0) → ∃ P : MvPolynomial (Option β) ℤ,
      Small2 X (size (L + endpointCutWeight a 2)) P ∧ aeval (fun o : Option β => o.elim f y) P = 0 ∧
        aeval (fun o : Option β => 𝒢.z.val (o.elim f y)) (pderiv none P) ≠ 0

def IntegralValueAbsBound : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L d : ℕ) (μ : Type) [Fintype μ]
  (y : μ → 𝒢.K) (b : 𝒢.K) (w : AbsoluteValue F ℝ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, 𝒢.weightedSimplex X L (y m)) →
  𝒢.weightedSimplex X L b → IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → (∀ n : ℕ, n ≠ 0 → 1 ≤ w n * n ^ d) →
  (∀ m, w (𝒢.z.val (y m)) ≤ 1) → w (𝒢.z.val b) ≤ X ^ ((d + 1) * size (L + endpointCutWeight a 4))

def GermPointExtension : Prop := ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (a X L : ℕ)
  (π τ : Type) [Fintype π] [Fintype τ] (p : π → 𝒢.K) (U : Finset τ) (ρ : τ → MvPolynomial (π ⊕ τ) ℤ) (ω : τ → F),
  𝒢.s ≤ a → a ≤ L → 2 ≤ X → card π + card τ ≤ 2 ^ a → (∀ k, 𝒢.weightedSimplex X L (p k)) → (∀ i, Small2 X (size L) (ρ i)) →
  IsRegularSystemAt U (fun i => subst (fun k => algebraMap F₀ F (𝒢.z.val (p k))) (ρ i)) ω →
    ∃ (𝒢' : Germ F) (ε : 𝒢.Extension3 𝒢') (c : τ → 𝒢'.K) (e : Fin 𝒢.s ⊕ U ≃ Fin 𝒢'.s),
      (∀ i, 𝒢'.weightedSimplex X (L + endpointCutWeight a 1) (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧ (∀ i, e (.inl i) = ε.e i) ∧
      (∀ i, 𝒢'.T (e (.inr i)) = c i) ∧ ∀ i ∉ U, aeval (Sum.elim (ε.j ∘ p) c) (ρ i) = 0

def RationalExtensionExistence : Prop := ∀ (𝒢 : Germ ℚ) (a X L A : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), 𝒢.s + card τ ≤ a →
  endpointCutWeight a 3 ≤ A → 𝒢.StronglyAdmissible a X L (A ^ (2 * card τ + 2) * L) J →
    ∃ (𝒢' : Germ ℚ) (ε : 𝒢.Extension3 𝒢') (c : τ → 𝒢'.K) (X' L' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' ≤ A ^ (2 * card τ + 1) * L ∧
      𝒢'.s ≤ 𝒢.s + card τ ∧ (∀ i, 𝒢'.weightedSimplex X' L' (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧
      (∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) ∧ 𝒢'.StronglyAdmissible a X' L' (A * L') J

def GermEmbeddingBase : Prop := (∀ (F₀ F : Type) [Field F₀] [Field F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
    (ε : 𝒢.Extension3 𝒢') (X L : ℕ) f, 𝒢.weightedSimplex X L f → 𝒢'.weightedSimplex X L (ε.j f)) ∧
  ∃ 𝒢 : Germ ℚ, 𝒢.s = 0 ∧ ∀ a L L' (J : ℝ), a ≤ L → 0 < L → (2 ^ size L' : ℕ) ≤ J → 𝒢.StronglyAdmissible a 2 L L' J

def TransferCertificate : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < a → 𝒢.StronglyAdmissible a X L (endpointCutWeight a 9 * L) J →
  𝒢.HeightBoundedValues a X L J f → 𝒢.CompleteDerivationFrame X L v u → (∀ i l, v i (f l) = 0) → LinearIndependent ℚ (𝒢.derivationEvalMatrix u f).row →
    ¬ DeterminantDecayBound (𝒢.z.val ∘ f) (emptyRowMatrix ι) (𝒢.derivationEvalMatrix u f) (J / a)

def RegularSystemValueReduction : Prop := FourPointHypotheses.GrowthIterationProperties → (∀ a, FourPointHypotheses.boundedAlgebraicRelation a (FourPointHypotheses.baseGrowth a)^[81]) → RegularSystemValueBound
def SizedClosureReduction : Prop := DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → RegularSystemValueBound → SizedClosureProperties
def GermPropertiesReduction : Prop := LogJacobianBounds.DerivationBasisExtensionality → SizedClosureProperties → GermBasicProperties
def GermMatrixReduction : Prop := GermBasicProperties → PerturbationStabilityStatement
def DualFrameReduction : Prop := GermBasicProperties → PerturbationStabilityStatement → DualFrameNormalization
def TranscendenceBoundOfLift : Prop := DualDerivationsExist → SizedClosureProperties → GermBasicProperties → HasTranscendenceBound
def IntegralRelationReduction : Prop := FourPointHypotheses.GrowthIterationProperties → (∀ a, FourPointHypotheses.divisorHeightBound a (FourPointHypotheses.baseGrowth a)^[81]) → SizedClosureProperties →
  IntegralRelationBound
def IntegralValueBoundReduction : Prop := IntegralRelationBound → IntegralValueAbsBound
def GermPointExtensionReduction : Prop := RegularSystemExtension → DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → RegularSystemValueBound → GermPointExtension
def RationalExtensionReduction : Prop := RegularSystemDerivativeElimination → GermBasicProperties → GermPointExtension → RationalExtensionExistence
def TransferPerDegreeGate : Prop := One.TowerExponentBound → RelativeTangentHeightTransfer → GermBasicProperties → PerturbationStabilityStatement → HasTranscendenceBound → TransferCertificate

end ArithmeticCore.V.AtlasAssembly
