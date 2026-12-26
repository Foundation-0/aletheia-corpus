/- Reading edition
Formulates coordinate selection, tangent translation, transfer of specialized polynomial
relations and the numerical bounds needed to combine these steps.
-/

module
public import P.Vojta.G.GermSizeAndExtensionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial Matrix Height ArithmeticCore.V.AbcCriteria
open ArithmeticCore.UniformSelection.PolyNorms (Small2)
open Fintype (card)

def GermDerivationEvaluation : Prop := GermBasicProperties → PerturbationStabilityStatement → HasTranscendenceBound → ∀ (𝒢 : Germ ℚ) (a X L : ℕ)
  (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β] (f : ι → 𝒢.K)
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.Admissible4 a X L 2 →
  𝒢.NonexceptionalSUnitValuationBound a X L f → 𝒢.CompleteDerivationFrame X L v u → (∀ i l, v i (f l) = 0) →
  LinearIndependent ℚ (𝒢.derivationEvalMatrix u f).row →
    ∃ (I : β → ι) (P : ι → MvPolynomial (Option β) ℤ), Function.Injective I ∧
      (Matrix.of fun b c => 𝒢.derivationEvalMatrix u f b (I c)).det ≠ 0 ∧ AlgebraicIndependent ℚ (f ∘ I) ∧
      ∀ l, Small2 X (size (L + endpointCutWeight a 2)) (P l) ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) (P l) = 0 ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
          (pderiv none (P l)) ≠ 0 ∧
        ∀ b, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv none (P l)) * 𝒢.derivationEvalMatrix u f b l +
          ∑ c, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv (some c) (P l)) * 𝒢.derivationEvalMatrix u f b (I c) = 0

def FiniteTypeTangentTranslationBound : Prop := ∀ K k g κ m T : ℕ, One.IsHeightBoundData K k g κ m T →
  ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (X : ℕ)
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (V : Matrix σ (σ ⊕ ν) ℚ) (J : ℝ),
  0 < card σ → 0 < card ν → card σ + card ν ≤ K → 2 ≤ X →
  (∀ i, Small2 X g (ρ i) ∧ aeval x (ρ i) = 0) → aeval x (ArithmeticCore.V.FourPointHypotheses.jacobian5 ρ) ≠ 0 →
  (∀ l, x l ≠ 0) → (∀ a b, V a (.inl b) = if a = b then 1 else 0) →
  (∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0) → (T : ℝ) * Real.log X ≤ J →
  ∑ l, logHeight₁ (x l) ≤ K * J → One.HasHeightGap x V (J / k) →
    ArithmeticCore.UniformSelection.Core.IsTranslationBound κ m J (x ∘ Sum.inl)

def ImplicitSystemReduction : Prop := One.TowerExponentBound → RelativeTangentHeightTransfer → FiniteTypeTangentTranslationBound → ∀ (a X L m : ℕ) (J : ℝ)
  (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β] (x : ι → ℚ) (U : Matrix β ι ℚ) (I : β → ι)
  (P : ι → MvPolynomial (Option β) ℤ), 0 < a → a ≤ 2 ^ L → card ι ≤ a → 2 ≤ X → 0 ≤ J →
  (∀ l, x l ≠ 0) → ∑ l, logHeight₁ (x l) ≤ a * J → Function.Injective I →
  (Matrix.of fun b c => U b (I c)).det ≠ 0 →
  (∀ l, Small2 X (size L) (P l) ∧ aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (P l) = 0 ∧
    aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0 ∧
    ∀ b, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) * U b l +
      ∑ c, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv (some c) (P l)) * U b (I c) =
        0) →
  (((m + 2) ^ 2 ^ 2 ^ One.towerExponent (2 * a + 1) a L : ℕ) : ℝ) * Real.log X ≤ J →
  DeterminantDecayBound x (emptyRowMatrix ι) U (J / a) → ArithmeticCore.UniformSelection.Core.IsTranslationBound (size (One.towerExponent (2 * a + 1) a L)) m J (x ∘ I)

def ResidueRelationStatement : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (g : 𝒢.K),
  g ∈ 𝒢.z.A → g ≠ 0 → 𝒢.z.val g = 0 → Sized2 X L 𝒢.T g →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ p.totalDegree ≤ size L ∧
      (∀ e, (p.coeff e).natAbs ≤ X ^ size L) ∧ aeval (𝒢.z.val ∘ 𝒢.T) p = 0

def SpecializedRelationTransfer2 : Prop := GermBasicProperties → ResidueRelationStatement → ∀ (𝒢 : Germ ℚ) (a X L n L' m : ℕ)
  (J : ℝ) (β : Type) [Fintype β] (y : β → 𝒢.K) (H : MvPolynomial β ℤ), 𝒢.s ≤ a → card β ≤ a →
  a ≤ L → L ≤ n → n + endpointCutWeight a 1 ≤ L' → 2 ≤ X → (∀ b, 𝒢.weightedSimplex X L (y b)) →
  AlgebraicIndependent ℚ y → H ≠ 0 → ArithmeticCore.SmallHeight (size n) (2 * (m + 1) * size (n + endpointCutWeight a 1)) J H →
  aeval (𝒢.z.val ∘ y) H = 0 →
  ((m * size (n + endpointCutWeight a 1) : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2 →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ ArithmeticCore.SmallHeight (size L') m J p ∧
      aeval (𝒢.z.val ∘ 𝒢.T) p = 0

def RelationTransferParameterBounds : Prop := ∀ (a L m X : ℕ) (J : ℝ), 0 < a → a ≤ L → 2 ≤ X →
  (((m + 2) ^ size (endpointCutWeight a 9 * L) : ℕ) : ℝ) * Real.log X ≤ J →
  One.towerExponent (2 * a + 1) a (L + endpointCutWeight a 2) + endpointCutWeight a 1 ≤ endpointCutWeight a 9 * L ∧
  L + endpointCutWeight a 2 ≤ One.towerExponent (2 * a + 1) a (L + endpointCutWeight a 2) ∧ a ≤ 2 ^ (L + endpointCutWeight a 2) ∧
  (((2 * (m + 1) * size (One.towerExponent (2 * a + 1) a (L + endpointCutWeight a 2) + endpointCutWeight a 1) + 2) ^
    2 ^ 2 ^ One.towerExponent (2 * a + 1) a (L + endpointCutWeight a 2) : ℕ) : ℝ) * Real.log X ≤ J ∧
  ((m * size (One.towerExponent (2 * a + 1) a (L + endpointCutWeight a 2) + endpointCutWeight a 1) : ℕ) : ℝ) *
    (Real.log X + a * 2 ^ (One.towerExponent (2 * a + 1) a (L + endpointCutWeight a 2) + 1)) ≤ J / 2

end ArithmeticCore.V.AtlasAssembly
