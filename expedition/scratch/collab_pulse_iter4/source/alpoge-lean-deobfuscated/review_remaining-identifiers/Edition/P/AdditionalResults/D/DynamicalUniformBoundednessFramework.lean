/- Reading edition
Defines canonical heights and a chain of propositional steps on homogeneous maps, such as
height comparison, base change, descent and counting, packaged so that their implications
assemble the final count bound.
-/

import P.AdditionalResults.C.CanonicalHeightsOfBinaryMaps
import P.AdditionalResults.T.TorsionProofIngredientAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Height Module Filter Topology
open scoped Classical

section Defs
variable {K : Type} [Field K] {de : ℕ}

def projRatio (v : Fin 2 → K) : Option K := if v 1 = 0 then none else some (v 0 / v 1)

def evalProjective (f : HomogeneousMap2 K de) (x : Option K) : Option K := projRatio (f.act2 (projCoords x))

def dehomogenize3 (F : MvPolynomial (Fin 2) K) : K[X] := MvPolynomial.aeval ![X, 1] F

variable [NumberField K]

def hWitness (f : HomogeneousMap2 K de) (v : Fin 2 → K) : ℝ :=
  limUnder atTop fun n : ℕ => logHeight (f.act2^[n] v) / (de : ℝ) ^ n

def budget (f : HomogeneousMap2 K de) : ℝ := finrank ℚ K + coeffLogHeight de ![f.F, f.G]

theorem canonicalHeight_eq_limit (f : HomogeneousMap2 K de) (x : Option K) : canonicalHeight4 f x = hWitness f (projCoords x) := rfl

end Defs

def HomogeneousMapProperties : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : HomogeneousMap2 K de),
  (dehomogenize3 f.F).natDegree ≤ de ∧ (dehomogenize3 f.G).natDegree ≤ de ∧ IsCoprime (dehomogenize3 f.F) (dehomogenize3 f.G) ∧
  ((dehomogenize3 f.F).coeff de ≠ 0 ∨ (dehomogenize3 f.G).coeff de ≠ 0) ∧
  (∀ k : Fin (de + 1), coefficientVector de ![f.F, f.G] (0, k) = (dehomogenize3 f.F).coeff k ∧
    coefficientVector de ![f.F, f.G] (1, k) = (dehomogenize3 f.G).coeff k) ∧
  (∀ v i, f.act2 v i = ∑ k : Fin (de + 1), coefficientVector de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) ∧
  (∀ x, f.act2 ![x, 1] = ![(dehomogenize3 f.F).eval x, (dehomogenize3 f.G).eval x]) ∧
  (∀ v, v ≠ 0 → f.act2 v ≠ 0) ∧ ∀ (c : K) v, f.act2 (c • v) = c ^ de • f.act2 v

def LogHeightEmbeddingScaling : Prop := ∀ (K L ι : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Fintype ι] (s : K →+* L)
  (x : ι → K), finrank ℚ K * logHeight (fun i => s (x i)) = finrank ℚ L * logHeight x

def LogHeightImageErrorBound : Prop := ∀ de, 1 ≤ de → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (v : Fin 2 → K),
  v ≠ 0 → |logHeight (f.act2 v) - de * logHeight v| ≤ C * budget f

def CanonicalHeightProperties : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.act2^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (hWitness f v)) ∧
    0 ≤ hWitness f v ∧ |hWitness f v - logHeight v| ≤ C * budget f ∧ hWitness f (f.act2 v) = de * hWitness f v ∧
    (∀ c : K, c ≠ 0 → hWitness f (c • v) = hWitness f v) ∧ hWitness f (projCoords (projRatio v)) = hWitness f v

def ConjugationPreservesSizeAndHeight : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (u : GL (Fin 2) K),
  ∃ g : HomogeneousMap2 K de, budget g = finrank ℚ K + coeffLogHeight de (conjugateMap2 u f.F f.G) ∧ size g = size f ∧
    ∀ v, g.act2 (u.1.mulVec v) = u.1.mulVec (f.act2 v) ∧ (v ≠ 0 → hWitness g (u.1.mulVec v) = hWitness f v)

def HomogeneousMapIterateExists : Prop := ∀ (K : Type) [Field K] (de n : ℕ) (f : HomogeneousMap2 K de),
  ∃ g : HomogeneousMap2 K (de ^ n), ∀ v, g.act2 v = f.act2^[n] v

def SmallGraphHeightGivesEvaluationBasis : Prop := ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (g : HomogeneousMap2 L n) (U : ℝ) (A : Set L), 1 ≤ n →
  (∀ x ∈ A, logHeight₁ x + logHeight (g.act2 ![x, 1]) ≤ 2 * U) → HasSmallEvaluationBasis U n A

def IsScalarBaseChange {K L : Type} [Field K] [Field L] {de : ℕ} (s : K →+* L) (f : HomogeneousMap2 K de) (g : HomogeneousMap2 L de) : Prop :=
  ∃ c : L, c ≠ 0 ∧ g.F = MvPolynomial.C c * f.F.map s ∧ g.G = MvPolynomial.C c * f.G.map s

def baseChangeExists : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (de : ℕ)
  (f : HomogeneousMap2 K de), ∃ g : HomogeneousMap2 L de, IsScalarBaseChange s f g

def baseChangeCompat2 : Prop := ∀ de, 2 ≤ de → ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L)
  (f : HomogeneousMap2 K de) (g : HomogeneousMap2 L de), IsScalarBaseChange s f g →
    finrank ℚ K * budget g = finrank ℚ L * budget f ∧ finrank ℚ K * size g ≤ finrank ℚ L * size f ∧
    ∀ v : Fin 2 → K, v ≠ 0 → finrank ℚ K * hWitness g (fun i => s (v i)) = finrank ℚ L * hWitness f v ∧
      ∀ n, ∃ c : L, c ≠ 0 ∧ g.act2^[n] (fun i => s (v i)) = c • fun i => s (f.act2^[n] v i)

def SmallHeightBasisAndInterpolation (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (U : ℝ),
  C * budget f ≤ U * finrank ℚ K →
  (∀ i : ℕ, 1 ≤ i → HasSmallEvaluationBasis (U * finrank ℚ K) (de ^ i) {x : K | (de ^ i : ℕ) * hWitness f ![x, 1] ≤ U * finrank ℚ K}) ∧
  ∀ (P : InterpolationParams) (i₀ i₁ J : ℕ) (X : Finset K), P.s₀ = de ^ i₀ → P.s₁ = de ^ i₁ → P.E = de ^ J →
    (∀ x ∈ X, f.act2^[J] ![x, 1] 1 ≠ 0 ∧ P.E * P.s₀ * hWitness f ![x, 1] ≤ U * finrank ℚ K) →
    ∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : HeightApproximation L P (U * finrank ℚ L),
      A.Fits s X fun x => f.act2^[J] ![x, 1] 0 / f.act2^[J] ![x, 1] 1

def UniformSmallHeightBasisAndInterpolation : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ SmallHeightBasisAndInterpolation de C

def fieldOfDefinitionDescent : Prop := ∀ (K' K : Type) [Field K'] [NumberField K'] [Field K] [NumberField K] (s : K' →+* K) (de : ℕ)
  (g : HomogeneousMap2 K de) (T : Finset (Option K')), 2 * de < T.card →
  (∀ x ∈ T, ∃ y : Option K', evalProjective g (x.map s) = y.map s) → ∃ f : HomogeneousMap2 K' de, IsScalarBaseChange s f g

def fibreCardLeDegree : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : HomogeneousMap2 K de) (y : Option K) (T : Finset (Option K)), 1 ≤ de →
  (∀ x ∈ T, evalProjective f x = y) → T.card ≤ de

def BilinearRelationGivesEqualizer : Prop := ∀ (K L : Type) [Field K] [Field L] (σ σ' : K →+* L) (a b c e : L) (X : Finset K), 3 ≤ X.card →
  ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) → (∀ x ∈ X, a * σ x * σ' x + b * σ x + c * σ' x + e = 0) →
  ∃ u : GL (Fin 2) K, ∀ x ∈ X, ∀ t, projRatio (u.1.mulVec ![x, 1]) = some t → σ t = σ' t

def PowerParameterExistence : Prop := ∀ W : ℕ, 1024 ≤ W → ∃ P : InterpolationParams, P.D = W ^ 2 ∧ P.Q = W ^ 5 ∧ P.s₀ = W ^ 9 ∧ P.s₁ = W ^ 247 ∧
  P.E = W ^ 413 ∧ P.p₀ = W ^ 513 ∧ 2 * P.m * P.N ≤ W ^ 670

def noSpreadCountBound : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → SmallHeightBasisAndInterpolation de C → SizeBoundOfManySmallPoints de → ∃ c₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (T : Finset (Option K)) (i W : ℕ), W = de ^ i →
    c₀ * finrank ℚ K ≤ W → budget f ≤ 2 * size f → (∀ x ∈ T, canonicalHeight4 f x ≤ size f / W ^ 1000) →
    (∀ σ σ' : K →+* AlgNumbers, σ ≠ σ' → ¬ AdelicallyClose σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) → T.card ≤ W ^ 1041

def SmallHeightDescent : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → SmallHeightBasisAndInterpolation de C →
  ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (T : Finset (Option K)) (i W : ℕ) (σ σ' : K →+* AlgNumbers),
    W = de ^ i → 1024 * finrank ℚ K ≤ W → budget f ≤ 2 * size f → (∀ x ∈ T, canonicalHeight4 f x ≤ size f / W ^ 1000) →
    σ ≠ σ' → AdelicallyClose σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5) →
    T.card ≤ W ^ 673 ∨ ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : HomogeneousMap2 K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T.card ≤ T'.card + W ^ 672 ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T, canonicalHeight4 f x ≤ η * size f) → ∀ x ∈ T', canonicalHeight4 f' x ≤ η * size f'

def normalizedRepresentative : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (T : Finset (Option K)),
  (finrank ℚ K : ℝ) ≤ size f ∧ ∃ (g : HomogeneousMap2 K de) (T' : Finset (Option K)), size g = size f ∧ budget g ≤ 2 * size g ∧
    T'.card = T.card ∧ ∀ x' ∈ T', ∃ x ∈ T, canonicalHeight4 g x' = canonicalHeight4 f x

structure ReductionChain3 : Prop where
  m0 : HomogeneousMapProperties
  m1 : LogHeightEmbeddingScaling
  hStepBound27 : exists_small_height_kernel_vector → HomogeneousMapProperties → LogHeightImageErrorBound
  hBound2_2 : HomogeneousMapProperties → LogHeightImageErrorBound → CanonicalHeightProperties
  commutatorBound2 : HomogeneousMapProperties → CanonicalHeightProperties → ConjugationPreservesSizeAndHeight
  keyEst : HomogeneousMapIterateExists
  localBound7 : HomogeneousMapProperties → SmallGraphHeightGivesEvaluationBasis
  hExpansion13 : baseChangeExists
  hProductBound13 : HomogeneousMapProperties → LogHeightEmbeddingScaling → CanonicalHeightProperties → baseChangeCompat2
  approxScheme : HomogeneousMapProperties → CanonicalHeightProperties → HomogeneousMapIterateExists → SmallGraphHeightGivesEvaluationBasis → baseChangeExists → baseChangeCompat2 → UniformSmallHeightBasisAndInterpolation
  fieldDescent : HomogeneousMapProperties → fieldOfDefinitionDescent
  fibreCard : HomogeneousMapProperties → fibreCardLeDegree
  f1 : BilinearRelationGivesEqualizer
  f2 : PowerParameterExistence
  uniform_bound_of_discr_estimates : hRateLe → SmallEvaluationBasisCardBound → normalizedRepresentative → noSpreadCountBound
  height_bound_reduction : SpreadGainImpliesEmbeddingRelation → HomogeneousMapProperties → CanonicalHeightProperties → ConjugationPreservesSizeAndHeight → HomogeneousMapIterateExists → baseChangeCompat2 → fieldOfDefinitionDescent → fibreCardLeDegree → BilinearRelationGivesEqualizer → PowerParameterExistence → normalizedRepresentative → SmallHeightDescent
  normalized_representative_exists : CanonicalHeightProperties → ConjugationPreservesSizeAndHeight → normalizedRepresentative
  hCombined3 : UniformSmallHeightBasisAndInterpolation → noSpreadCountBound → SmallHeightDescent → normalizedRepresentative → ∀ de, UniformSmallHeightPointBound de

theorem uniform_small_height_point_bound (h : ProofIngredients) (t : ReductionChain3) (de : ℕ) : UniformSmallHeightPointBound de := by
  obtain ⟨hBase, hNext, key⟩ := h.main_results_of_ingredients
  have hBound2_2 := t.hBound2_2 t.m0 (t.hStepBound27 h.slotLabels t.m0)
  have commutatorBound2 := t.commutatorBound2 t.m0 hBound2_2
  have hStepApp := t.hProductBound13 t.m0 t.m1 hBound2_2
  have c := t.normalized_representative_exists hBound2_2 commutatorBound2
  exact t.hCombined3 (t.approxScheme t.m0 hBound2_2 t.keyEst (t.localBound7 t.m0) t.hExpansion13 hStepApp) (t.uniform_bound_of_discr_estimates hBase hNext c)
    (t.height_bound_reduction key t.m0 hBound2_2 commutatorBound2 t.keyEst hStepApp (t.fieldDescent t.m0) (t.fibreCard t.m0) t.f1 t.f2 c) c de

end TwoEmbeddingInterpolation.Resultant3
