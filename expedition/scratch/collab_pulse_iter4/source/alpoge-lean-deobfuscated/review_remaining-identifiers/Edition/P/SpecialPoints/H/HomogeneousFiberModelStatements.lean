/- Reading edition
Defines polynomial encodings of finite fibers, equivariant families, augmented
coordinates, and the quantitative hypotheses used to construct compatible projective
models.
-/

import P.SpecialPoints.T.ThetaModelWithCountingBounds
import P.SpecialPoints.T.ThetaCoordinateTransferCriteria
import P.SpecialPoints.N.NormalizedThetaReductionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaEval
open PureShimura2 PureShimura2.Datum2 MvPolynomial Filter Topology
open Siegel2 (NonzeroScalarProportional)
open Closure3 (natSmulCancels)
open HasLocalProductExpansion (AutomorphyHypothesis LaurentPoly)

section
variable {κ μ : Type} [Fintype μ] {N : ℕ} (Φ : MvPolynomial (κ ⊕ Option μ) ℂ)
def ev (x : κ → ℂ) (t₀ : ℂ) (t : μ → ℂ) : ℂ := eval (Sum.elim x fun o => o.elim t₀ t) Φ
def pairConsistencyIndicator (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ t₀ t, ev Φ x t₀ t = ∏ q, (t₀ - t ⬝ᵥ u q)
def HasWeightedFiberFactorization (j : ℕ) (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ s : ℂ, s ≠ 0 → pairConsistencyIndicator Φ (s • x) (s ^ j • u)
variable (D : Datum2) (M k : ℕ) (u : Vec2 D.n ℝ → Fin N → μ → ℂ)
def SingleStepContraction (γ : IntGL D.n) (q q' : Fin N) : Prop := ∀ y ∈ D.X, u (act2 γ y) q = D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) y ^ k • u y q'
def TaggedSlotIndex : Prop := (∀ q a, (u · q a) ∈ D.polynomialGrowthFunctions) ∧ ∀ γ ∈ D.level2 M, ∃ e : Equiv.Perm (Fin N), ∀ q, SingleStepContraction D k u γ q (e q)
def ApproximableFamily (Γ : Subgroup (IntGL D.n)) (o : Fin N) : Prop := TaggedSlotIndex D M k u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ Γ ≤ D.level2 M ∧
  (∀ γ ∈ D.level2 M, γ ∈ Γ ↔ SingleStepContraction D k u γ o o) ∧ ∀ q, ∃ γ ∈ D.level2 M, SingleStepContraction D k u γ o q
variable [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) (j : ℕ)
def Corresponds : Prop := (∀ y ∈ D.X, HasWeightedFiberFactorization Φ j (θ y) (u y)) ∧ ∃ C : ℝ, ∀ y ∈ D.X, ‖u y‖ ≤ C * ‖θ y‖ ^ j
end
def augmentedCoords {κ μ : Type} (𝒯 : Finset (Finset κ)) (j : ℕ) (x : κ → ℂ) (v : μ → ℂ) (c : {p : κ // {p} ∈ 𝒯} × (κ ⊕ μ)) : ℂ :=
  c.2.elim (fun i => x c.1 ^ j * x i) fun a => x c.1 * v a
section
variable (D : Datum2) (Γ : Subgroup (IntGL D.n)) (w : ℕ) {ι : Type} [Fintype ι] (Z : Vec2 D.n ℝ → ι → ℂ)
def weightedSimplex : Prop := ∀ i φ, φ ∈ D.polynomialGrowthFunctions → AutomorphyHypothesis D Γ (w * i) φ → ∀ x ∈ D.X, ∃ (e : ℕ) (P Q : MvPolynomial ι ℂ), P.IsHomogeneous (e + i) ∧
  Q.IsHomogeneous e ∧ eval (Z x) Q ≠ 0 ∧ ∀ y ∈ D.X, φ y * eval (Z y) Q = eval (Z y) P
structure BoundedSeparatingProjectiveForms (b : ℕ) : Prop where
  coordForm : ∀ i, D.IsHolomorphicAtIdentity (Z · i) ∧ AutomorphyHypothesis D Γ w (Z · i) ∧ EntrywiseAnalyticAt.Control D w (Z · i)
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, NonzeroScalarProportional (Z x) (Z y) → ∃ γ ∈ Γ, y = act2 γ x
  commutant_bound_of_pow_sub : ∃ S : Set ι, (∀ y ∈ D.X, ∃ p ∈ S, Z y p ≠ 0) ∧ ∀ z : ι → ℂ, (∃ p ∈ S, z p ≠ 0) →
    (∀ i (P : MvPolynomial ι ℂ), P.IsHomogeneous i → (∀ y ∈ D.X, eval (Z y) P = 0) → eval z P = 0) → z ∈ natSmulCancels D.X Z
  complex_invariant_of_bounded_image : coeffBound2 b (· ∈ natSmulCancels D.X Z)
end
def ForAllLatticeBases (P : ∀ (D : Datum2) (_ _ r : ℕ), (Vec2 D.n ℝ → Fin r → ℂ) → Finset (Finset (Fin r)) → Prop) : Prop :=
  ∀ (D : Datum2) M k r θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → LaurentPoly D M θ k → P D M k r θ 𝒯
def Pair {n : ℕ} (L : LieLattice2 n) (J : Fin n → ℝ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r r' : ℕ) (Θ : Fin r' → Frame2 L J → ℂ) (θ : Fin r → Frame2 L J → ℂ) (g : Fin r → Fin r') (ζ : ℂ) (Z : (Fin n → ℝ) → Fin r' → ℂ),
    g.Injective ∧ ProjectiveModel2 L J Θ Λ R ζ ∧ ImportedModel L J θ M R ζ ∧
      ∀ y ∈ hermitianDomain2 L J, cone2 L J Θ {y} = natSmulCancels {y} Z ∧ cone2 L J θ {y} = natSmulCancels {y} fun x => Z x ∘ g

def SeparatingFormsExist : Prop := ForAllLatticeBases fun D M k r _ _ => ∀ Γ ≤ D.level2 M, ∀ b w, ScaleAtLeast65536 b → D.n ≤ b → r ≤ b → k ≤ b → A 1 b ≤ w → ∀ y ∈ D.X,
  ∃ f ∈ D.polynomialGrowthFunctions, AutomorphyHypothesis D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.level2 M, β ∉ Γ → f (act2 β y) = 0
def EquivariantFamilyOfSeparatingForms : Prop := ∀ (D : Datum2) M w d, ∀ Γ ≤ D.level2 M, 3 ∣ M → Γ.relIndex (D.level2 M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, SubdataAndModularForms.coefficientSpace D Γ 1 w (f · i)) → ThetaCoordinateBounds.LinearIndependentCoords D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.polynomialGrowthFunctions, AutomorphyHypothesis D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.level2 M, β ∉ Γ → f (act2 β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.level2 M)) → Fin m → ℂ), ∃ o, ApproximableFamily D M w u Γ o
def AuxiliaryPolynomialExistence4 : Prop := ∀ (D : Datum2) M k (κ μ : Type) [Fintype μ] (θ : _ → κ → ℂ) j N (u : _ → Fin N → μ → ℂ), LaurentPoly D M θ k → TaggedSlotIndex D M (k * j) u →
  ∃ Φ : MvPolynomial (κ ⊕ Option μ) ℂ, Φ.totalDegree ≤ N * (j + 1) ∧ ∀ y ∈ D.X, HasWeightedFiberFactorization Φ j (θ y) (u y)
def existsWeightZeroQuotient : Prop := ∀ (κ μ : Type) [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) x (u : Fin N → μ → ℂ), pairConsistencyIndicator Φ x u →
  (∀ v, (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = u q) ∧ (u.Injective → (∃ t, Function.Injective fun q => t ⬝ᵥ u q) ∧
    ∀ u' : Fin N → μ → ℂ, pairConsistencyIndicator Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e) ∧ ∀ t q,
      ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t = ∏ q' ∈ Finset.univ.erase q, (t ⬝ᵥ u q - t ⬝ᵥ u q') ∧
        ∀ a, ev (pderiv (.inr (some a)) Φ) x (t ⬝ᵥ u q) t = -(u q a * ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t)
def LocalLogApproximationAndSeparation : Prop := ∀ e (κ μ : Type) [Fintype κ] [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) (x : (Fin e → ℂ) → κ → ℂ) w u₀,
  AnalyticAt ℂ x w → pairConsistencyIndicator Φ (x w) u₀ → u₀.Injective → (∀ᶠ v in 𝓝 w, ∃ u : Fin N → μ → ℂ, pairConsistencyIndicator Φ (x v) u) →
    ∃ u : _ → Fin N → μ → ℂ, AnalyticAt ℂ u w ∧ u w = u₀ ∧ ∀ᶠ v in 𝓝 w, pairConsistencyIndicator Φ (x v) (u v)
def CanonicalHeightBoundForInducedHom : Prop := ∀ e (σ I : Type) [Fintype σ] [Finite I] [Nonempty I] (Ω : Set (Fin e → ℂ)) (S : (Fin e → ℂ) → Set (σ → ℂ)), IsOpen Ω →
  Convex ℝ Ω → (∀ w ∈ Ω, ∃ g : I → (Fin e → ℂ) → σ → ℂ, (∀ i, AnalyticAt ℂ (g i) w) ∧ (Function.Injective fun i => g i w) ∧
    ∀ᶠ v in 𝓝 w, S v = Set.range (g · v)) → ∃ g, AnalyticOnNhd ℂ g Ω ∧ ∀ v ∈ Ω, g v ∈ S v
def EquivariantFiberLiftExists : Prop := ∀ (D : Datum2) M k (κ μ : Type) [Fintype κ] [Fintype μ] (θ : _ → κ → ℂ) j N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ),
  (∀ i, D.IsAutomorphicForm M k (θ · i)) → (∀ y ∈ D.X, θ y ≠ 0 ∧ ∃ u : Fin N → μ → ℂ, u.Injective ∧ HasWeightedFiberFactorization Φ j (θ y) u) →
    ∃ u : _ → Fin N → μ → ℂ, TaggedSlotIndex D M (k * j) u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ Corresponds Φ D u θ j
def BoundedRelatedRepresentativeProperty : Prop := ∀ (σ : Type) [Fintype σ] R t (S : (σ → ℂ) → Prop) (E : (σ → ℂ) × (σ → ℂ) → Prop), ScaleAtLeast65536 R → Fintype.card σ ≤ R → t ≤ R →
  coeffBound2 R S → coeffBound2 R E → (∀ a : Fin (t + 1) → σ → ℂ, (∀ i, S (a i)) → ∃ i l, i ≠ l ∧ E (a i, a l)) →
    ∀ a, S a → ∃ a', S a' ∧ hasBoundedCoords ℂ (A 9 R) a' ∧ (E (a, a') ∨ E (a', a))
def BoundedFiberPolynomialExists : Prop := ForAllLatticeBases fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, ScaleAtLeast65536 b → D.n + r + j + N + m ≤ b → congruenceGeneration D M b →
  coeffBound2 b (· ∈ natSmulCancels D.X θ) → ApproximableFamily D M (k * j) u Γ o → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o', productCoeff (A 20 b) Φ ∧ ApproximableFamily D M (k * j) u' Γ o' ∧ Corresponds Φ D u' θ j
def AugmentedCoordinateModelBound : Prop := ForAllLatticeBases fun D M k r θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, 0 < j → ScaleAtLeast65536 b →
  r + j + m ≤ b → coeffBound2 b (· ∈ natSmulCancels D.X θ) → productCoeff b Φ → ApproximableFamily D M (k * j) u Γ o → Corresponds Φ D u θ j →
    BoundedSeparatingProjectiveForms D Γ (k * (j + 1)) (fun y => augmentedCoords 𝒯 j (θ y) (u y o)) (A 1 b)
def GramDeterminantAndGenerationBounds : Prop := ForAllLatticeBases fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → ApproximableFamily D M (k * j) u Γ o →
  weightedSimplex D Γ (k * (j + 1)) fun y => augmentedCoords 𝒯 j (θ y) (u y o)
def ProjectiveModelOfCoordinates : Prop := ∀ b, ScaleAtLeast65536 b → ∃ ζ, ∀ (D : Datum2), ∀ Γ ≤ D.level2 1, ∀ w (ι : Type) [Fintype ι] (Z : _ → ι → ℂ) r (e : Fin r ≃ ι), 0 < w →
  w + r ≤ b → BoundedSeparatingProjectiveForms D Γ w Z b → weightedSimplex D Γ w Z → ∃ Θ : Fin r → Frame2 D.L D.y₀ → ℂ, ProjectiveModel2 D.L D.y₀ Θ Γ (A 20 b) ζ ∧
    ∀ y ∈ D.X, cone2 D.L D.y₀ Θ {y} = natSmulCancels {y} fun x => Z x ∘ e
def EquationHeightBound : Prop := ∀ n (L : LieLattice2 n) J r (θ : Fin r → Frame2 L J → ℂ) Λ R ζ Γ V, ProjectiveModel2 L J θ Λ R ζ → Λ ≤ Γ → Closed2 L J Γ V →
  ∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree2 D K ∧ ζ ∈ K ∧ CutOutOverField2 L J θ K δ V
def BoundedModelPairsExist : Prop := everyAtom fun L J M s => ∀ Γ, Index2 L J Γ s → Pair L J (Γ ⊓ level2 L J M) M (ackermannBound2 s)
def ModelPairConstruction : Prop := SeparatingFormsExist → EquivariantFamilyOfSeparatingForms → BoundedFiberPolynomialExists → AugmentedCoordinateModelBound → GramDeterminantAndGenerationBounds → ProjectiveModelOfCoordinates → ∀ F, ReductionInputs F → ThetaCoordinateBounds.BoundedFormProperty F → BoundedModelPairsExist
def ThetaTorsionAndClosedSubgroupBounds : Prop := EquationHeightBound → BoundedModelPairsExist → OrderedLevels → existsModelWithBounds

end PureShimuraBounds2.ThetaEval
