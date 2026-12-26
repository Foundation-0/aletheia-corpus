/- Reading edition
Combines place volume limits, limit inequalities, field extension monotonicity and rank
reduction to prove that the volume excess of coordinate derivations is bounded, giving the
coordinate row transform bound from the listed hypotheses.
-/

module
public import P.Vojta.P.PrimeSelectionArithmeticFoundationsPart2
public import P.Vojta.D.DeterminantVolumeAndDerivationAlgebra

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.stages2
open Module StatementData Filter ArithmeticCore.V.AbcCriteria.Assumptions2

def admissiblePlaceMatrix {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.admissibleTermAssignment i w f then 𝒮.𝔸.val i (m f a) else 0

def stageFactor (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime := ⟨q.2⟩; Rat.AbsoluteValue.padic q

def logDerivFamily {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)

def GridBoundary {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def placeVolumeSum {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (v : κ → Derivation ℚ X.K X.K) (i : ℕ) : ℝ := ∑ᶠ w, Real.log (determinantValue (stageFactor w) (admissiblePlaceMatrix X Φ (logDerivFamily X v) i w))

def bound (𝒮 : ProductCompatibility) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp (-μ * 𝒮.J i)) fun _ => 1

def HasSmallRowCombination {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) :
    Prop := ∃ θ : Fin r → 𝒮.𝔸.L, θ ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
  (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k) ∧ placeNorm w (c k) ≤ bound 𝒮 μ i w) ∧ logJacobianDet v f ≠ 0 ∧
    ∀ a, 𝒮.𝔸.val i (θ a) = ∑ k, c k * 𝒮.𝔸.val i (X.logDerivVector v (f k) a)

def SmallCombinationOrRowTransform : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.RepresentsWithOpposite Φ → X.IndependentVerticalDerivations v → ∀ ε > (0 : ℝ), HasSmallRowCombination X Φ v μ ∨ X.HasBoundedRowTransform Φ v (μ + ε)

def RankReductionOfSmallCombination : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.RepresentsWithOpposite Φ → X.InvolutiveVerticalDerivations v → HasSmallRowCombination X Φ v μ →
    ∃ (X' : ScaledEmbedding 𝒮) (Φ' : Finset X'.K) (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ X'.RepresentsWithOpposite Φ' ∧ X'.InvolutiveVerticalDerivations v' ∧ X.symmetricTowerExcess Φ v + min μ (r * μ) ≤ X'.symmetricTowerExcess Φ' v'

def ProductFormulaProperties : Prop := (∀ w x, stageFactor w x = placeNorm w x) ∧ (∀ q, IsNonarchimedean (stageFactor (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (placeNorm w x)).Finite ∧ ∑ᶠ w, Real.log (placeNorm w x) = 0 ∧
    ∑ᶠ w, |Real.log (placeNorm w x)| ≤ 2 * ht x

def VolumeLimitIdentification : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) (κ : Type) [Fintype κ] [DecidableEq κ]
  (u : κ → Derivation ℚ X.K X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.RepresentsWithOpposite Φ → GridBoundary X u → X.IndependentVerticalDerivations v →
  Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v) →
    (∀ᶠ i in 𝒮.U, (∀ w, 0 < determinantValue (stageFactor w) (admissiblePlaceMatrix X Φ (logDerivFamily X u) i w)) ∧
      (Function.support fun w => Real.log (determinantValue (stageFactor w) (admissiblePlaceMatrix X Φ (logDerivFamily X u) i w))).Finite) ∧
    Tendsto (fun i => placeVolumeSum X Φ u i / 𝒮.J i) 𝒮.U (nhds (X.volume3 Φ (X.logDerivVector v)))

def LimitInequalityTransfer : Prop := ∀ (𝒮 : ProductCompatibility) (a a' : ℕ → Option Nat.Primes → ℝ) (x x' μ N : ℝ) (n : ℕ) (y : 𝒮.𝔸.L), y ≠ 0 →
  (∀ᶠ i in 𝒮.U, (Function.support fun w => Real.log (a i w)).Finite ∧
    (Function.support fun w => Real.log (a' i w)).Finite ∧ ∀ w, 0 < a i w ∧ 0 < a' i w ∧
      placeNorm w (𝒮.𝔸.val i y) * a i w ≤ archimedeanFactor2 (stageFactor w) N * bound 𝒮 μ i w ^ n * a' i w) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) 𝒮.U (nhds x) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i) 𝒮.U (nhds x') → x + n * μ ≤ x'

structure DerivationExtensionCompatible {𝒮 : ProductCompatibility} (X X' : ScaledEmbedding 𝒮) (j : X.K →+* X'.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (W : Submodule X'.K (Derivation ℚ X'.K X'.K)) : Prop where
  comp : ∀ x, X'.ι (j x) = X.ι x
  mem_iff : ∀ u, u ∈ W ↔ (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (j x) = ∑ a, c a * j (v a x)

def RationalExtensionExistence : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (τ : Type) [Fintype τ] (y : τ → 𝒮.𝔸.L),
  ∃ (X' : ScaledEmbedding 𝒮) (j : X.K →+* X'.K) (g : τ → X'.K), (∀ x, X'.ι (j x) = X.ι x) ∧ (∀ t, X'.ι (g t) = y t) ∧
    ∀ u : Derivation ℚ X'.K X'.K, (∀ x, u (j x) = 0) → (∀ t, u (g t) = 0) → u = 0

def DerivationFrameExtension : Prop := ∀ (𝒮 : ProductCompatibility) (X X' : ScaledEmbedding 𝒮) (j : X.K →+* X'.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K), (∀ x, X'.ι (j x) = X.ι x) → X.IndependentVerticalDerivations v → ∃ W, DerivationExtensionCompatible X X' j v W ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ W, ∀ x, u (j x) = ∑ a, c a * j (v a x)) ∧ (X.InvolutiveVerticalDerivations v → IsLieClosed W)

def VolumeExcessExtensionMonotone : Prop := ∀ (𝒮 : ProductCompatibility) (X X' : ScaledEmbedding 𝒮) (j : X.K →+* X'.K) (Φ : Finset X.K) (Φ' : Finset X'.K)
  (r r' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K), X.RepresentsWithOpposite Φ → X'.RepresentsWithOpposite Φ' →
  (∀ f ∈ Φ, j f ∈ Φ') → X.IndependentVerticalDerivations v → X'.IndependentVerticalDerivations v' → DerivationExtensionCompatible X X' j v (Submodule.span X'.K (Set.range v')) →
    X.symmetricTowerExcess Φ v ≤ X'.symmetricTowerExcess Φ' v'

def ContactApproximationTransfer : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) (n r c r' : ℕ) (f₀ g₀ : Fin n → X.K)
  (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (v : Fin r' → Derivation ℚ X.K X.K) (t : 𝒮.𝔸.L) (μ : ℝ)
  (𝒯 : Finset ((Fin n → X.K) × (Fin n → X.K))), X.RepresentsWithOpposite Φ → GridBoundary X b → X.IndependentVerticalDerivations v → t ≠ 0 →
  Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) → IsLieClosed (Submodule.span X.K (Set.range b)) →
  (∀ x, logDerivPairing f₀ g₀ (b (.inl x)) = 0) → logDerivPairing f₀ g₀ (b (.inr ())) ≠ 0 →
  (∀ a x, logDerivPairing f₀ g₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => logDerivPairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ p ∈ 𝒯, (∀ x, logDerivPairing p.1 p.2 (b x) = logDerivPairing f₀ g₀ (b x)) ∧ ∀ k l,
    (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ) ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ)) →
  (∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ ∧ X.admissibleTermAssignment i w (p.1 k) ∧
    placeNorm w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ bound 𝒮 μ i w) →
  2 * X.volume3 Φ (X.logDerivVector fun a => b (.inl (.inl a))) + (c + 2) * μ ≤ 2 * X.volume3 Φ (X.logDerivVector v)

def VolumeLimitStep : Prop := PlaceResidueProperties → ProductFormulaProperties → DerivationBasisExpansion → VolumeLimitIdentification
def LimitInequalityStep : Prop := PlaceResidueProperties → ProductFormulaProperties → LimitInequalityTransfer
def RationalExtensionReduction : Prop := ScaledEmbeddingsExist → RationalExtensionExistence
def DerivationFrameExtensionReduction : Prop := DualDerivationsExist → DerivationBasisExpansion → DerivationFrameExtension
def ExtensionMonotoneStep : Prop := PlaceResidueProperties → ScaledEmbeddingsExist → DerivationBasisExpansion → DerivationFrameExtension → VolumeLimitIdentification → LimitInequalityTransfer →
  ColumnChangeVolumeComparison → VolumeExcessExtensionMonotone
def ContactApproximationReduction : Prop := PlaceResidueProperties → ProductFormulaProperties → VolumeLimitIdentification → LimitInequalityTransfer → RowCombinationVolumeBound → BilinearCombinationVolumeBound →
  DerivationIndependence → ContactApproximationTransfer
def SubsetBoundFromExtension : Prop := VolumeExcessExtensionMonotone → TowerExcessComparison
def SmallCombinationOrRowTransformReduction : Prop := PlaceResidueProperties → DegreeEstimates → ProductFormulaProperties → VolumeLimitIdentification → PadicMatrixStatement → SmallCombinationOrRowTransform
def RankReductionStep : Prop := PlaceResidueProperties → RationalExtensionExistence → DerivationFrameExtension → DerivationRankStatement → VolumeExcessExtensionMonotone →
  ContactApproximationTransfer → RankReductionOfSmallCombination
def CoordinateRowBoundStep : Prop :=
  ScaledEmbeddingsExist → SmallCombinationOrRowTransform → TowerExcessComparison → RankReductionOfSmallCombination → FirstIntegralCriterion → FirstIntegralHeightBound → CoordinateRowTransformBound

theorem row_transform_of_local (values : PlaceResidueProperties) (hDegreeEstimates : DegreeEstimates) (expansion : DerivationBasisExpansion) (dual : DualDerivationsExist)
    (reduction9 : ScaledEmbeddingsExist) (preliminary_hypotheses : FirstIntegralCriterion) (space : FirstIntegralHeightBound) (slot_optional_label_card_le : ProductFormulaProperties) (pivot : PivotNormalization)
    (bounds2 : VolumeLemmasFromPivot) (transfer : seminormTransference) (lattice : PrimeMatrixEstimate) (short : PadicImplication)
    (bracket : DerivationIndependence) (jacobianMatrix : DerivationImplication) (limit : VolumeLimitStep) (sum : LimitInequalityStep)
    (adjoin : RationalExtensionReduction) (places : DerivationFrameExtensionReduction) (symmetricTowerExcess : ExtensionMonotoneStep) (auxiliary_structure_of_components : ContactApproximationReduction)
    (mono : SubsetBoundFromExtension) (dichotomy : SmallCombinationOrRowTransformReduction) (step : RankReductionStep) (free : CoordinateRowBoundStep) : CoordinateRowTransformBound :=
  let limitValue := limit values slot_optional_label_card_le expansion
  let expansionSum := symmetricTowerExcess values reduction9 expansion (places dual expansion) limitValue (sum values slot_optional_label_card_le) (bounds2 pivot).2.2
  free reduction9 (dichotomy values hDegreeEstimates slot_optional_label_card_le limitValue (short transfer lattice)) (mono expansionSum)
    (step values (adjoin reduction9) (places dual expansion) (jacobianMatrix bracket) expansionSum
      (auxiliary_structure_of_components values slot_optional_label_card_le limitValue (sum values slot_optional_label_card_le) (bounds2 pivot).1 (bounds2 pivot).2.1 bracket)) preliminary_hypotheses space

end ArithmeticCore.V.AbcCriteria.stages2
