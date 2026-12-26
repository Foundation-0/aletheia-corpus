/- Reading edition
Defines band-supported profiles, weighted stacks, profile truncations, and approximation
structures recording rationality, valuation dominance, upper comparisons, and asymptotic
monotonicity.
-/

module

public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.M.ModulusChangeStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.Filter ZetaTheory.GradedFlag

open Classical

def weightedBandProfile (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : WeightSystem := fun j k =>
  if j < g k then ((5 * r + (r - (l + j)) - (l + j + 1 - g k) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0) else 0

def auxiliaryBandProfile (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : WeightSystem := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then ((r - (i + j) : ℕ) : ℝ≥0) / (5 * r : ℝ≥0)
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

variable (w : ZeroEstimates.Setup2)

def HasBandSupport {σ₀ : Type} (η : ℝ) (m : ℕ) (g : σ₀ → ℤ → ℕ) : Prop :=
  (∀ α k, g α k ≤ m) ∧ ∀ α k, g α k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

structure BandExpansionData (sc : InfiniteDepthScaling) (h η : ℝ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (g : σ₀ → ℤ → ℕ)
    (q : ℕ) [NeZero q] (D R o ε lo U δ : ℝ) where
  st : HasLocalProductExpansion w sc h η (fun α => WeightSystem.indicatorBelow (g α)) (fun _ : σ₀ => q) D R o ε
  abv : PrimePowerApproximation.UniformStackApproximation sc (fun α => (WeightSystem.indicatorBelow (g α)).toBoundedStep h η) st.y lo U δ

variable {w}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def stageBoxEquiv (σ : Type) (r q : ℕ) :
    (∀ _ : σ × Fin (r + 1), ZMod q) ≃ (∀ _ : Fin (r + 1), ∀ _ : σ, ZMod q) where
  toFun X l a := X (a, l)
  invFun Y α := Y α.2 α.1
  left_inv _ := rfl
  right_inv _ := rfl

def descendingWeightedStack (r : ℕ) {q : ℕ} [NeZero q] (y : StructuralData w (Box fun _ : σ => q)) :
    StructuralData w (Box fun _ : σ × Fin (r + 1) => q) :=
  comap2 (stageBoxEquiv σ r q) (TransferCertificate.uniform_fibers_equiv _)
    (StructuralData.stack fun l : Fin (r + 1) => StructuralData.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) y)

def normalizedBandFamily (r : ℕ) {q : ℕ} [NeZero q] (y : StructuralData w (Box fun _ : σ => q)) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0)
    (R : ℕ) : StructuralData w (Box fun _ : σ × Fin (r + 1) => q') :=
  StructuralData.smul (10 * r : ℝ≥0)⁻¹ (combineNodes ϖ R fun v => pushNodeFamily (fun _ : σ × Fin (r + 1) => q') v 0 (descendingWeightedStack r y))

def profileExcess (a : WeightSystem) (θ : ℝ≥0) : WeightSystem := fun j k => a j k - θ

def cappedProfile (a : WeightSystem) (θ : ℝ≥0) : WeightSystem := fun j k => min (a j k) θ

def scaleProfile2 (c : ℝ≥0) (a : WeightSystem) : WeightSystem := fun j k => c * a j k

variable (w)

structure ProfileComparisonData (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (a b : σ → WeightSystem) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ Condition const2 em : ℝ) where
  y : StructuralData w (Box fun _ : σ => q)
  rat : HasUniformPathApproximation y R D o
  norm_le_of_boundedBy : familyNorm y ≤ ν
  controlled_approx_of_same_point : ∃ ζ : ∀ α, CellStableFamily w sc q ((a α).toBoundedStep h η), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) ∧
    ControlledApprox y (StructuralData.stack fun α => (ζ α).toStructuralData) (e * Real.sqrt (Fintype.card σ))
  abv : PrimePowerApproximation.UniformStackApproximation sc (fun α => (a α).toBoundedStep h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α, CellStableFamily w sc q₁ ((b α).toBoundedStep h η), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ₁ α)) →
    Le liftAdd y (TransferCertificate.add (StructuralData.scaledPartitionFamily θ) (StructuralData.smul c (StructuralData.stack fun α => (ζ₁ α).toStructuralData)))
      (δ₁ * Real.sqrt (Fintype.card σ))
  mod : AsympMonotone y Condition const2 em

structure BandScaleBounds (c : ℕ) (Θ : ℝ) (sc : InfiniteDepthScaling) (h η : ℝ) (M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ sc.T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  hSymm : sc.n * Real.log sc.Y ≤ Θ
  hT : Real.log (h * sc.T) ≤ Θ
  hEtaPos7 : 0 < η
  scaleEta_pos_le_one : η ≤ 1 / 10000
  hNBound5 : 2 ≤ sc.n

def addToSecondBox {σ : Type} {q q₂ q₃ : ℕ} (p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) (d : Box fun _ : σ => q₃) :
    (Box fun _ : σ => q) × (Box fun _ : σ => q₂) :=
  (p.1, liftAdd p.2 d)

structure SplitProfileComparisonData (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₂ q₃ : ℕ) [NeZero q]
    [NeZero q₂] [NeZero q₃] (a b : σ → WeightSystem) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ Condition const2 em : ℝ) where
  y : StructuralData w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))
  rat : HasUniformPathApproximation y R D o
  norm_le_of_boundedBy : familyNorm y ≤ ν
  controlled_approx_of_same_point : ∃ (hLower7 : ∀ α, CellStableFamily w sc q ((cappedProfile (a α) θ).toBoundedStep h η))
      (upperFamily : ∀ α, CellStableFamily w sc q₂ ((profileExcess (a α) θ).toBoundedStep h η)),
    (∀ α, PrimePowerApproximation.CellApproximationBounds (hLower7 α)) ∧ (∀ α, PrimePowerApproximation.CellApproximationBounds (upperFamily α)) ∧
    ControlledApprox y (StructuralData.box (StructuralData.stack fun α => (hLower7 α).toStructuralData) (StructuralData.stack fun α => (upperFamily α).toStructuralData))
      (e * Real.sqrt (Fintype.card σ))
  abv : PrimePowerApproximation.UniformStackApproximation sc (Sum.elim (fun α => (cappedProfile (a α) θ).toBoundedStep h η) fun α => (profileExcess (a α) θ).toBoundedStep h η)
    (comap2 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
      (PrimeCoordinates.uniform_fibers_equiv _) y) lo U δ
  upper : ∀ ζ : ∀ α, CellStableFamily w sc q₃ ((b α).toBoundedStep h η), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
    Le addToSecondBox y (StructuralData.smul c (StructuralData.stack fun α => (ζ α).toStructuralData)) (δ₁ * Real.sqrt (Fintype.card σ))
  mod : AsympMonotone y Condition const2 em

end ZetaTheory.DefectVanishesOn
