/- Reading edition
Defines block homogeneous systems and normalized height estimates, then combines generic
model coverage, local frame estimates, and arithmetic hypotheses to derive the target
statement.
-/

module
public import P.AdditionalResults.E.EffectiveWeightedTangentHeightBounds
public import P.Vojta.P.PairHeightConjectureReductionPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.CenteredGaussianCombinations
open HeightFunctions StatementData NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [fintypeSigma : Fintype σ]
  [decEqSigma : DecidableEq σ]
  [fintypeNu2 : Fintype ν]
  [decEqNu : DecidableEq ν]
  [fintypeB : Fintype B]
  [decEqB : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.fintypeSigma System.decEqSigma System.fintypeNu2 System.decEqNu System.fintypeB System.decEqB

namespace System
variable (S : System)

def satisfiesStageHypotheses {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def restrictedTuple {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def rhs {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, blockLogHeight S.β x (S.β (.inl s)) + ε * ∑ b, blockLogHeight S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def Exceptional2 {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ Small2 (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def UniformCoordinateBounds (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v →
    S.Exceptional2 e x ∨ logHeight (S.restrictedTuple v) ≤ S.rhs ε C x

def IsCompatibleLead (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def isNormalized {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def SystemHeightBound (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v →
    S.isNormalized lead x → S.Exceptional2 e x ∨ logHeight (S.restrictedTuple v) ≤ S.rhs ε C x

abbrev GridBoundary (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def frameRatio2 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame) (t : S.GridBoundary lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def frameLogJacobian {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (k : S.Frame) : F :=
  (Matrix.of fun s t : S.GridBoundary lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.frameRatio2 lead x k t).det

structure ImportedModel (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  hLeadOne3 : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  hXOneOrVar : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.GridBoundary lead
  dual : ∀ j s, P.basisOfQDerivations j (X (.inl s)) = if (free j).1 = s then 1 else 0

def ImportedModel.gen {S : System} {lead : S.B → S.σ} (M : S.ImportedModel lead) (l : S.σ ⊕ S.ν) : Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def FiniteModelReduction (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.ImportedModel lead), ∀ G : (j : Fin k) → Finset (M j).P.K, ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ),
    H ≠ 0 ∧ Small2 (S.β ∘ Sum.inl) e H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
      (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v → S.isNormalized lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
      ∃ (j : Fin k) (z : RationalPoint2 (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧ (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧
        ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open System

def UniformBoundsImplyCenteredGaussian : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.UniformCoordinateBounds ε e C) → CenteredGaussianCombinations

def normalizationReduction : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.IsCompatibleLead lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.SystemHeightBound lead ε e C) → ∃ (e : ℕ) (C : ℕ → ℝ), S.UniformCoordinateBounds ε e C

def IsCenteredGaussian : Prop := ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
  S.satisfiesStageHypotheses x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def FiniteImportedModelCover : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsCompatibleLead lead →
  ∃ (k : ℕ) (M : Fin k → S.ImportedModel lead), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v → S.isNormalized lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F), ∀ l, φ ((M j).gen l) = x l

def ImportedModelPointExtension : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsCompatibleLead lead → ∀ (M : S.ImportedModel lead) (G : Finset M.P.K),
  ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ Small2 (S.β ∘ Sum.inl) e H ∧
    ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
      aeval (fun s => φ (M.gen (.inl s))) H ≠ 0 → ∃ z : RationalPoint2 M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
        (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l)

def specializationCoverFromModels : Prop := FiniteImportedModelCover → ImportedModelPointExtension → ∀ (S : System) (lead : S.B → S.σ), S.IsCompatibleLead lead → S.FiniteModelReduction lead

def leadingSystemBound : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsCompatibleLead lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v →
    S.isNormalized lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameLogJacobian lead x v (a w) ≠ 0 ∧ ∀ t, S.frameRatio2 lead x (a w) t ≠ 0) ∧
      (∀ w, S.frameLogJacobian lead x v (b w) ≠ 0 ∧ ∀ t, S.frameRatio2 lead x (b w) t ≠ 0) ∧
      logHeight (S.restrictedTuple v) ≤ placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b +
        ∑ s, blockLogHeight S.β x (S.β (.inl s)) + c * finrank ℚ F

def modelFramePlaceSumBound : Prop := ∀ (S : System) (lead : S.B → S.σ) (M : S.ImportedModel lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : RationalPoint2 M.P.K F), S.satisfiesStageHypotheses x v → S.isNormalized lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.frameLogJacobian lead x v (a w) ≠ 0 ∧ ∀ t, S.frameRatio2 lead x (a w) t ≠ 0) →
        (∀ w, S.frameLogJacobian lead x v (b w) ≠ 0 ∧ ∀ t, S.frameRatio2 lead x (b w) t ≠ 0) →
        placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def frameBoundFromLogJacobian : Prop := LogJacobianHeightBound3 Set.univ (fun C L => C * (1 + L)) → modelFramePlaceSumBound

def FiniteSystemBound : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F] [NumberField F]
  (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F), y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) →
    (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) → logHeight y ≤ ∑ b, blockLogHeight β x b

def normalizedBoundFromFrameEstimates : Prop := (∀ (S : System) (lead : S.B → S.σ), S.IsCompatibleLead lead → S.FiniteModelReduction lead) → leadingSystemBound →
  modelFramePlaceSumBound → FiniteSystemBound → IsCenteredGaussian →
    ∀ (S : System) (lead : S.B → S.σ), S.IsCompatibleLead lead → ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ),
      S.SystemHeightBound lead ε e C

theorem of_system_height_estimates (hBase47 : PrimeSelectionBoundExists) (dual : DualDerivationsExist) (contraction : JacobianContractionBound) (gate : TransferAllDegreesGate)
    (sectionFamily_exists : TowerHeightBound) (uniform_bounds_of_system_bounds : UniformBoundsImplyCenteredGaussian) (normal : normalizationReduction) (euler : IsCenteredGaussian)
    (components : FiniteImportedModelCover) (exit : ImportedModelPointExtension) (covering : specializationCoverFromModels) (slot_optional_label_card_le : leadingSystemBound)
    (frames : frameBoundFromLogJacobian) (hFiniteSystemBound : FiniteSystemBound) (bound : normalizedBoundFromFrameEstimates) : CenteredGaussianCombinations :=
  uniform_bounds_of_system_bounds fun S ε hε => normal S ε hε fun lead hl =>
    bound (covering components exit) slot_optional_label_card_le (frames (sectionFamily_exists dual contraction _ (gate hBase47))) hFiniteSystemBound euler
      S lead hl ε hε

end ArithmeticCore.V.CenteredGaussianCombinations
