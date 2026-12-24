/- Reading edition
Defines invariance under reindexing and block scaling, weighted minor selection, and
reductions from local frame estimates to a global height bound.
-/

import P.Arithmetic.F.FrameReductionForTangentHeights
import P.Vojta.U.UniformBoundsByFiniteSystemReindexing
import P.Vojta.B.BlockScalingAndNormalization
import P.Vojta.L.LeadingSystemHeightEstimate

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.parametrizationPoles
open HeightFunctions NumberField Height MvPolynomial Module V V.CenteredGaussianCombinations

def StageHeightBoundReindexing : Prop :=
  ∀ (S T : System) (sigmaEquiv2 : S.σ ≃ T.σ) (indexMap : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B),
    (∀ l, T.β (Equiv.sumCongr sigmaEquiv2 indexMap l) = eB ⟨S.β l, Set.mem_range_self l⟩) →
    (∀ i, T.ρ (indexMap i) = rename (Equiv.sumCongr sigmaEquiv2 indexMap) (S.ρ i)) → ∀ (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ),
      0 ≤ ε → conditionalStageHeightBound T (Equiv.sumCongr sigmaEquiv2 indexMap '' Λ) 𝒟 a b ε (fun _ _ _ => True) →
        conditionalStageHeightBound S Λ 𝒟 a b ε fun _ _ _ => True

def WeightedBoundFromReindexing : Prop := StageHeightBoundReindexing → weightedBoundFromStageBounds

def BlockScaleHeightInvariance : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (c : S.B → F), (∀ b, c b ≠ 0) →
    weightedMinorHeight2 S Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) =
        weightedMinorHeight2 S Λ x v ∧
      blockRadical S.β Λ (fun l => c (S.β l) * x l) = blockRadical S.β Λ x

def ScaleReductionFromInvariance : Prop := BlockScaleHeightInvariance → BlockScaleReduction

open Classical in
def lossWeight (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (x : S.σ ⊕ S.ν → F)
    (b : S.B → S.σ ⊕ S.ν) (l : S.σ ⊕ S.ν) : ℝ :=
  if l ∈ Λ then abv (x l) else abv (x (b (S.β l)))

def BlockMinorExchangeBound : Prop :=
  ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) →
      abv (∑ i, f i) ≤ κ * m) → ∀ (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) →
    ∀ (s : S.σ) (b : S.σ ⊕ S.ν), S.β b = S.β (.inl s) → ∃ t, S.β (.inl t) = S.β (.inl s) ∧
      abv (x b) * abv (MaximalMinorSelection.minorDet S v I) ≤
        κ * abv (x (I t)) * abv (MaximalMinorSelection.minorDet S v (Function.update I t b))

def WeightedBlockMinorSelection : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.satisfiesStageHypotheses x v → (∀ l ∈ Λ, x l ≠ 0) → ∀ (lead : S.B → S.σ) (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
    ∀ b : S.B → S.σ ⊕ S.ν, (∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) →
    (∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s))))) → (∀ s, x (b (S.β (.inl s))) ≠ 0) →
      ∃ I : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s))) ∧
        ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) →
          abv (MaximalMinorSelection.minorDet S v J) * ∏ t, lossWeight S Λ abv x b (I t) ≤
            κ ^ Fintype.card S.σ * abv (MaximalMinorSelection.minorDet S v I) * ∏ t, lossWeight S Λ abv x b (J t)

def WeightedSelectionFromExchange : Prop := BlockMinorExchangeBound → WeightedBlockMinorSelection

open Classical in
def FrameLogJacobianBound : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.IsCompatibleLead lead → ∀ (F : Type) [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v → S.isNormalized lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
      ∃ (shiftedVertexProduct : S.B → S.σ ⊕ S.ν) (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ t, S.β (shiftedVertexProduct (S.β (.inl t))) = S.β (.inl t)) ∧ (∀ t, abv (x (I t)) ≤ abv (x (shiftedVertexProduct (S.β (.inl t))))) ∧
        (∀ t, x (shiftedVertexProduct (S.β (.inl t))) ≠ 0) ∧
        (∀ s, abv (x (shiftedVertexProduct (S.β (.inl s)))) = ⨆ l : {l // S.β l = S.β (.inl s)}, abv (x l)) ∧
        ∀ c : S.σ → Fin 3, (∀ t : S.GridBoundary lead, I t.1 ∈ Λ → c t.1 = 0) →
          (∀ t, S.frameRatio2 lead x (shiftedVertexProduct, I, c) t ≠ 0) → S.frameLogJacobian lead x v (shiftedVertexProduct, I, c) ≠ 0 ∧
            ∀ I' J' : S.σ → S.σ ⊕ S.ν, S.β ∘ I' = S.β ∘ Sum.inl → S.β ∘ J' = S.β ∘ Sum.inl →
              abv (weightedMinor Λ x v I' J') ≤ κ ^ Fintype.card S.σ * ((∏ s, abv (x (shiftedVertexProduct (S.β (.inl s))))) *
                (∏ t : S.GridBoundary lead, if I t.1 ∈ Λ then 1 else abv (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t)) *
                  abv (S.frameLogJacobian lead x v (shiftedVertexProduct, I, c)))

def SeparationFromWeightedSelection : Prop := WeightedBlockMinorSelection → FrameLogJacobianBound

def InfinitePlaceFrameBound : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.IsCompatibleLead lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v → S.isNormalized lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : InfinitePlace F, ∃ k : S.Frame, (S.frameLogJacobian lead x v k ≠ 0 ∧ ∀ t, S.frameRatio2 lead x k t ≠ 0) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (weightedMinor Λ x v I J) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
          ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameLogJacobian lead x v k))

def InfiniteFrameBoundFromSeparation : Prop := FrameLogJacobianBound → InfinitePlaceFrameBound

def FinitePlaceFrameBound : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.IsCompatibleLead lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v → S.isNormalized lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : FinitePlace F, ∃ k : S.Frame, (S.frameLogJacobian lead x v k ≠ 0 ∧ ∀ t, S.frameRatio2 lead x k t ≠ 0) ∧
      ((∃ t, w (S.frameRatio2 lead x k t) ≠ 1) → ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l')) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (weightedMinor Λ x v I J) ≤ (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameLogJacobian lead x v k)

def FiniteFrameBoundFromSeparation : Prop := FrameLogJacobianBound → FinitePlaceFrameBound

def FrameHeightBoundFromPlaceBounds : Prop := InfinitePlaceFrameBound → FinitePlaceFrameBound → frameSelectionHeightBound

end ArithmeticCore.WeightedCopyFamily.parametrizationPoles
