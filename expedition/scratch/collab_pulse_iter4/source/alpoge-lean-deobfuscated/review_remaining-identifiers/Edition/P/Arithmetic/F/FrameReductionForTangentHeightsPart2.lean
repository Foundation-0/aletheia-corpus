/- Reading edition
Combines frame selection, normalization and specialization estimates to derive weighted
tangent height bounds and their uniform, fixed-degree and computable consequences.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions
import P.Vojta.B.BlockHeightBoundAssemblyPart2

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open HeightFunctions StatementData NumberField Height MvPolynomial Module V V.CenteredGaussianCombinations

def weightedMinorHeight2 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) : ℝ :=
  logHeight fun p : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} =>
    weightedMinor Λ x v p.1.1 p.1.2

def conditionalStageHeightBound (S : System) (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ)
    (good : ∀ (F : Type) [Field F], (S.σ ⊕ S.ν → F) → Prop) : Prop :=
  ∃ (e : ℕ) (C : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ, x l ≠ 0) → S.satisfiesStageHypotheses x v → good F x → S.Exceptional2 e x ∨
      weightedMinorHeight2 S Λ x v ≤ ∑ s, blockLogHeight S.β x (S.β (.inl s)) + ε * ∑ k, blockLogHeight S.β x k + blockRadical S.β Λ x +
        a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|)

def weightedBoundFromStageBounds : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ),
  (∀ S Λ, ∀ ε > (0 : ℝ), conditionalStageHeightBound S Λ 𝒟 a b ε fun _ _ _ => True) →
    ∃ e C, weightedMinorHeightBound True 𝒟 e (fun n d => a + b * C n d) C

def BlockScaleReduction : Prop := ∀ (S : System) Λ 𝒟 a b, ∀ ε > (0 : ℝ),
  (∀ lead, S.IsCompatibleLead lead → conditionalStageHeightBound S Λ 𝒟 a b ε fun _ _ x => S.isNormalized lead x) →
    conditionalStageHeightBound S Λ 𝒟 a b ε fun _ _ _ => True

def frameSelectionHeightBound : Prop := ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.IsCompatibleLead lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), (∀ l ∈ Λ, x l ≠ 0) →
    S.satisfiesStageHypotheses x v → S.isNormalized lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameLogJacobian lead x v (a w) ≠ 0 ∧ ∀ t, S.frameRatio2 lead x (a w) t ≠ 0) ∧
      (∀ w, S.frameLogJacobian lead x v (b w) ≠ 0 ∧ ∀ t, S.frameRatio2 lead x (b w) t ≠ 0) ∧
      weightedMinorHeight2 S Λ x v ≤ placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b +
        ∑ s, blockLogHeight S.β x (S.β (.inl s)) + blockRadical S.β Λ x + c * finrank ℚ F

def specializedFrameSumBound (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (M : S.ImportedModel lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : RationalPoint2 M.P.K F), S.satisfiesStageHypotheses x v → S.isNormalized lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.frameLogJacobian lead x v (a w) ≠ 0 ∧ ∀ t, S.frameRatio2 lead x (a w) t ≠ 0) →
        (∀ w, S.frameLogJacobian lead x v (b w) ≠ 0 ∧ ∀ t, S.frameRatio2 lead x (b w) t ≠ 0) →
        placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + err C (Real.log |(discr F : ℝ)|)

def frameBoundFromPairBound : Prop := ∀ 𝒟 err, LogJacobianHeightBound3 𝒟 err → specializedFrameSumBound 𝒟 err

def normalizedStageBoundFromFrames : Prop := (∀ (S : System) (lead : S.B → S.σ), S.IsCompatibleLead lead → S.FiniteModelReduction lead) →
  frameSelectionHeightBound → FiniteSystemBound → IsCenteredGaussian → ∀ (𝒟 : Set ℕ) (a b : ℕ),
    specializedFrameSumBound 𝒟 (fun C L => a * L + C * (1 + b * L)) → ∀ (S : System) Λ, ∀ ε > (0 : ℝ), ∀ lead, S.IsCompatibleLead lead →
      conditionalStageHeightBound S Λ 𝒟 a b ε fun _ _ x => S.isNormalized lead x

def weightedBoundFromPairBound : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ), LogJacobianHeightBound3 𝒟 (fun C L => a * L + C * (1 + b * L)) →
  ∃ e C, weightedMinorHeightBound True 𝒟 e (fun n d => a + b * C n d) C

theorem weighted_bound_of_frame_reductions (uniform_bounds_of_system_bounds : weightedBoundFromStageBounds) (normal : BlockScaleReduction) (slot_optional_label_card_le : frameSelectionHeightBound)
    (frames : frameBoundFromPairBound) (bound : normalizedStageBoundFromFrames)
    (covering : ∀ (S : System) (lead : S.B → S.σ), S.IsCompatibleLead lead → S.FiniteModelReduction lead) (hFiniteSystemBound : FiniteSystemBound)
    (euler : IsCenteredGaussian) : weightedBoundFromPairBound := fun 𝒟 a b h =>
  uniform_bounds_of_system_bounds 𝒟 a b fun S Λ ε hε => normal S Λ 𝒟 a b ε hε fun lead hl =>
    bound covering slot_optional_label_card_le hFiniteSystemBound euler 𝒟 a b (frames _ _ h) S Λ ε hε lead hl

def ExplicitInequalities2 : Prop := ∀ baseProp 𝒟 e B C, weightedMinorHeightBound baseProp 𝒟 e B C →
  tangentFormHeightBound baseProp 𝒟 (liftedBound e) (lift e B) (lift e C) ∧ planeCurveHeightBound2 baseProp 𝒟 (liftedBound e) (lift e B) (lift e C)

theorem uniform_of_explicit_tower_bounds (named : ExplicitInequalities2) (hNamedBound : weightedBoundFromPairBound) (h : LogJacobianHeightBound3 Set.univ fun C L => C * (1 + L)) :
    WeightedCopyFamily.Uniform3 := by
  obtain ⟨e, C, hG⟩ := hNamedBound Set.univ 0 1 (by simpa using h)
  have hG' : weightedMinorHeightBound True Set.univ e C C := by simpa using hG
  exact ⟨_, _, named _ _ _ _ _ hG'⟩

theorem prime_selection_of_inputs (named : ExplicitInequalities2) (hNamedBound : weightedBoundFromPairBound) (h : ∀ d, LogJacobianHeightBound3 {d} fun C L => L + C) : AbcCriteria := by
  intro d
  obtain ⟨e, C, hG⟩ := hNamedBound {d} 1 0 (by simpa using h d)
  have hG' : weightedMinorHeightBound True {d} e (fun _ _ => 1) C := by simpa using hG
  have one : lift e (fun _ _ => 1) = fun _ _ => 1 := by
    funext n d'
    exact Finset.sup_const ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ 1
  exact ⟨_, _, one ▸ named _ _ _ _ _ hG'⟩

theorem combine_explicit_coordinate_bounds (named : ExplicitInequalities2) (plain : EmptySetBoundReduction) (comp : LiftComputability) (h : IsEffective) :
    CombinedExplicitBoundsForm :=
  let ⟨e, C, he, hC, hG⟩ := h
  ⟨_, _, (comp e C he hC).1, (comp e C he hC).2, named _ _ _ _ _ (plain e C hG)⟩

theorem all_degrees_of_weighted_bound (named : ExplicitInequalities2) {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (h : weightedMinorHeightBound True Set.univ e (fun n _ => B n) C) : NumberFields := by
  have free : lift e (fun n _ => B n) = fun n _ => lift e (fun n _ => B n) n 0 := by
    funext n d
    simp only [lift, maxIteratedBound]
  have hN := named _ _ _ _ _ h
  rw [free] at hN
  exact ⟨liftedBound e, fun n => lift e (fun n _ => B n) n 0, lift e C, hN⟩

end ArithmeticCore.WeightedCopyFamily
