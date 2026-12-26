/- Reading edition
Formulates reductions for coordinate vanishing over Witt points and proves membership
estimates for substituted monomials, copied coordinate powers and translated polynomial
remainders.
-/

import P.NumberFields.C.ConstraintSubspacesAndDimensionGain
import P.Arithmetic.C.CoordinateVanishingEstimateStatements
import P.NumberFields.P.PairedWittSubstitutionFiltrations
import P.NumberFields.W.WeightFiltrationTransferLemmas
import P.Arithmetic.Z.ZerothCoordinateWeightLemmas

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields
  ArithmeticCore.NumberFields.PrimeSelectionBound HeightElimination
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

variable [Size2]

def PairedSubstitution : Prop := TranslatedAboveMono → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : WittMultiIndex (fun _ : κ => n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) (bound40 : ℝ),
      3 * errorThreshold2 k s * N < indexWeight p 1 B → A ∈ weightAtMost p _ _ 1 bound40 → k * indexWeight p 1 B + bound40 < N →
      satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (coordinateStageConstraint κ n i ⊓ baseConstraint κ n)
        (copyIndex (κ := κ) (φ := Unit) (s := s) p n
          (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (substitutedWittFamily p n ρ) (monomial B 1)) * A)

def CopiedFrobeniusPowerEstimate2 : Prop := TranslatedAboveMono → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) (bound40 : ℝ),
      0 ≤ gg → (gg + 3 * errorThreshold2 k s) * N < E → A ∈ weightAtMost p _ _ 1 bound40 → k * (E : ℝ) + bound40 < N →
      satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)
        (coordinateStageConstraint κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + errorThreshold2 k s)))
        (copyIndex (κ := κ) (φ := Unit) (s := s) p n (wittFrobeniusSubstitution p _ _ (X (pl i))) ^ E * A)

def CoordDifferenceBounds : Prop := TranslatedAboveMono → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n))
        (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) (weightBound12 bound40 : ℝ),
      0 < (i : ℕ) → C ∈ weightAtMost p _ _ 1 weightBound12 → A ∈ weightAtMost p _ _ 1 bound40 → weightBound12 + bound40 < N →
      ∃ S : Finset (WittMultiIndex (fun _ : ι => n)), (∀ J ∈ S, indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N ∧
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              weightAtMost p _ _ 1 weightBound12 ∧
          ∀ i' : Fin s, i' < i → copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i')) (2 * errorThreshold2 k s * N)) ∧
        satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (coordinateStageConstraint κ n i)
            (copyIndex (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) * A)

def WittPolynomialSubmoduleMembership : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
      (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters2 ι Unit s k) (N : ℝ),
    RoundedParameters x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    Size2.sz k < p → (Size2.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (hInCone k s (i + 1) N) → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)),
      (∀ a, P a ∈ stageSubmodule p n k (substitutedWittFamily p n ρ) τ γ (fun j (_ : Unit) => wittFrobeniusSubstitution p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s),
          R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i)) (stageError k s (i + 1) * N) →
        R ∈ weightAtMost p _ _ 1 (tailOffsetBound k s (i + 1) * N) →
        satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (LeadIndex κ n x i)
          ((∏ a, copyIndex (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def NullMembershipReduction : Prop := TranslatedAboveMono → StageProductWeightEstimate → CopyIndexWeightBounds → PairedSubstitution → CopiedFrobeniusPowerEstimate2 → CoordDifferenceBounds → WittPolynomialSubmoduleMembership

def StageLengthBound : Prop := NormalizedGainProperties → TranslatedAboveMono → GridInterpolationBound Size2.exists_bounded_coeffs_det_ne_zero →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (x : RuleParameters2 ι Unit s k) (N : ℝ) (dp : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → ℝ)
    (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    Size2.sz k < p → (Size2.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → StageWeightedGapBounds x dq →
    E.approximateRuleInequalities (Auxiliary4 ι κ Unit n s k x) (normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N
        (vertexWittFamily (s := s) (k := k) n z ρ pl)) dp (1 / (Size2.sz k : ℝ)) →
    ∀ i : Fin s, normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (stageConstraint κ n i)
        (LeadIndex κ n x i) ≤ baseSet2 k s i / Size2.sz k

def VanishingFromStageBounds : Prop := NormalizedGainProperties → GainLowerBoundFromMultiplier → TranslatedAboveMono → GridInterpolationBound Size2.exists_bounded_coeffs_det_ne_zero → WittPolynomialSubmoduleMembership →
    StageLengthBound → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters2 ι Unit s k) (N : ℝ)
    (dp : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    Size2.sz k < p → (Size2.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → StageWeightedGapBounds x dq →
    E.approximateRuleInequalities (Auxiliary4 ι κ Unit n s k x) (normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N
        (vertexWittFamily (s := s) (k := k) n z ρ pl)) dp (1 / (Size2.sz k : ℝ)) →
    RoundedParameters x (fun j _ => g j) τ γ → vanishesOnWittNullSpace p n s k z ρ pl g τ γ

def SinglePieceRuleSystems : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : RuleParameters2 ι Unit s k),
  hasAtMostOnePlacement (Auxiliary4 ι κ Unit n s k x)

def NumberFieldTupleValuation : Prop := LogHouseEvalBound → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type)
    [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k →
        ScaleBounds3 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : RuleParameters2 ι Unit s k),
    (((Q + 1) * Size2.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm2 (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Size2.sz k : ℕ) : ℝ) *
        (logHouse (y l) - e l * Real.log q) ≤ J) →
    (∀ i, hasDegreeAndHeightBound k ((Q + 1) * Size2.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) →
        RoundedParameters x (fun j _ => g j) τ γ →
    AdmissibleRuleCoordinates (Auxiliary4 ι κ Unit n s k x) Q J q M (integralInputTuple (s := s) (k := k) n y ρ pl)
      (inputDenominatorExp (s := s) (k := k) n e pl)

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

open ArithmeticCore.NumberFields.PrimeSelectionBound.PairedSubstitution in
theorem substituted_monomial_membership [Size2] : PairedSubstitution := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A bound40 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (AuxiliaryBounds ι κ Unit s)) l, 0 ≤ indicatorWeight2 T l := fun T l => by
    unfold indicatorWeight2; split_ifs <;> norm_num
  rw [← ev_paired_sum_monomial_eq_copy (s := s) p ρ B, map_mul_eq_sum_filter_not_add_sum_filter _ _ A
      (fun a => errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseCopies κ)) a)]
  set G := ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (sumWittVariables2 κ n p) (monomial B 1) with hG
  set σ := ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n) (pairedSubstitution (n := n) s p ρ) with hσ
  set y := vertexWittFamily (s := s) (k := k) n z ρ pl with hy
  have hIndexWeightEq : ∀ a ∈ G.support, indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a = indexWeight p 1 B :=
      fun a ha => by
    have e1 : indexWeight p (1 : κ → ℝ) B = indexWeight p (indicatorWeight2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [indicatorWeight2]
    rw [e1, index_weight_indicator_eq_scaled_weight (p := p) (dep := pairedDepth2 κ n) (n := n) (fun _ => le_rfl) _ a,
      index_weight_indicator_eq_scaled_weight (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B,
          paired_sum_support_weight_eq p B a ha]
  have hTermMem6 : ∀ S : Finset (WittMultiIndex (pairedDepth2 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ truncatedSpace p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := ev_paired_substitution_weight_bound (s := s) p hn hk ρ hρ a
      rw [hIndexWeightEq a (hS ha)] at h1
      have h2 := mul_mem_weightAtMost (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_weight_lt_iff.2 fun b hb => (mem_weightAtMost_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseCopies κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (y (.inl ()))
          (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ)) (errorThreshold2 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, vanishing_space_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hFilter8 := (Finset.mem_filter.1 ha).2
    have h1 := ev_paired_substitution_filtration_zero (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weightAbove p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p)
        (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ)) (errorThreshold2 k s * N) :=
      mem_weight_gt_iff.2 fun b hb => hFilter8.trans_le (mem_weightAtLeast_iff.1 h1 b hb)
    have h3 := mul_mem_weight_gt_of_gt_ge h2 (mem_weightAtLeast_iff.2 fun b _ => indexWeight_nonneg (hω _) b : A ∈ weightAtLeast p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hFilteredSum : ∀ g : ι → Fin (vertexInputBound ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseCopies κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
          (indicatorWeight2 (stageSlots2 (ι := ι) (φ := Unit) κ i)) (2 * errorThreshold2 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨hMemSupport, hFilter8⟩ := Finset.mem_filter.1 ha
    have hsplit : indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a =
        indexWeight p (indicatorWeight2 (falseCopies κ)) a + indexWeight p (indicatorWeight2 (trueCopies κ)) a := by
      rw [← index_weight_add4]; congr 1; funext quarterMin
      rcases quarterMin with ⟨b, c⟩; cases b <;> simp [indicatorWeight2, falseCopies, trueCopies]
    have hE : 2 * errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (trueCopies κ)) a := by
      have := hIndexWeightEq a hMemSupport; push Not at hFilter8; linarith
    have h1 := translate_lifted_point_eval (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
        (indicatorWeight2 (stageSlots2 (ι := ι) (φ := Unit) κ i)) (2 * errorThreshold2 k s * N) :=
      Submodule.mem_comap.2 (mem_weight_gt_iff.2 fun b hb => hE.trans_le (mem_weightAtLeast_iff.1 h1 b hb))
    have h3 := mul_mem_vanishing_space (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold satisfiesExpression
  refine ⟨add_mem (hTermMem6 _ (Finset.filter_subset _ _)) (hTermMem6 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ expressionSubspace p (coordinateDepth ι κ Unit n s) N y (coordinateStageConstraint κ n i) ⊔ expressionSubspace p (coordinateDepth ι κ Unit n s) N y (baseConstraint κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hTermMem6 _ (Finset.filter_subset _ _)⟩, ?_,
      ⟨_, hTermMem6 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold coordinateStageConstraint
  refine mem_join_expressions2 p _ N y _ _ (hFilteredSum _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hFilteredSum _

open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds (relax_weight_bound indicatorWeight_nonneg) in
theorem copy_expansion_remainder_membership [Size2] : CoordDifferenceBounds := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A weightBound12 bound40 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hDecompEq : copyIndex (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support,
        copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i)
              (monomial J 1) := by
    rw [← Filtration12.eval_original_witt_family (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← Filtration12.copy_add_difference_eq_original (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      ev_add_taylor _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [Filtration12.eval_copy_witt_family]
  have hIndexWeightEq : ∀ J : WittMultiIndex (fun _ : ι => m + 1),
      copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        weightAtMost p _ _ 1 weightBound12 := by
    intro J
    have hB := Filtration12.eval_weight_le (PrimeSelectionBound.CoordDifferenceBounds.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s)) zero_le_one
      (Filtration12.copy_degree_bound_univ (p := p) i) (deriv_mem_weightedDegLe J hC)
    have hH := Filtration12.eval_monomial_weight_le (PrimeSelectionBound.CoordDifferenceBounds.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s))
      (Filtration12.difference_degree_bound_one (p := p) Finset.univ i) J 1
    rw [Filtration12.eval_copy_witt_family, AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds.indicatorWeight_univ] at hB
    rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds.indicatorWeight_univ] at hH
    exact relax_weight_bound (fun _ => le_rfl) (by
        simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_weightAtMost hB hH)
  have hoff : ∀ J : WittMultiIndex (fun _ : ι => m + 1), indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N → ∀ i' : Fin s, i' < i →
      copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i')) (2 * errorThreshold2 k s * N) := by
    intro J hIndexJ i' hi'
    have hB := Filtration12.eval_weight_le (PrimeSelectionBound.CoordDifferenceBounds.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s)) le_rfl
      (Filtration12.copy_degree_bound_zero_of_lt (p := p) hi') (deriv_mem_weightedDegLe J hC)
    have hH := Filtration12.eval_monomial_weight_le (PrimeSelectionBound.CoordDifferenceBounds.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s))
      (Filtration12.difference_degree_bound_one (p := p) (stageSlots2 κ i') i) J 1
    rw [Filtration12.eval_copy_witt_family] at hB
    exact relax_weight_bound (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hIndexJ)
          (mul_mem_weightAtMost hB hH)
  refine ⟨(wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
      (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
    fun J hIndexJ => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hIndexJ).2
    exact ⟨hJ', hIndexWeightEq J, hoff J hJ'⟩
  ·
    have hsplit : copyIndex (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A =
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A := by
      rw [hDecompEq, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support
            (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hTermMem6 : ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        truncatedSpace p (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) N :=
      Submodule.sum_mem _ fun J _ => mem_weight_lt_iff.2 fun a ha =>
          (mem_weightAtMost_iff.1 (mul_mem_weightAtMost (hIndexWeightEq J) hA) a ha).trans_lt hN
    have hEvalBound : ∀ g : ι → Fin (vertexInputBound ι (m + 1) s k + 1),
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p)
            (vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (indicatorWeight2 (stageSlots2 κ i)) (2 * errorThreshold2 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J hIndexJ => ?_
      have hJ' : 2 * errorThreshold2 k s * N < indexWeight p 1 J := not_le.1 (Finset.mem_filter.1 hIndexJ).2
      have hI := Filtration12.eval_monomial_translated_weight_above (PrimeSelectionBound.CoordDifferenceBounds.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s))
        (PrimeSelectionBound.CoordDifferenceBounds.coord_difference_neg_degree_bound (p := p) i _ (PrimeSelectionBound.CoordDifferenceBounds.lifted_witt_point_spec (m + 1) z ρ pl i g)) hJ'
      have := mul_mem_vanishing_space (indicatorWeight_nonneg _) hI
          (copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) * A)
      convert this using 1
      ring
    refine ⟨hTermMem6, ?_⟩
    unfold coordinateStageConstraint
    refine PrimeSelectionBound.CoordDifferenceBounds.mem_join_expressions2 _ _ (hEvalBound _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hEvalBound _

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound
  ConstantTuple2.IndexSet ConstantTuple2.CoverStage
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section cmFieldPropertiesProof
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → ResidueClosureWittVectors p}

variable (p dep N y) in
private def satisfying (w : AuxiliaryTheory.CoordinateModels.LatticeExpression (Constraint L V)) :
    Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) :=
  (expressionSubspace p dep N y w).map (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype

private theorem mem_satisfying_iff {w : AuxiliaryTheory.CoordinateModels.LatticeExpression (Constraint L V)} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep} :
    Q ∈ satisfying p dep N y w ↔ satisfiesExpression p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem satisfying_inf (w w' : AuxiliaryTheory.CoordinateModels.LatticeExpression (Constraint L V)) :
    satisfying p dep N y (w ⊓ w') = satisfying p dep N y w ⊔ satisfying p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem mem_satisfying_join_expressions {w : AuxiliaryTheory.CoordinateModels.LatticeExpression (Constraint L V)}
    {l : List (AuxiliaryTheory.CoordinateModels.LatticeExpression (Constraint L V))}
    {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep} (h : Q ∈ satisfying p dep N y w)
    (hl : ∀ x ∈ l, Q ∈ satisfying p dep N y x) :
    Q ∈ satisfying p dep N y (.joinExpressions w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_satisfying_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_satisfying_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_satisfying_iff.2 ⟨h1, h2, h3⟩

private theorem mem_satisfying_translation_atom {v : V} {T : Finset L} {θ : ℝ} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep}
    (h : Q ∈ truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N)
    (hQ : Q ∈ translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) (y v) (indicatorWeight2 T) (θ * N)) :
    Q ∈ satisfying p dep N y (.atom (.t v T θ)) :=
  mem_satisfying_iff.2 ⟨h, hQ⟩
end cmFieldPropertiesProof

private theorem translate_zeroth_coord {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime]
    (y : CoordinateFamily p L (PrimeCoordinates.PrimeFieldClosure p)) (l : L)
    (h : 0 < dep l) : translateWitt dep (PrimeCoordinates.PrimeFieldClosure p) y (X (zeroCoordIndex10 l h)) =
        C ((y l).coeff 0) + X (zeroCoordIndex10 l h) := by
  rw [translateWitt, ev, aeval_X]
  show ((CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) y + wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) :
      CoordinateFamily p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, witt_variables_coeff_zero12 l h]
  rfl

private theorem coeff_zero_pow_of_frobenius_fixed {p : ℕ} [Fact p.Prime] {w : ResidueClosureWittVectors p}
    (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem copied_coordinate_power_membership [Size2] : CopiedFrobeniusPowerEstimate2 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A bound40 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < coordinateDepth ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < coordinateDepth ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have hExpand35 : copyIndex (κ := κ) (φ := Unit) (s := s) p (m + 1) (wittFrobeniusSubstitution p _ _ (X (pl i))) =
      X (zeroCoordIndex10 _ hm0) ^ p ^ m := by
    rw [wittFrobeniusSubstitution, aeval_X, map_pow, witt_variables_coeff_zero12 (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [hExpand35]
  have hCoordAtM := fun ω j => zero_coord_pow_pow_mem_exact_weight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := ω) hm0 rfl j
  have hCoordAtZero := fun ω j => zero_coord_pow_pow_mem_exact_weight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hCoordAtZero
  have hXMem : (X (zeroCoordIndex10 _ h0) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) ∈ weightAtMost p _ _ 1 k := by
    have := SevenSlotEmbedding.exactWeight_implies_upper_bound (hCoordAtZero 1 1)
    rw [pow_one] at this
    exact weightAtMost_mono5 (by simpa using hk) this
  have hXPowMemWeight : (X (zeroCoordIndex10 _ hm0) ^ p ^ m : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) ∈ weightAtMost p _ _
      1 k := by
    have := SevenSlotEmbedding.exactWeight_implies_upper_bound (hCoordAtM 1 1)
    rw [pow_one] at this
    exact weightAtMost_mono5 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (vertexInputBound ι (m + 1) s k + 1), translateWitt (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p)
      (vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (zeroCoordIndex10 _ hm0) ^ p ^ m - X (zeroCoordIndex10 _ h0)) ∈ weightAtLeast p _ _ (indicatorWeight2 (stageSlots2 κ i)) 1 := fun g => by
    have hPlCoordEq : vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : ResidueClosureWittVectors p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have hRightPair : vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g)))
        (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : ResidueClosureWittVectors p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : ResidueClosureWittVectors p) = ((g (pl i) : ℕ) : ResidueClosureWittVectors p) :=
        map_natCast _ _
    rw [map_sub, map_pow, translate_zeroth_coord, translate_zeroth_coord, hPlCoordEq, hRightPair, add_pow_char_pow, ← map_pow,
        coeff_zero_pow_of_frobenius_fixed hw,
      add_sub_add_left_eq_sub]
    have h1 := SevenSlotEmbedding.mem_weightAtLeast_of_exact (hCoordAtM (indicatorWeight2 (stageSlots2 κ i)) 1)
    have h2 := SevenSlotEmbedding.mem_weightAtLeast_of_exact (hCoordAtZero (indicatorWeight2 (stageSlots2 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, indicatorWeight2, ite_eq_left (by simp [stageSlots2])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have hLeftCoordZero : vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (zeroCoordIndex10 _ hm0) ^ p ^ m : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) =
      U at hXPowMemWeight iU ⊢
  generalize (X (zeroCoordIndex10 _ h0) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) = π at hCoordAtZero hXMem iU ⊢
  refine mem_satisfying_iff.1 ?_
  have hExpand35 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [satisfying_inf, hExpand35, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjLeE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hTermMem6 : π ^ j * (U - π) ^ (E - j) * A ∈ truncatedSpace p (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) N :=
    SevenSlotEmbedding.mem_weightBelow_of_atMost (mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le hXMem j)
        (pow_mem_weight_le (Submodule.sub_mem _ hXPowMemWeight hXMem) _)) hA) (by
      rw [Nat.cast_sub hjLeE]
      linarith)
  by_cases hj' : (gg + errorThreshold2 k s) * N < j
  · refine Submodule.mem_sup_right (mem_satisfying_translation_atom hTermMem6 ?_)
    rw [hLeftCoordZero, vanishing_space_zero, mul_assoc]
    refine SevenSlotEmbedding.mul_mem_weightAbove (SevenSlotEmbedding.indicatorWeight_nonneg _)
      (SevenSlotEmbedding.mem_weightAbove_of_atLeast (SevenSlotEmbedding.mem_weightAtLeast_of_exact (hCoordAtZero _ j)) ?_) _
    rwa [indicatorWeight2, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have exists_bounded_coeffs_det_ne_zero : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ satisfying p _ N
        (vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (stageSlots2 κ i) (2 * errorThreshold2 k s))) := fun g =>
      mem_satisfying_translation_atom hTermMem6 (mul_pow_mem_translatedWeightAbove (SevenSlotEmbedding.indicatorWeight_nonneg _) (iU g) (by
        rw [Nat.cast_sub hjLeE]
        linarith) _ _)
    refine Submodule.mem_sup_left (mem_satisfying_join_expressions (exists_bounded_coeffs_det_ne_zero _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact exists_bounded_coeffs_det_ne_zero _

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over

end

end
