/- Reading edition
Uses preservation of order outside the exceptional divisor to show that later order loci
map into earlier ones for thresholds at most the marked multiplicity.
-/

import Mathlib
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

def OrderPreservedOffExceptional : Prop :=
  ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), isBlowup π Z →
      ∀ x' : ↥X', x' ∉ (exceptionalIdeal π Z).support →
        ∀ A : T.scheme.IdealSheafData, orderAt (A.comap π) x' = orderAt A (π x')

theorem order_preserved_of_boundary_hypotheses (h : BoundaryIntersectionHypotheses.{u}) :
    OrderPreservedOffExceptional.{u} :=
  h.blowupChartAt

theorem controlled_order_locus_subset_preimage (hGeom : OrderPreservedOffExceptional.{u})
    (T : ResolutionProblem.{u}) (hT : T.Valid3) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : isBlowup π Z)
    (J : T.scheme.IdealSheafData) (μ : ℕ)
    (hDataZ : (↑Z.support : Set ↥T.scheme) ⊆ orderLocus J μ)
    (J' : X'.IdealSheafData)
    (hJ' : exceptionalIdeal π Z ^ μ * J' = J.comap π)
    (c : ℕ) (hc : c ≤ μ) :
    orderLocus J' c ⊆ ⇑π ⁻¹' orderLocus J c := by
  intro x' hx'
  rw [Set.mem_preimage, mem_order_locus_iff]
  by_cases hE : x' ∈ (exceptionalIdeal π Z).support
  · have hmem : x' ∈ (↑(Z.comap π).support : Set ↥X') := by
      rw [← exceptional_ideal_eq_comap π Z]
      exact hE
    have hImageSupport : π x' ∈ (↑Z.support : Set ↥T.scheme) := by
      simpa [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff] using hmem
    have h2 : (μ : ℕ∞) ≤ orderAt J (π x') := (mem_order_locus_iff J μ (π x')).1 (hDataZ hImageSupport)
    exact le_trans (by exact_mod_cast hc) h2
  · have h1 : orderAt (J.comap π) x' = orderAt J (π x') := hGeom T hT X' π Z hπ x' hE J
    have h2 := add_order_at_le_order_at_mul (exceptionalIdeal π Z ^ μ) J' x'
    rw [hJ', h1] at h2
    have h3 : (c : ℕ∞) ≤ orderAt J' x' := (mem_order_locus_iff J' c x').1 hx'
    exact le_trans h3 (le_trans le_add_self h2)

private theorem stage_map_refl_apply {X : Scheme.{u}} (s : BlowupSequence2 X) {i : ℕ} (h : i ≤ i)
    (x : ↥(s.obj2 i)) : s.dropUnit h x = x :=
  congrFun (congrArg (fun f : s.obj2 i ⟶ s.obj2 i => (f : ↥(s.obj2 i) → ↥(s.obj2 i)))
    (s.transition_refl h)) x

private theorem stage_map_trans_apply {X : Scheme.{u}} (s : BlowupSequence2 X) {i j l : ℕ} (hij : i ≤ j)
    (hjl : j ≤ l) (x : ↥(s.obj2 l)) :
    s.dropUnit hij (s.dropUnit hjl x) = s.dropUnit (hij.trans hjl) x := by
  have h := s.transition_comp hij hjl
  calc s.dropUnit hij (s.dropUnit hjl x) = (s.dropUnit hjl ≫ s.dropUnit hij) x := rfl
    _ = s.dropUnit (hij.trans hjl) x := by rw [h]

namespace MarkedBlowupSequence

theorem order_locus_subset_preimage_step (hGeom : OrderPreservedOffExceptional.{u})
    (T : ResolutionProblem.{u}) (s : T.Resolution3)
    (hStandard9 : ∀ i ≤ s.toBlowupSequence2.length, (T.stageProblem s i).Valid3)
    (i : ℕ) (hi : i < s.toBlowupSequence2.length) (c : ℕ) (hc : c ≤ T.mult) :
    orderLocus (s.ideal (i + 1)) c ⊆
      ⇑(s.toBlowupSequence2.stepMap2 i) ⁻¹' orderLocus (s.ideal i) c := by
  have hBound := hStandard9 i (le_of_lt hi)
  exact controlled_order_locus_subset_preimage hGeom (T.stageProblem s i) hBound
    (s.toBlowupSequence2.center i) (s.toBlowupSequence2.obj2 (i + 1)) (s.toBlowupSequence2.stepMap2 i)
    (s.toBlowupSequence2.step_center_spec i hi) (s.ideal i) T.mult (s.stepValid i hi)
    (s.ideal (i + 1)) (s.idealStep i hi) c hc

theorem order_locus_subset_preimage_stage (hGeom : OrderPreservedOffExceptional.{u})
    (T : ResolutionProblem.{u}) (s : T.Resolution3)
    (hStandard9 : ∀ i ≤ s.toBlowupSequence2.length, (T.stageProblem s i).Valid3)
    (c : ℕ) (hc : c ≤ T.mult) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ s.toBlowupSequence2.length) :
    orderLocus (s.ideal j) c ⊆ ⇑(s.toBlowupSequence2.dropUnit hij) ⁻¹' orderLocus (s.ideal i) c := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base =>
      intro _ x hx
      rw [Set.mem_preimage, stage_map_refl_apply]
      exact hx
  | succ j hij ih =>
      intro hj1
      have hjLt : j < s.toBlowupSequence2.length := Nat.lt_of_succ_le hj1
      have hStep := order_locus_subset_preimage_step hGeom T s hStandard9 j hjLt c hc
      have hIh := ih (le_of_lt hjLt)
      intro x hx
      rw [Set.mem_preimage]
      have h1 : s.toBlowupSequence2.stepMap2 j x ∈ orderLocus (s.ideal j) c := hStep hx
      have h2 : s.toBlowupSequence2.dropUnit hij (s.toBlowupSequence2.stepMap2 j x) ∈
          orderLocus (s.ideal i) c := hIh h1
      rw [s.toBlowupSequence2.step_eq_transition j, stage_map_trans_apply] at h2
      exact h2

end MarkedBlowupSequence

end SchemeGeometry
