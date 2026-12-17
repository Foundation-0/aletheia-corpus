/- Reading edition
Controls valuation conditions involving linear combinations and adjoint matrices, then
combines these estimates with reduction hypotheses to bound localized étale lifts.
-/

import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.U.UniformUnitriangularBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LocalizedEtaleBounds
open PureShimura2 PureShimura2.BinaryPolynomial2 PureShimura2.BinaryPolynomial2.W Matrix PureShimura2.L PureShimuraBounds2.K
open PureShimura2.Lie (monoElt)

section
variable {s : Sc} {i j n : ℕ} {α ι : Type} [FiniteCoords ℂ α] [Fintype ι] [levelPowerOperator s n 0] {x : α → Vec2 n ℂ}
theorem valuation_condition_and {S S' : valuationOrder.W → α → Prop} (h : IsBoundedDefinable valuationOrder s S i) (h' : IsBoundedDefinable valuationOrder s S' i) : IsBoundedDefinable valuationOrder s (fun w a => S w a ∧ S' w a) i :=
  (IsBoundedDefinable.conj2 (h := h) (h' := h')).up
variable [h : Place2 ℂ s x i]
instance linearCombinationComplexity {r : α → Fin n → Matrix ι ι ℂ} [Place2 ℂ s r j] : Place2 ℂ s (fun a => Fintype.linearCombination ℂ (r a) (x a)) (max i j + 2) :=
  have : levelPowerOperator s (lexKey ℂ α) i := ⟨h.c⟩
  (inferInstance : Place2 ℂ s (fun a => ∑ k, x a k • r a k) _).up
instance adjointMatrixComplexity {L : LieLattice2 n} [c : smallCols ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1] : Place2 ℂ s (fun a => ad L ℂ (x a)) (i + 3) :=
  have : levelPowerOperator s (lexKey ℂ α) i := ⟨h.c⟩
  have := Place2.const (α := α) (h := c)
  (linearCombinationComplexity (r := fun _ k => (L.c k).map (Int.cast : ℤ → ℂ))).up
instance matrixSpaceMembershipComplexity {A : α → SquareMatrix n ℂ} [Place2 ℂ s A j] : IsBoundedDefinable valuationOrder s (fun _ a => x a ∈ tensor2 (A a)) (max i j + 4) :=
  have : levelPowerOperator s (lexKey ℂ α) i := ⟨h.c⟩
  (inferInstance : IsBoundedDefinable valuationOrder s (fun _ a => A a *ᵥ x a = 0) _).up
end

set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 4000000 in
theorem lie_lattice_valuation_bound (s : Sc) [CompatibleData valuationOrder s] {n c₀ : ℕ} {L : LieLattice2 n} {ι : Type} [Fintype ι] [DecidableEq ι] (h1 : n ≤ s.R)
    (h2 : ∀ i j k, |L.c i j k| ≤ s.R) (h3 : Fintype.card ι ≤ s.R) (h4 : c₀ ≤ s.R) : valuedInvariant (s.affineLineGrading 99) (HasLocalRepresentationWitness c₀ L ι) := by
  have : levelPowerOperator s n 0 := ⟨h1⟩
  have : levelPowerOperator s (Fintype.card ι) 0 := ⟨h3⟩
  have z : ∀ m : ℤ, |m| ≤ s.R → levelPowerOperator s m.natAbs 0 := fun m h => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs m).trans_le h)⟩
  have : smallCols ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1 :=
    ⟨fun y => (smallCols.int (K := ℂ) (E := ℂ) (h := z _ (h2 y.1 y.2.1 y.2.2.1))).al y.2.2.2⟩
  have := fun m : Finset.Icc (-c₀ : ℤ) c₀ => z m.1 ((abs_le.2 (Finset.mem_Icc.1 m.2)).trans (Int.ofNat_le.2 h4))
  clear z
  suffices IsBoundedDefinable valuationOrder s (fun O a => HasLocalRepresentationWitness c₀ L ι O.1 a) 99 from this.h
  simp only [HasLocalRepresentationWitness]
  iterate 8 refine IsBoundedDefinable.ex (h := ?_)
  simp only [LocalRepresentationConditions, IsNondegenerateSubalgebra, Lie.Sub, monoElt, Intertwining2, DualityCondition, Support2, IsIntegralMatrix2, offDiagonalSmallCondition, HasCompatibleInversePair, FrameworkConditions, EntrywiseValuationLt, Submodule.mem_sup, killing_eq_trace_ad_mul]
  repeat' refine valuation_condition_and ?_ ?_
  all_goals exact IsBoundedDefinable.up inferInstance (by decide)

theorem iterated_bound_of_ground_relation (adjugateTracePairing : valuationEquivalenceExtension) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : BoundedGenericLift2 (hxPolar F) := fun _ _ _ _ _ _ _ b => have := adjugateTracePairing.scaleOfGrowthBound g b; lie_lattice_valuation_bound (scaleOfGrowthBound g b)
theorem valuation_bound_ack_ninety_nine (adjugateTracePairing : valuationEquivalenceExtension) : BoundedGenericLift2 (A 99) := fun _ _ _ _ _ _ _ b => have := adjugateTracePairing.hcLe3 b; lie_lattice_valuation_bound (hcLe3 b)
theorem hLocNe (hCore14 : ToralNormalizerStability) (v2 : ValuationDenominatorBound) (adjugateTracePairing : valuationEquivalenceExtension) : BoundedValuationDuality (A 100) :=
  (etaleLift_bound_of_genericLift hCore14 v2 (id_le_iterate 99) (valuation_bound_ack_ninety_nine adjugateTracePairing)).mono fun R => (Function.iterate_add_apply _ 1 99 R).ge
theorem localized_etale_lifts_double_iterate (hCore14 : ToralNormalizerStability) (v2 : ValuationDenominatorBound) (adjugateTracePairing : valuationEquivalenceExtension) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : BoundedValuationDuality (hxPolar (hxPolar F)) :=
  jacobson_etale_lifts_localize hCore14 v2 ⟨g.mono.iterate 99, fun R => (g.le R).trans (Function.id_le_iterate_of_id_le (fun x =>
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 9 x).trans (g.le x)) 98 _)⟩ (iterated_bound_of_ground_relation adjugateTracePairing g)

end PureShimuraBounds2.LocalizedEtaleBounds
