/- Reading edition
Shows the fiber of the period map through the base point is definable at a high Ackermann
level and uses this to establish the zero-free region property at the iterated scale.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.PureShimura.S.StructureMatrixOrbitFiniteness

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds
open PureShimura2 K

theorem period_fiber_definable {D : Datum2} {R : ℕ} (hs : isBoundedDatum D R) :
    PointedDifferentialAlgebra (A 99 R) fun z : Vec2 D.n ℝ => z ∈ periodPoints2 D.L ∧ N.exceptionRateNNReal D z = N.exceptionRateNNReal D D.y₀ := by
  have := everyAtom.real_equivalence_extension.hcLe3 hs.1
  have : DomainSizeBound (hcLe3 hs.1) D 0 := ⟨hs⟩
  exact predicate_bound_of_prod_unit (hcLe3 hs.1) 99

theorem zeroFree_scale {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : UniformDedekindZetaZeroFreeRegion (hxPolar F) := fun D R b hs l => by
  have B : ScaleAtLeast65536 (A 99 R) := (hcLe3 hs.1).exists_model_with_given_periods 99
  have c : lexKey ℝ (Vec2 D.n ℝ) ≤ A 99 R := by
    show Fintype.card (Fin D.n × Unit) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    exact hs.2.1.1.trans (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 99 R)
  obtain ⟨-, w⟩ := real_bounded_witness B c (period_fiber_definable hs) (x := D.y₀) ⟨D.mem, rfl⟩
  have fin : {z ∈ periodPoints2 D.L | N.exceptionRateNNReal D z = N.exceptionRateNNReal D D.y₀}.Finite := PureShimura2.R.finite_fiber2 D.mem
  have k := (w fin.countable).2
  have e : A 5 (A 99 R) = A 104 R := by unfold A; rw [← Function.iterate_add_apply]
  rw [e] at k
  exact k.trans ((K.aLeM g (n := 12) (by norm_num) R).trans ((J.ground_iterate_mono_count g (by norm_num) R).trans l))

end PureShimuraBounds2.ValuationMatrixBounds
