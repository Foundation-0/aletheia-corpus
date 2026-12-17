/- Reading edition
Uses envelope and asymptotic truncation estimates to prove that local place embeddings
preserve joins of adapted filtration steps and equate growth rates of disjoint-copy powers
with list sums.
-/

module
public import P.Auxiliary.L.LocalPrimeRealizationEquivariance
import P.Auxiliary.E.EnvelopesOfFiltrationsInClosedTheories
import P.Auxiliary.C.ColumnSpanFiltration
import P.Auxiliary.S.SchemeComparisonAndShiftedUnitLimits
import P.Auxiliary.B.BlockExpressionsAndShiftOverlapLimits
import P.Auxiliary.A.AsymptoticRelationalDefect

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Full2

private theorem J_scheme_eq_firstMoment_sup (Z : Full2) {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) (β β' : ℝ) :
    Z.J (PathScheme.shiftedPair x β x' β') = ((Z.F x).translate2 β ⊔ (Z.F x').translate2 β').mean2 := by
  have hFalseWitness : HasStandardBasisColumns (PathScheme.shiftedPair x β x' β').v := fun _ => ⟨false, fun _ => by simp [PathScheme.shiftedPair]⟩
  rw [← Z.rep.deg _ (PathScheme.admissible_weighted_pair hx hx' β β'), integrated_column_dimension_eq_integral, column_integral_eq_translate Z.rep.mass hFalseWitness,
    firstMoment_eq_columnSpanFiltration Z.rep.mass hFalseWitness]
  congr 1 with b
  simp [columnSpanFiltration_step, columnSpan, iSup_bool_eq, PathScheme.shiftedPair, SubmoduleModel.Sub.mapVector_one, sup_comm]

namespace Local2
variable {Z : Full2} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)
include hℓ

private theorem placeEmbedding_isEnvelope {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) : D.placeEmbedding.IsFiltrationLift (Z.F x) (D.R.U x) := by
  simpa only [PlaceEmbedding.IsFiltrationLift, D.place_step_eq x _ hx] using
    D.R.isClosedLUB_shifted_upper_rays chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff (Z.adapted_delta_condition_of_realization hℓ D.R) hx

private theorem measure_sup_shift_eq {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) (β β' : ℝ) :
    D.R.T.toMeasuredLattice.volume3 (D.R.T.scale2 (-β) (D.R.U x) ⊔ D.R.T.scale2 (-β') (D.R.U x')) =
      ((Z.F x).translate2 β ⊔ (Z.F x').translate2 β').mean2 := by
  rw [← J_scheme_eq_firstMoment_sup Z hx hx', Z.model.nestedBound_self.additionLawsExistIff.weighted_pair_eq_tower_add hx hx', ← Z.tower_value_eq_hinge hℓ D.R hx hx',
    ← (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff.weighted_pair_eq_tower_add hx hx', ← D.R.value _ (PathScheme.admissible_weighted_pair hx hx' β β'),
    SubmoduleModel.Sub.span_bool_eq_sup]
  simp [PathScheme.shiftedPair, SubmoduleModel.Sub.mapVector_one]

private theorem frobeniusLift_sup_le {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) (b b' t : ℝ) :
    D.placeEmbedding.placeImage ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.truncatedScaledSub x b t ⊔ D.R.truncatedScaledSub x' b' t := by
  obtain ⟨ξ, hXiCoeEqExp⟩ : ∃ ξ : ℝ≥0, (ξ : ℝ) = Real.exp t := ⟨⟨_, (Real.exp_pos t).le⟩, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hXiCoeEqExp]
    positivity
  have step_eq : ∀ {z : PartitionPath CoordSlot}, z.IsFinitelyAdapted → ∀ c,
      (Z.F (z.rescaleTime (Real.exp t))).step (Real.exp t * c) = (Z.F z).step c := fun hz c => by
    rw [← hXiCoeEqExp, Z.rep.scale_eq_smul chainClosure_reachable Z.model hz hξ, Filtration2.smul_step_of_ne_zero hξ,
      mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hξ)]
  have hX := chainClosure_reachable.scale hx (Real.exp_pos t)
  have hX' := chainClosure_reachable.scale hx' (Real.exp_pos t)
  have h := ((placeEmbedding_isEnvelope hℓ D hX).translate2 (-(Real.exp t * b))).lift_sup_steps_zero_le_sup_inf_origin Z.rep.mass
    ((placeEmbedding_isEnvelope hℓ D hX').translate2 (-(Real.exp t * b'))) (measure_sup_shift_eq hℓ D hX hX' _ _).ge
  simp only [Filtration2.step_translate, zero_sub, neg_neg, step_eq hx, step_eq hx'] at h
  exact h.trans (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)

private theorem adapted_path_eventual_comparison {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (b φ : ℝ) :
    D.R.T.toMeasuredSystem.ControlledApprox atTop (D.R.truncatedScaledSub x b) fun _ => D.R.T.joinShiftedUnit φ (D.R.upperRay x b) := by
  exact (Closed2.closedInf_antitone_tendsto (fun t => (D.R.T.C Unit).inf_mem
      (Closed2.pow_unit D.R.T.o ▸ Closed2.base_pow_mem_closed)
      (D.R.T.tensorPow_mem _ _ (D.R.mem _ (chainClosure_reachable.scale hx (Real.exp_pos t)))))
    (D.R.antitone_ray_approx chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff
    (Z.adapted_delta_condition_of_realization hℓ D.R) hx b)).2 φ

theorem frobeniusLift_sup_eq {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) (b b' : ℝ) :
    D.placeEmbedding.placeImage ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.placeEmbedding.placeImage ((Z.F x).step b) ⊔ D.placeEmbedding.placeImage ((Z.F x').step b') := by
  refine le_antisymm ?_ (D.placeEmbedding.placeImage.monotone.le_map_sup _ _)
  rw [D.place_step_eq x b hx, D.place_step_eq x' b' hx']
  have hAdaptedMemC : ∀ {z : PartitionPath CoordSlot}, z.IsFinitelyAdapted → ∀ c, D.R.upperRay z c ∈ D.R.T.C Unit := fun hz c =>
    (D.R.upper_ray_saturated_and_growth chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff (Z.adapted_delta_condition_of_realization hℓ D.R) hz c).1.1
  refine Closed2.le_of_le_joinShiftedUnit (D.placeEmbedding.pure _).1.1 ((D.R.T.C Unit).sup_mem (hAdaptedMemC hx b) (hAdaptedMemC hx' b'))
    fun φ => StrictMeasuredSystem.le_of_asymptotic_const D.R.T.toStrictMeasuredSystem (l := atTop)
      (((adapted_path_eventual_comparison hℓ D hx b φ).sup2 (adapted_path_eventual_comparison hℓ D hx' b' φ)).mono
    (.of_forall (frobeniusLift_sup_le hℓ D hx hx' b b'))
    (.of_forall fun _ => (sup_sup_distrib_right _ _ _).ge))

theorem growthRate_span_pow_eq_listSum {m : ℕ} (c : DisjointCopySystem m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → PartitionPath CoordSlot) (a : κ → ℝ) (h : ∀ i j, (x i j).AdaptedTo (c.I j)) :
    D.R.T.growthRate (SubmoduleModel.Sub.columnImageSpan v fun i => D.R.upperRay (c.pow (x i)) (a i)) =
      D.R.T.growthRate (SubmoduleModel.Sub.columnImageSpan v fun i => D.R.upperRay (PartitionPath.listSum2 (List.ofFn (x i))) (a i)) := by
  let x₀ : Option κ → PartitionPath CoordSlot :=
      fun o => o.elim PartitionPath.zeroPath fun i => PartitionPath.listSum2 (List.ofFn (x i))
  let x₁ : Option κ → PartitionPath CoordSlot := fun o => o.elim PartitionPath.zeroPath fun i => c.pow (x i)
  have key := D.R.ray_span_shift_overlap_scale chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff
    (Z.adapted_delta_condition_of_realization hℓ D.R) x₀ x₁ (fun o => o.rec chainClosure_reachable.zero fun i => (c.finite_support_pow_and_list_sum (h i)).2)
    (fun o => o.rec chainClosure_reachable.zero fun i => (c.finite_support_pow_and_list_sum (h i)).1) ⟨none, rfl, rfl⟩ 1 one_pos
    ?_ v some a zero_le_one
  · simp only [one_mul] at key
    exact key
  intro ρ' κ' _ _ _ v' a' ξ β hξ hv'
  let y : κ' → Fin m → PartitionPath CoordSlot := fun i j => ((a' i).elim PartitionPath.zeroPath fun k => x k j).rescaleTime (ξ i)
  have hy : ∀ i j, (y i j).AdaptedTo (c.I j) := fun i j => by
    refine .rescaleTime ?_ (hξ i)
    cases a' i
    exacts [PartitionPath.topPath_adapted, h _ j]
  have e : ∀ i, (x₁ (a' i)).rescaleTime (ξ i) = c.pow (y i) ∧
      (x₀ (a' i)).rescaleTime (ξ i) = PartitionPath.listSum2 (List.ofFn (y i)) := fun i => by
    simp only [x₀, x₁, y]
    cases a' i <;>
      simp only [Option.elim, PartitionPath.scale_zero2 (hξ i), c.pow_and_list_sum_zero, c.pow_and_list_sum_scale (hξ i),
        and_self]
  simpa only [one_mul, e] using Z.hPrimeDelta ℓ hℓ c v' y β hv' hy
end Local2
end Full2

end AuxiliaryTheory
