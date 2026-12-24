/- Reading edition
Shows that a ring automorphism of ℂ fixing every element of a set S also fixes the field
ℚ(S), and uses such invariance to assemble canonical height agreement from many structural
hypotheses.
-/

import P.SpecialPoints.A.ArithmeticBoundsForCommutingProjectors
import P.PureShimura.S.SingletonTagTransferAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.ThetaNormalization2
open PureShimura2 PureShimuraBounds2.K
theorem fixed_on_adjoin_of_fixed_on_set (σ : ℂ ≃+* ℂ) {S : Set ℂ} (h : ∀ z ∈ S, σ z = z) {z} (m : z ∈ IntermediateField.adjoin ℚ S) : σ z = z := by
  induction m using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact map_ratCast σ x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem exists_galois_fixed_generator {b : ℕ} (h : ScaleAtLeast65536 b) : ∃ ζ, flagWeightsSatisfy (A 1 b) ζ ∧ IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ ↔ IsTrivialOn b σ := by
  obtain ⟨-, -, ζ, a, i, e, -⟩ := everyAtom.kerFixedField b {z | flagWeightsSatisfy b z} h fun _ => id
  exact ⟨ζ, a, (i.tower_top (A := ℚ)).isAlgebraic, fun σ => ⟨fun s z m => fixed_on_adjoin_of_fixed_on_set σ (S := {ζ}) (fun x (q : x = ζ) => q ▸ s)
    (e.ge (IntermediateField.subset_adjoin _ _ m)), fun s => fixed_on_adjoin_of_fixed_on_set σ s (e.le (IntermediateField.mem_adjoin_simple_self _ _))⟩⟩
theorem evaluation_eq_and_mem_of_height_bounds (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hcLe2 : scaleFactor5.torsionLevelFromThreeBounds) (hBlockEnd : scaleFactor5.ConjugationDataLaws) (it : scaleFactor5.ChartAnalyticityLaws) (haStep : EntrywiseAnalyticAt.automorphicFormsClosure) (c2 : PureShimura2.F.hTwoLeC) (un : scaleFactor5.PolyGrowthCongruentIsUnipotent) (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer)
    (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (minLie : PureShimura2.F.MinimalLieDomainProperties) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (rowSchedule : scaleFactor5.RationalProjection2.spanCondition) (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (flip_conjugate_holds : scaleFactor5.CompactProjectionLaws) (el : scaleFactor5.SpecialPointStructure2) (fx : scaleFactor5.CommutationCriterion)
    (slotDegree : scaleFactor5.LiftingStatement3) (ignoreExtra : scaleFactor5.ContinuationAlongContractible) (hDistLe6 : scaleFactor5.TraceBallsContractibleAndCovering) (shiftedCoordEval : scaleFactor5.discLiftingCriterion) (hk : scaleFactor5.LevelTransport) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : GaloisDescentProperty F := fun D R q K Y T => by
  obtain ⟨e, he, -⟩ := hIdempotentExists D
  obtain ⟨N₀, n0, n1, mk⟩ := exists_normalizing_level overflow_le_bucket_capacity rowSchedule hIdempotentExists flip_conjugate_holds el fx slotDegree minLie frameworkInput (isBoundedDatum_mono3 q.sd (le_apply_of_ground_relation g R))
    (q.gen R le_rfl 3 ⟨three_pos, dvd_rfl, le_trans (by norm_num) q.sd.1⟩) he
  have fr : ∀ M, F R ≤ F (max R (N₀ * M)) := fun M => g.mono (le_max_left _ _)
  choose ζ hOneLeZ2 dvd_of_hat_eq_zero hSpec45 using fun M => exists_galois_fixed_generator (b := F (max R (N₀ * M))) (q.sd.1.trans ((le_apply_of_ground_relation g R).trans (fr M)))
  obtain ⟨C, c1, hCBound, hCAux, hCTail⟩ := scaleFactor5.ChartAssembly.Assembly8.exists_transfer_with_singleton_tags (K := K) (Y := Y) cn hcLe2 hBlockEnd it haStep c2 un finiteIndex overflow_le_bucket_capacity rowSchedule hIdempotentExists flip_conjugate_holds el ignoreExtra hDistLe6 shiftedCoordEval hk he n0 mk ζ
    fun M a b => ⟨dvd_of_hat_eq_zero M, fun σ s => have f := (hSpec45 M σ).1 s
      ⟨(hSpec45 3 σ).2 fun z m => f z (weight_mono4 m (g.mono (max_le_max_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd a b))))),
        fun i j => f _ (weight_mono4 (P.height_bound_map Complex.ofRealHom (projector_entry_bound_over_field q.sd Complex.ofRealHom (scaleFactor5.ProjectionLimits.slotOf flip_conjugate_holds he) i j))
          (((ack_iterate_mono_index2 (by omega) R).trans (g.le R)).trans (fr M))),
        T _ (le_max_left _ _) _ ⟨mul_pos n0 a, b.mul_left _, le_max_right _ _⟩ σ f⟩⟩
  refine ⟨C, c1, hCBound, fun B l M m => ⟨hCAux ▸ weight_mono4 (hOneLeZ2 M) ?_, hCTail M m.1 m.2.1⟩⟩
  have a1 : ∀ x, A 1 x ≤ F x := fun x => (ack_iterate_mono_index2 (by omega) x).trans (g.le x)
  have a2 : N₀ ≤ F (F B) := n1.trans (((ack_iterate_mono_index2 (by omega) _).trans (g.le _)).trans (g.mono (g.mono l)))
  have a3 : B ≤ F (F B) := (le_apply_of_ground_relation g _).trans (le_apply_of_ground_relation g _)
  have hFFSqLe : F (F B) * F (F B) ≤ F (F (F B)) := le_trans (by
    rw [← sq]; exact (Nat.pow_le_pow_left (Nat.le_add_right _ 3) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))) ((ack_iterate_le _).trans (a1 _))
  exact (a1 _).trans ((g.mono (g.mono (max_le (l.trans (a3.trans (le_apply_of_ground_relation g _))) ((Nat.mul_le_mul a2 (m.2.2.trans a3)).trans hFFSqLe)))).trans
    (ground_iterate_mono_index g (j := 5) (k := 99) (by omega) B))

end PureShimuraBounds2.ThetaCoordinateBounds.ThetaNormalization2
