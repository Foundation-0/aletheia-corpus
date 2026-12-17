/- Reading edition
Combines uniform estimates for individual subspaces, paired domains and paired subspaces
to derive a period witness bound and its subsequent consequence.
-/

import P.SpecialPoints.D.DomainBoundTransfer
import P.SpecialPoints.E.EffectiveStabilizerBoundAssembly
import P.PureShimura.A.AckermannEffectiveHeightBounds
import P.PureShimura.E.EffectivePadicCosetAndPrimeBounds
import P.PureShimura.T.TorsionFreeSpectraOfCongruentMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveStabilizerBounds
open PureShimura2 Setup6 EffectiveBounds3 Matrix
open J (le_ground_apply)
section
variable (F : ℕ → ℕ) (S : Scheme2)
def uniformPairedDomainBound : Prop := ∀ D D' R, LatticeExpressionJoinBound.hasBoundedRepresentationData R D → LatticeExpressionJoinBound.hasBoundedRepresentationData R D' → ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → existsBounded (F R') (pairedDomainWitness D D' n j)
def UniformKillingProjectionExponentBound : Prop := ∀ D U R, LatticeExpressionJoinBound.boundedSubspaceWithPrime R D U → existsBounded (F R) (KillingProjectionExponent S D U)
def UniformIndexedPairedTowerBound : Prop := ∀ D D' U U' f R, LatticeExpressionJoinBound.hasBoundedRepresentationData R D → LatticeExpressionJoinBound.boundedSubspaceWithPrime R D U → LatticeExpressionJoinBound.boundedSubspaceWithPrime R D' U' → f ≤ R → existsBounded (F R) (pairedTowerConst S D D' U U' f)
def uniformPairedSubspaceBound : Prop := ∀ D D' U U' R, LatticeExpressionJoinBound.hasBoundedRepresentationData R D → LatticeExpressionJoinBound.hasBoundedRepresentationData R D' → LatticeExpressionJoinBound.boundedSubspaceWithPrime R D U → LatticeExpressionJoinBound.boundedSubspaceWithPrime R D' U' → existsBounded (F R) (pairedSubspaceWitness S D D' U U')
end
variable {F : ℕ → ℕ} {S : Scheme2} {D : Datum2} {R : ℕ}
theorem ad_period_on_grade_two {U} (h : LatticeExpressionJoinBound.boundedSubspaceWithPrime R D U) : isBoundedDatum D R := let ⟨_, _, _, a, _⟩ := h; a.1
theorem derive_uniform_subspace_bound (exists_fourth_roots : X.AbsoluteConstantsBoundedAtLargeScale) (h : SingleTowerConstantBound S) (g : MonotoneWithAckermannLowerBound F) (i : X.transfersDomainBound F S) : UniformKillingProjectionExponentBound (hxPolar F) S := fun D U R s =>
  existsBounded.intStep g 1 99 (h D U _ (exists_fourth_roots _ ((ad_period_on_grade_two s).1.trans (le_ground_apply g R))) (i D U R s))
theorem derive_indexed_subspace_pair_bound (exists_fourth_roots : X.AbsoluteConstantsBoundedAtLargeScale) (h : PairedTowerConstantBound S) (g : MonotoneWithAckermannLowerBound F) (i : X.transfersDomainBound F S) (hDist7 : mainStatement F) : UniformIndexedPairedTowerBound (hxPolar F) S := fun D D' U U' f R c s s' l => by
  obtain ⟨d, -, e⟩ := hDist7 D R _ (hcLe2 c) le_rfl
  obtain ⟨c₀, PP, ⟨-, hRedB⟩, -, hRedLast⟩ := d.red
  exact existsBounded.intStep g 1 99 (h D D' U U' f _ (exists_fourth_roots _ d.hundred_le_lam) (i D U R s) ⟨c.to_combined_input, d.scaleChain, ⟨_, le_rfl, fun x m =>
    let ⟨γ, a, P, p, r⟩ := hRedB x m; ⟨γ, a, fun U N o n => (LinearGroup.EffectiveHeightBounds4.cell_projection_bound_of_effective (hRedLast P p).1 U _ N r o n).2⟩⟩, e⟩ (i D' U' R s') (l.trans (le_ground_apply g R)))
theorem derive_uniform_paired_subspace_bound (h : PairedSubspaceWitnessFromTowerBounds S) (g : MonotoneWithAckermannLowerBound F) (co : uniformPairedDomainBound F) (en : IndexedSchemeStabilizerWitnessBound F S) (is : UniformFirstJointWitnessBound F S) (pl : UniformIndexedPairedTowerBound F S) : uniformPairedSubspaceBound (hxPolar F) S :=
  fun D D' U U' R c c' s s' => by
  obtain ⟨n, l, co⟩ := co D D' R c c'
  obtain ⟨boundN, _, en⟩ : existsBounded (F^[2] R) _ := en D n _ (c.mono (le_ground_apply g R)) l
  obtain ⟨bound, _, is⟩ := existsBounded.up (is D R c) (iterate_le_iterate_of_le32 g R 1 2)
  have : n ≤ F^[2] R := l.trans (iterate_le_iterate_of_le32 g R 1 2)
  have exists_model_with_given_periods : ScaleAtLeast65536 (F^[2] R) := (hcLe2 c).1.trans (iterate_le_iterate_of_le32 g R 0 2)
  have m := iterate_le_iterate_of_le32 g R 0 3
  exact existsBounded.intStep g 4 99 (h D U D' U' _ n boundN bound (exists_model_with_given_periods.trans (iterate_le_iterate_of_le32 g R 2 4)) en is (co _ (F^[3] R) m (st' (j := 9) g 2 3 (by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply segmentProfile exists_model_with_given_periods | apply scale2 exists_model_with_given_periods | apply toPoint2 exists_model_with_given_periods)))
    (pl D D' U U' _ _ (c.mono m) (s.mono m) (s'.mono m) (st' (j := 9) g 2 3 (by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply mu exists_model_with_given_periods | apply scale2 exists_model_with_given_periods | apply toPoint2 exists_model_with_given_periods))))
theorem derive_uniform_period_witness_bound (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (h : PeriodWitnessBoundFromFactorizations S) (g : MonotoneWithAckermannLowerBound F) (em : boundedFactorizationOnMinimalSpaces F) (hSignSq : LatticeExpressionJoinBound.tripleNormLimit F) (hDist7 : mainStatement F) (hm : Ackermann2.UniformHomomorphismBound F S)
    (exceptionRateNNReal : UniformCombinedStabilizerWitnessBound F S) (r1 : UniformKillingProjectionExponentBound F S) (pa : uniformPairedSubspaceBound F S) : X.uniformPeriodWitnessBound (hxPolar F) S := fun D R s => by
  obtain ⟨ι, _, E, α, β, l, a, b⟩ := em D R s
  have m := iterate_le_iterate_of_le32 g R 1 2
  have m' := iterate_le_iterate_of_le32 g R 1 3
  have exists_model_with_given_periods : ScaleAtLeast65536 (F^[2] R) := s.1.trans (iterate_le_iterate_of_le32 g R 0 2)
  refine existsBounded.intStep g 4 99 (h D (F^[2] R) (F^[4] R) ι E α β (fun j => {W | LatticeExpressionJoinBound.boundedSubspaceWithPrime (F^[3] R) (E j) W}) exists_model_with_given_periods (iterate_le_iterate_of_le32 g R 2 4)
    (s.2.1.1.trans (iterate_le_iterate_of_le32 g R 0 2)) (l.trans m) (fun j => ?_) b)
  obtain ⟨a1, c, a2, a3, U₀, u, hJBound⟩ := a j
  have d := hDist7 _ _ _ (hcLe2 c) le_rfl
  refine ⟨⟨⟨a1, U₀, u.to_combined_input, hJBound, ?_, fun γ q o p => ?_⟩, ⟨d.1, d.2.1⟩, hm D _ _ _ (is_bounded_datum_mono3 s (le_ground_apply g R)) (hcLe2 c) a2 a1, exceptionRateNNReal _ _ c⟩,
    LatticeExpressionJoinBound.Condition.mono m a3, fun W w => ⟨r1 _ W _ w, fun j' W' w' => pa _ _ W W' _ (c.mono m') ((a j').2.1.mono m') w w'⟩⟩
  · obtain ⟨N, n⟩ := (overflow_le_bucket_capacity _ U₀ _ (L.compatible_of_admissible ⟨a1.2 _ (mem_connectedComponentIn D.mem), u.2.1.1,
      L.mem_real_span_iff_rho_add_central.2 fun φ => L.functional_comp_realMatrix_mulVec φ (α j) D.y₀ ▸ hJBound _⟩)).1
    exact ((hSignSq _ _ U₀ U₀ ⟨(hcLe2 c).1, (hcLe2 c).2.1⟩).2.2.2 u.1).2.2.2.1 N n
  · have : F^[2] R ≤ F^[2] R := le_rfl
    have y : F^[2] R * F^[2] R ^ 2 ≤ F^[3] R := st' (j := 9) g 2 3 (by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply segmentProfile exists_model_with_given_periods | apply scale2 exists_model_with_given_periods | apply toPoint2 exists_model_with_given_periods)
    refine ⟨le_trans p (Submodule.span_mono fun _ ⟨x, v, e, z⟩ => ⟨x, fun i => e ▸ AlgebraicHeight.of_int_cast_abs_le ((z i).trans (Int.ofNat_le.2 y))
      (le_trans (by decide) (exists_model_with_given_periods.trans (iterate_le_iterate_of_le32 g R 2 3)))⟩), (GeometricPointStabilizers.R.boundedSubspace_map_of_stabilizes (((lv _ 3).1 γ).1 q).1 u.to_combined_input o).1, ?_⟩
    rw [← (Submodule.equivMapOfInjective (castMap2 γ).mulVecLin (Function.LeftInverse.injective (g := (castMap2 γ⁻¹).mulVec) (GeometricPointStabilizers.R.inv_mem3 γ))
      U₀).finrank_eq]
    exact (u.mono m').2.2
theorem uniform_period_consequence2 (p : PadicFrobeniusLift.CoordinateDenominatorBound) (r : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) (exists_fourth_roots : X.AbsoluteConstantsBoundedAtLargeScale) (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (h : X.uniformPeriodWitnessBound F S) : X.uniformPeriodConsequence (hxPolar F) S := fun D R s => by
  have k := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have b := s.1.trans (le_ground_apply g R)
  have exists_model_with_given_periods := s.1
  have := s.2.1.1
  refine ⟨existsBounded.up (h D R s) (iterate_le_iterate_of_le32 g R 1 99), existsBounded.intStep g 1 99 (E.galoisDescent2.exists_algebraic_root_constant b S D k.ζ), existsBounded.intStep g 1 99 (E.galoisDescent2.exists_bounded_constant3 b S D k.r),
    existsBounded.intStep g 0 99 (EffectiveLieBound.exists_conductor_constant exists_model_with_given_periods (exists_fourth_roots R exists_model_with_given_periods).2.1 p (exists_fourth_roots R exists_model_with_given_periods).2.2 r), existsBounded.up (EffectiveLieBound.exists_bounded_polynomial_coset EffectiveLieBound.unipotent_criterion_holds (Fin D.n) 3 _ 1) (st' (j := 9) g 0 99 ?_)⟩
  rw [Fintype.card_fin]
  exact show _ ≤ A 9 R from by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply segmentProfile exists_model_with_given_periods | apply scale2 exists_model_with_given_periods | apply toPoint2 exists_model_with_given_periods
end PureShimuraBounds2.EffectiveStabilizerBounds
