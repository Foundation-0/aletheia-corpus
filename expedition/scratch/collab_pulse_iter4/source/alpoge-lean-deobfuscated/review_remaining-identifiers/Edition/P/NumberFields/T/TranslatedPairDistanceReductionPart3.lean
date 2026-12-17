/- Reading edition
Combines translated annihilator inclusions, dimension identities and weighted simplex
estimates to establish the reduction for translated pair distances.
-/

import P.NumberFields.W.WittDualityAndLatticeComparisonReductionsPart3

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate ArithmeticCore.E.UniformDimensionBounds
open FiniteRankModel SubmoduleModel
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AffineWeightedSystem dep)

private theorem graded_piece_bound_of_dual_weight {t : WittPolynomials.CoordIndex dep → ℕ} {C₀ : ℝ} (h : S.GoodDegreeBlock t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : WittPolynomials.CoordIndex dep → ResidueClosureWittVectors S.p) (T : Finset ι)
    (hSumLe43 : ∀ d (c : ℝ), c ≤ ∑ β ∈ coordinatesOverSlots dep T, (S.P.A + S.P.Δ - 3 - AuxiliaryEstimate.rescaledCoord S.p (coordLevel dep) S.liftDepth d β) →
      (S.m.a.G.sub2 {d}).mapEnd (evaluate2 S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : WittPolynomials.WittMultiIndex dep}
    (ha : WittPolynomials.dualIndexWeight S.p (WittPolynomials.indicatorWeight2 T) a ≤
      θ - 3 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) {J : S.m.N.toSubmoduleModel.endomorphismAlgebra}
    (hIndexJ : J ∈ WittPolynomials.gradedPiece S.p (PrimeFieldClosure2 S.p) (dep := WittPolynomials.slotLengths dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.liftDepth + β.1.2)) :
    (S.degreeBlockSubspace t).mapEnd (WittPolynomials.val (dep := WittPolynomials.slotLengths dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((coordinatesOverSlots dep T).card * S.P.A - θ)) := by
  rw [Sub.mapEnd_mul, Sub.mapEnd_mul]
  refine (Sub.map_end_mono _ ((Sub.map_end_mono J (S.rho_monomial_map_le_weight_blocks a t)).trans (S.graded_piece_shift_bound hIndexJ _))).trans ?_
  refine S.m.a.G.endoMap_sub_le_sup ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine hSumLe43 _ _ ?_
  have hUniformLower : ∀ β ∈ coordinatesOverSlots dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.rescaledCoord (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.liftDepth + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (WeightedRegionComparison.prime_cast_pos S) _)).2 (by exact_mod_cast hw β)
    linarith [WeightedRegionComparison.rescaledCoord_add S d w β, (WeightedRegionComparison.rescaledCoord_bounds_of_mem h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum hUniformLower)
  rw [← hs, WeightedRegionComparison.weighted_degree_eq_sum] at ha
  simp only [← WeightedRegionComparison.rat_indicator_eq_indicator_weight, WeightedRegionComparison.sum_indicator_mul_eq] at ha
  have card : ((coordinatesOverSlots dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WittPolynomials.CoordIndex dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.eight_le_delta]) (by linarith [S.eight_le_delta])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem mul_dual_weight_le_polys_mapping_into {t : WittPolynomials.CoordIndex dep → ℕ} {C₀ : ℝ} (h : S.GoodDegreeBlock t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : WittPolynomials.CoordIndex dep → ResidueClosureWittVectors S.p} {e : WittPolynomials.CoordPolynomial (PrimeFieldClosure S.p) dep}
    (T : Finset ι) (θ : ℝ) (hLim3 : HasGradedWittApproximation S.liftDepth S.m.a.T S.h.ϱ e x)
    (hSumLe43 : ∀ d (c : ℝ), c ≤ ∑ β ∈ coordinatesOverSlots dep T, (S.P.A + S.P.Δ - 3 - AuxiliaryEstimate.rescaledCoord S.p (coordLevel dep) S.liftDepth d β) →
      (S.m.a.G.sub2 {d}).mapEnd (evaluate2 S.m.a.T x) ≤ S.m.lift (Y c)) :
    (WittPolynomials.dualWeightLE S.p dep (PrimeFieldClosure2 S.p) (WittPolynomials.indicatorWeight2 T)
        (θ - 3 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)).map (LinearMap.mulLeft (PrimeFieldClosure2 S.p) e) ≤
      WeightedRegionComparison.polysMappingInto S t (S.m.lift (S.X.M S.P ⊓ Y ((coordinatesOverSlots dep T).card * S.P.A - θ) ⊔ S.X.exceptionalCell S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (WeightedRegionComparison.restrict_support_le_of_monomials fun a ha => ?_)
  obtain ⟨J, hIndexJ, err⟩ := hLim3
  have main := (graded_piece_bound_of_dual_weight S h x T hSumLe43 ha hIndexJ).trans (WeightedRegionComparison.lift_le_lift_inf_sup _)
  have small := (WeightedRegionComparison.graded_piece_map_le err ((S.degreeBlockSubspace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((coordinatesOverSlots dep T).card * S.P.A - θ) ⊔ S.X.exceptionalCell S.P))
  rw [← Sub.mapEnd_mul] at small
  have total := (Sub.mapEnd_add_le _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

private theorem partner_annihilator_le_block_relation {t : WittPolynomials.CoordIndex dep → ℕ} {C₀ : ℝ} (h : S.GoodDegreeBlock t C₀) {y : ι → ResidueClosureWittVectors S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : TranslatedFiltrationData S y T Y) (θ : ℝ) :
    S.partner t (WittPolynomials.truncatedAnnihilator S.p dep (PrimeFieldClosure S.p) S.P.N (WittPolynomials.translatedWeightAbove dep (PrimeFieldClosure S.p) y (WittPolynomials.indicatorWeight2 T)
        (θ - 3 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ))) ≤
      S.blockRelationSpace t (S.X.M S.P ⊓ Y ((coordinatesOverSlots dep T).card * S.P.A - θ) ⊔ S.X.exceptionalCell S.P) := by
  obtain ⟨x, e, map_mul_dualWeightLE_eq_annihilator, tr, mv⟩ := hY.move
  rw [← map_mul_dualWeightLE_eq_annihilator.2 _ S.size_le_prime]
  refine tensorSpan2_le_iff.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.mapVector_le_slice_of_image_le h φ le_sup_right (mul_dual_weight_le_polys_mapping_into S h T θ tr mv hφ)

private theorem translated_annihilator_mono {y : ι → ResidueClosureWittVectors S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : TranslatedFiltrationData S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') :
    WittPolynomials.truncatedAnnihilator S.p dep (PrimeFieldClosure S.p) S.P.N (WittPolynomials.translatedWeightAbove dep (PrimeFieldClosure S.p) y (WittPolynomials.indicatorWeight2 T) θ) ≤
      WittPolynomials.truncatedAnnihilator S.p dep (PrimeFieldClosure S.p) S.P.N (WittPolynomials.translatedWeightAbove dep (PrimeFieldClosure S.p) y (WittPolynomials.indicatorWeight2 T) θ') := by
  obtain ⟨x, e, map_mul_dualWeightLE_eq_annihilator, -⟩ := hY.move
  rw [← map_mul_dualWeightLE_eq_annihilator.2 _ S.size_le_prime, ← map_mul_dualWeightLE_eq_annihilator.2 _ S.size_le_prime]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))

private theorem translated_annihilator_finrank_eq (y : ι → ResidueClosureWittVectors S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (PrimeFieldClosure2 S.p) (WittPolynomials.truncatedAnnihilator S.p dep (PrimeFieldClosure S.p) S.P.N
        (WittPolynomials.translatedWeightAbove dep (PrimeFieldClosure S.p) y (WittPolynomials.indicatorWeight2 T) θ)) : ℝ) =
      WeightedRegionComparison.weightedLatticeCount S (fun β => finsetIndicator (coordinatesOverSlots dep T) β) θ := by
  rw [WittPolynomials.finrank_annihilator_vanishing, WeightedRegionComparison.weightedLatticeCount]
  simp only [WeightedRegionComparison.rat_indicator_eq_indicator_weight]
  exact congrArg (fun s : Set (WittPolynomials.WittMultiIndex dep) => (s.ncard : ℝ))
    (Set.ext fun a => (WeightedRegionComparison.mem_latticePoints_iff_weight_bounds S _ θ a).symm)

private theorem translated_dim_gain_le_simplex {y : ι → ResidueClosureWittVectors S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : TranslatedFiltrationData S y T Y)
    (θ : ℝ) : relativeDimension (S.X.M S.P ⊓ Y ((coordinatesOverSlots dep T).card * S.P.A - θ) ⊔ S.X.exceptionalCell S.P) - relativeDimension (S.X.exceptionalCell S.P) ≤
      (gaussianProductMeasure (coordLevel dep) S.κ).real (S.P.secondCoordSlice (weightedSimplex (fun β => finsetIndicator (coordinatesOverSlots dep T) β)
        (θ + Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact WeightedRegionComparison.dim_indicator_level_gap_le S.X S.P (by linarith [S.eight_le_delta]) _ _ θ

theorem translated_pair_distance_reduction : translatedPairDistanceReduction := by
  intro hInputProp hAuxProp paddedFlagCount ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := WeightedRegionComparison.admissible_indicator_of_nonempty hT
  have wide : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ with hThetaCondition
  set Z := S.X.M S.P ⊓ Y ((coordinatesOverSlots dep T).card * S.P.A - θ) ⊔ S.X.exceptionalCell S.P with hDataZ
  set b := fun c : ℝ => WittPolynomials.truncatedAnnihilator S.p dep (PrimeFieldClosure S.p) S.P.N
    (WittPolynomials.translatedWeightAbove dep (PrimeFieldClosure S.p) y (WittPolynomials.indicatorWeight2 T) c) with hb
  have below : S.partner t (b θ') ≤ S.blockRelationSpace t Z := partner_annihilator_le_block_relation S h hY θ
  have hPartnerLe : S.partner t (b θ') ≤ S.partner t (b θ) :=
    WeightedRegionComparison.partner_mono S t (translated_annihilator_mono S hY (show θ' ≤ θ by linarith))
  have hPartnerRel := ValuedLattice.valDist_triangle (S.blockRelationSpace t Z) (S.partner t (b θ')) (S.partner t (b θ))
  rw [ValuedLattice.valDist_comm _ (S.partner t (b θ')), ValuedLattice.valDist_of_le below, ValuedLattice.valDist_of_le hPartnerLe] at hPartnerRel
  simp only [val_eq_dim, WeightedRegionComparison.dim_tensor_eq_finrank_mul, hb, translated_annihilator_finrank_eq] at hPartnerRel
  have len := (abs_le.1 (hInputProp dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.exceptional_le_main))).2
  have hYTheta := translated_dim_gain_le_simplex S hY θ
  have flat := (abs_le.1 (WeightedRegionComparison.measure_real_near_const_density S (fun β => finsetIndicator (coordinatesOverSlots dep T) β)
    (θ + Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ))).2
  have cut := (WeightedRegionComparison.region_mass_mono S _ (c := θ + Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (hAuxProp dep S _ θ' hτ)
  have low := WeightedRegionComparison.region_mass_le_count_mul_dim h hτ θ'
  have high := paddedFlagCount dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : expandedGrowthError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P = combinedError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P +
      20 * (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * S.P.ε * S.X.relativeMass S.P + eightBTimesGrowth (coordIndexCard dep) * S.P.ε * S.X.relativeMass S.P +
      weightedGrowthError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P + 2 * (2 * |C₀| * S.P.ε * S.X.relativeMass S.P) := by
    simp only [expandedGrowthError, ArithmeticCore.E.UniformDimensionBounds.coordIndexCard]; ring
  show _ ≤ expandedGrowthError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P
  rw [split]
  linarith

end ArithmeticCore.NumberFields
