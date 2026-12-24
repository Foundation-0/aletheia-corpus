/- Reading edition
Uses graded family counts and leading coefficient dimension sums to obtain general
position, then combines period counts and lift estimates to bound block relation
dimensions.
-/

import P.Arithmetic.U.UniformDimensionComparisonStatementsPart2
import P.CoordinateModels.G.GradedAveragingLayerBands
import P.Auxiliary.R.RelativeSizeCalculusDimension
import P.CoordinateModels.M.MatrixImageDimensionGains

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.UniformDimensionBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

namespace GeneralPositionEstimates
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.GradedAveraging
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : AffineWeightedSystem dep)

theorem leading_dim_sub_inf_le_next {t t' : WittPolynomials.CoordIndex dep → ℕ} (ht : t ∈ gradedFamily (clippedFloor S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ gradedFamily (clippedFloor S) (3 * S.P.Δ) S.P.Δ) : size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel) ≤ size2 (S.leadingCoefficientSpace t') := by
  rw [quotient_mem_graded_family_iff (one_le_level_weight S)] at ht ht'
  have pos : ∀ β, 0 < clippedFloor S β := fun β => one_pos.trans_le (one_le_level_weight S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.leadingCoeffSpace_le_intStep t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.sizeCeiling * clippedFloor S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, hundred_delta_le_N S, S.eight_le_delta, show S.P.N ≤ S.sizeCeiling from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.sizeCeiling := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

theorem sum_leading_dim_eq_graded_dim (a : ℝ) :
    ∑ t ∈ gradedFamily (clippedFloor S) a S.P.Δ, size2 (S.leadingCoefficientSpace t) = size2 (S.m.a.G.sub2 (layerBand S a)) := by
  simpa only [top_inf_eq] using (dim_inf_band_eq_sum (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

theorem sum_leading_inf_dim_le : ∑ t ∈ gradedFamily (clippedFloor S) (2 * S.P.Δ) S.P.Δ, size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel) ≤
    5 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) := by
  simp only [inf_comm _ S.monomialKernel]
  rw [← dim_inf_band_eq_sum S.kernel_graded_of_intertwining]
  refine le_trans (dim_mono (inf_le_inf_left _ (S.m.a.G.sub_mono_on_support ?_))) S.kernel
  intro d hd _ β
  linarith [(relative_gain_bounds_of_mem_band hd β).2, hundred_delta_le_N S, S.eight_le_delta, show S.P.N ≤ S.sizeCeiling from Nat.le_ceil _]

theorem graded_family_card_upper {a : ℝ} (ha : 0 ≤ a) : (gradedFamily (clippedFloor S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale := by
  refine (card_box_le (one_le_level_weight S) ha (by linarith [S.eight_le_delta])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (add_pow_le_of_small (by linarith [S.eight_le_delta]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.hundred_le_lam]) (by linarith [hundred_card_eps_add_le_one S, card_mul_epsilon_nonneg S, S.ok.ε_pos])) S.degreeScale_pos.le

theorem graded_family_card_lower {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale ≤
      (gradedFamily (clippedFloor S) a S.P.Δ).card := by
  refine le_trans ?_ (le_card_box (one_le_level_weight S) ha (by linarith [S.eight_le_delta]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (one_sub_mul_pow_le_sub_pow _ (by linarith [S.eight_le_delta]) (by linarith [epsilon_le_one_div_hundred S])
    (by linarith [S.ok.hundred_le_lam])) S.degreeScale_pos.le

theorem exists_good_leading_coefficient_index {η : ℝ} (hη : η = (13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1) * S.P.ε) :
    ∃ t ∈ gradedFamily (clippedFloor S) (2 * S.P.Δ) S.P.Δ, |size2 (S.leadingCoefficientSpace t) - S.P.r / S.degreeScale| ≤ 5 * η * (S.P.r / S.degreeScale) ∧
      size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel) ≤ 5 * η * (S.P.r / S.degreeScale) := by
  have hΔ := S.eight_le_delta
  have hN := hundred_delta_le_N S
  have hb := hundred_card_eps_add_le_one S
  have hb₀ := card_mul_epsilon_nonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale := mul_pos (pow_pos (by linarith) _) S.degreeScale_pos
  have total : S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale * (S.P.r / S.degreeScale) =
      S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) := by field_simp [S.degreeScale_pos.ne']
  have up : 1 + 2 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale) ≤ (gradedFamily (clippedFloor S) a S.P.Δ).card :=
    fun a ha => by linarith [graded_family_card_lower S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine exists_close_with_small_error (T₂ := gradedFamily (clippedFloor S) (3 * S.P.Δ) S.P.Δ) (m := fun t => size2 (S.leadingCoefficientSpace t))
    (k := fun t => size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel)) hV (div_pos S.ok.r_pos S.degreeScale_pos) (by linarith) (by linarith) hε
    (by linarith) (fun _ => dim_nonneg _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => leading_dim_sub_inf_le_next S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [graded_family_card_upper S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, sum_leading_dim_eq_graded_dim, hη]
    exact le_dim_band le_rfl (by linarith)
  · rw [total, sum_leading_dim_eq_graded_dim, hη]
    exact dim_band_le (by linarith) (by linarith)
  · rw [total]
    refine (sum_leading_inf_dim_le S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end GeneralPositionEstimates

theorem exists_general_position : generalPositionStatement := by
  intro ι _ _ dep S _
  show ∃ t, S.GeneralPosition2 t (5 * (13 * (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := GeneralPositionEstimates.exists_good_leading_coefficient_index S rfl
  rw [GradedAveraging.quotient_mem_graded_family_iff (GradedAveraging.one_le_level_weight S)] at ht
  have back : S.degreeScale * (S.P.r / S.degreeScale) = S.P.r := mul_div_cancel₀ _ S.degreeScale_pos.ne'
  have bound : S.degreeScale * (5 * ((13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1) * S.P.ε) * (S.P.r / S.degreeScale)) =
      5 * (13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.degreeScale_pos, back]
    exact mul_le_mul_of_nonneg_left mass S.degreeScale_pos.le
  · exact (mul_le_mul_of_nonneg_left ker S.degreeScale_pos.le).trans_eq bound

section DependencyCounting
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem general_position_constant_nonneg {S : AffineWeightedSystem dep} {t : WittPolynomials.CoordIndex dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition2 t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

theorem lift_dimension_bounds (S : AffineWeightedSystem dep) {Z : S.Ω.Sub Unit} (h : S.X.CoordPolynomial S.P ≤ Z) :
    size2 (Z ⊓ S.X.M S.P) - size2 (S.X.baseKernel S.P) ≤ size2 (S.m.lift Z) ∧
      size2 (S.m.lift Z) ≤ size2 (Z ⊓ S.X.M S.P) - size2 (S.X.baseKernel S.P) + 2 * S.P.ε * S.X.relativeMass S.P := by
  have lower := S.m.lowerBound5 Z
  have upper := S.m.upperBound5 Z
  rw [inf_eq_right.2 (S.baseKernel_le_exceptional.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) ≤ S.P.ε * (2 * S.X.relativeMass S.P) :=
    mul_le_mul (by nlinarith [LatticePointCounting.epsilon_le_one S]) S.box_mass_le_twice_relativeMass
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.eight_le_delta]) _)) hε.le
  exact ⟨lower, by linarith⟩

theorem relative_mass_eq_dim_sub (S : AffineWeightedSystem dep) : S.X.relativeMass S.P = size2 (S.X.M S.P) - size2 (S.X.CoordPolynomial S.P) := by
  rw [GeometricPoint2.relativeMass, ValuedLattice.rel, inf_eq_right.2 S.exceptional_le_main]
  rfl
end DependencyCounting

theorem total_dimension_of_period_count : totalDimensionFromPeriodCount := by
  intro hCount8 ι _ _ dep C₀ S _ t ht
  have count := hCount8 dep
  have hC : 0 ≤ growthBound5 (Fintype.card (WittPolynomials.CoordIndex dep)) := by unfold growthBound5 hPairRel; positivity
  show |Fintype.card (LayeredIndex S.p dep S.P.N) * size2 (S.leadingCoefficientSpace t) - S.X.relativeMass S.P| ≤
    2 * (growthBound5 (Fintype.card (WittPolynomials.CoordIndex dep)) + (1 + growthBound5 (Fintype.card (WittPolynomials.CoordIndex dep))) * |C₀| +
      10 * Fintype.card (WittPolynomials.CoordIndex dep)) * S.P.ε * S.X.relativeMass S.P
  generalize growthBound5 (Fintype.card (WittPolynomials.CoordIndex dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := general_position_constant_nonneg ht
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.relativeMass_simplex_error
  have hPolyBound2 := LatticePointCounting.base_volume_mass_le_two_rel S
  have hε := S.ok.ε_pos
  have hε₁ := LatticePointCounting.epsilon_le_one S
  have hr := S.ok.r_pos
  have hm : 0 ≤ size2 (S.leadingCoefficientSpace t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.card_layeredIndex_eq_ncard_points]
  set V := volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hENonneg : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.degreeScale * size2 (S.leadingCoefficientSpace t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.degreeScale * size2 (S.leadingCoefficientSpace t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.degreeScale * size2 (S.leadingCoefficientSpace t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WittPolynomials.CoordIndex dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WittPolynomials.CoordIndex dep)) * (S.P.ε * (2 * S.X.relativeMass S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPolyBound2 hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have hLowMul := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

theorem codimension_of_inner_count : codimensionFromInnerCount := by
  intro hCount8 ι _ _ dep C₀ S _ t ht
  have count := hCount8 dep
  have hC : 0 ≤ growthTimesEightB (Fintype.card (WittPolynomials.CoordIndex dep)) := by unfold growthTimesEightB hPairRel; positivity
  show size2 (⊤ : S.m.N.Sub Unit) - size2 (((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix ⊔ S.m.lift (S.X.CoordPolynomial S.P) : S.m.N.Sub Unit) ≤
    (2 * (growthTimesEightB (Fintype.card (WittPolynomials.CoordIndex dep)) + 2 * |C₀| + 10 * Fintype.card (WittPolynomials.CoordIndex dep)) + 2) *
      S.P.ε * S.X.relativeMass S.P
  generalize growthTimesEightB (Fintype.card (WittPolynomials.CoordIndex dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := general_position_constant_nonneg ht
  have image := LatticePointCounting.lattice_count_dim_gap_add_le S t ht.high
  have top := (lift_dimension_bounds S (le_top (a := S.X.CoordPolynomial S.P))).2
  have hLift := (lift_dimension_bounds S le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.exceptional_le_main] at hLift
  have l₂ := (abs_le.1 S.relativeMass_simplex_error).2
  have hPolyBound2 := LatticePointCounting.base_volume_mass_le_two_rel S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hDimDiffNonneg : 0 ≤ size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel) := sub_nonneg.2 (dim_strictMono.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.degreeScale * (size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hDimDiffNonneg
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WittPolynomials.CoordIndex dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WittPolynomials.CoordIndex dep)) * (S.P.ε * (2 * S.X.relativeMass S.P)) := by gcongr
  linarith [relative_mass_eq_dim_sub S]

theorem block_dimension_of_total_and_codim : blockDimensionFromTotalAndCodim := by
  intro tot hTotal ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ growthError (coordIndexCard dep) C₀ := by unfold growthError growthTimesEightB hPairRel; positivity
  show |size2 (S.blockRelationSpace t Z) - (size2 Z - size2 (S.X.CoordPolynomial S.P))| ≤ (offsetError (coordIndexCard dep) C₀ + growthError (coordIndexCard dep) C₀ + 2) * S.P.ε * S.X.relativeMass S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have hBound := hTotal dep C₀ S hS t ht
  have hRelation := LatticePointCounting.dim_sup_map_sub_eq S.monomialActionMatrix ((S.leadingCoefficientSpace t).pow _) (S.m.lift Z)
  have below := dim_strictMono.monotone (sup_le_sup_left (S.m.mono hO) (((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix))
  have above := dim_strictMono.monotone (le_top (a := ((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix ⊔ S.m.lift Z))
  obtain ⟨u₁, hLift2⟩ := lift_dimension_bounds S (le_top (a := S.X.CoordPolynomial S.P))
  obtain ⟨z₁, z₂⟩ := lift_dimension_bounds S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ hLift2
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [dim_pow] at hRelation
  have pos : 0 ≤ growthError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.relativeMass_pos.le
  rw [AffineWeightedSystem.blockRelationSpace, abs_le]
  constructor <;> linarith [relative_mass_eq_dim_sub S]

end ArithmeticCore.E.UniformDimensionBounds
