/- Reading edition
Combines theta base existence, adapted polynomial bases, uniform logarithmic exponents,
genus bounds and period map equivariance to prove a polynomial growth bound for
automorphic forms.
-/

import P.PureShimura.G.GrowthClassesForPeriodForms
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.P.PeriodMapEffectiveStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix Complex
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient toR IsInfinitesimallySymplectic complex_structure_properties gram_bounds extendModuli thetaConstantAtLevel)
open W (realSquareMatrix reindexRat IsTrivialOn norm2 isIrreducibleDatum)
open EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
open EntrywiseAnalyticAt.Y (grw transportCuspData chosenPoint_eq rational_action_mul indicatorWeight)
open EntrywiseAnalyticAt.P (integral_automorph_props)
open R (rhoLinear rho_linear_apply)
open H (idealUnit combinedVector G slashAction2 nilpotentExp blockMinGram_pos hTrivial)
open N (movesTo)
open ModularFunctionBounds.GradedRelations (mem_coefficientSpace_iff2 isAut_unipotent_real)
open scoped N.NilpotentOrbitDegeneration
variable {D : Datum2} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y : Vec2 D.n ℝ} {𝒥 f : Vec2 D.n ℝ → ℂ}
  {Γ : Subgroup (IntGL D.n)} {S : Matrix (SymplecticIndex g) (Fin g) ℝ}
variable (h : ApproximableFamily D 1 r τ B q)
include h
variable (exceptionRateNNReal : thetaChar D 1 τ p b 𝒥)
include exceptionRateNNReal
omit h exceptionRateNNReal
theorem automorphic_growth_bound_of_inputs (hDistLe6 : PureShimuraBounds2.WeightedTensor.ThetaBaseExistence) (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (lw : PureShimuraBounds2.WeightedTensor.FrobeniusGradingExists) (red : AdaptedPolynomialBasis) (sg : UniformGenusBound) (up : periodMapEquivariance) : automorphicFormGrowthBound := fun g => (lw g).imp_of_const fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h exceptionRateNNReal => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      mul_eval_mem_polynomialGrowthFunctions h exceptionRateNNReal L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := exists_congruence_subgroup_lift up s h one_pos
  obtain ⟨R, -, hR⟩ := exists_coset_representatives4 (gradingRep_inf_mul L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using chart2 h exceptionRateNNReal L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.level2 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (transportCuspData idealUnit (isAut_unipotent_real z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, hEpsSpec⟩ := exists_lower_upper_bounds L₀
  obtain ⟨C₀, c1, e⟩ := exceptionRateNNReal.norm2
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, hPSpec⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ hPSpec
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, hEpsPrime⟩ := u _ d3.2
  have hS2Apply := (s2 (transportCuspData idealUnit (isAut_unipotent_real d2) a) (act2 δ (act2 γ y)) ⟨t, t0, act2 δ x, Set.mem_image_of_mem _ a2, (EntrywiseAnalyticAt.Y.transport_shift_eq idealUnit (isAut_unipotent_real d2) a _).symm.subst
    (motive := fun Z => D.IsAdjointDomainShift Z _ _) (EntrywiseAnalyticAt.Y.shift_transport_automorph idealUnit (isAut_unipotent_real d2) a _ (a.hCompact2.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have hTraceCong := (hEpsSpec _ (siegel_mem_action ε' (periodPoint_mem_siegel h m))).1 _ (s1 (transportCuspData idealUnit (isAut_unipotent_real d2) a))
  rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, ModularFunctionBounds.GradedRelations.normFromZero_action_eq H.dist_sq_le_of_segment (L.1 d3.1) m ((mem_coefficientSpace_iff2.1 hf).2 _ d3.1 _ m), hEpsPrime y m, H.normFromZero_sq] at hS2Apply
  rw [invariant_under_symplectic L₀ _ (periodPoint_mem_siegel h m)] at hTraceCong
  generalize periodDeterminant (Siegel2.act2 ε'.1 (τ y)) (S (transportCuspData idealUnit (isAut_unipotent_real d2) a)) = w at hS2Apply hTraceCong
  haveI : Nonempty (Siegel2.LayeredIndex g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have hAtM := blockMinGram_pos m
  have n0 := (periodPoint_mem_siegel h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (norm_mul_pow_le (thetaConstantAtLevel M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hAtM (p * k))
  calc _ = ‖f y‖ ^ 2 * blockMinGram D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * blockMinGram D y ^ (p * k) * (nu2 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * blockMinGram D y ^ (p * k) * w ^ (b * k) * (nu2 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (nu2 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right hS2Apply (by rw [nu2]; positivity)
    _ = |C'| * ‖thetaConstantAtLevel M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [nu2]; ring
    _ = _ := by rw [← e y (mem_trivialOn_one m)]; ring⟩
end PureShimura2.SubdataAndModularForms.U
