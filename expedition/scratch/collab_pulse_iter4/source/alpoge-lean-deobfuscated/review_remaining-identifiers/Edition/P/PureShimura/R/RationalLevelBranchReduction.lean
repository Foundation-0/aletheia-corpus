/- Reading edition
Reduces the branch statement for a rational parameter q by choosing level data from its
numerator and denominator and splitting into cases.
-/

import P.PureShimura.H.HolomorphicPeriodDeterminants
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.P.PeriodMapEffectiveStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open EntrywiseAnalyticAt.P (channelSide rebased_domain_eq nsmul_eq_zero_of_mem_kernel blockMinGram_pos2 base_point_mem_domain det_lift_mul_gram degree4 E blockMinGram_eq liftToGenericFiber)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x x' y v : Vec2 D.n ℝ} {ξ : Vec2 D.n ℂ}
variable (h : ApproximableFamily D l r τ B q)
include h
omit h in
theorem rational_level_branch_reduction (k : ModelDimensionFormula) : periodImagDetFactorIdentity := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (IsTrivialOn D (realSquareMatrix l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (HasLocalProductExpansion.holomorphic D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := hKer h k (conjugateTauMatrix (τ y))
  have hPointwiseSpec := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(blockMinGram D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.idx5 (tensor2 D y) x ^ p,
    EntrywiseAnalyticAt.P.holomorphic_div_pow ((HasLocalProductExpansion.holomorphic D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((HasLocalProductExpansion.holomorphic D).pow_mem f1 b)) (hVarMem _) hPointwiseSpec p, fun x hx => ?_⟩
  obtain ⟨ρ, hRhoSpec, -, n1, hRhoEq⟩ := exists_scale_relating_det_and_gram h hx hy
  have hDetPos := (signMatrix h hy).2.det_pos
  have hYCondition := fourPermutations hy.1
  have hNormPos := norm_pos_iff.2 (hPointwiseSpec x hx.1)
  replace hRhoEq := congrArg (· ^ b) hRhoEq
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast hRhoSpec.le, e, Real.rpow_natCast] at n1 hRhoEq
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.idx5 (tensor2 D y) x‖ ^ 2) ^ p * hRhoEq - (‖(τ x - conjugateTauMatrix (τ y)).det‖ ^ 2) ^ b * n1
variable (k : ModelDimensionFormula) {𝒥 : Vec2 D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.IsHolomorphicAtIdentity 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ‖𝒥 y‖ ^ 2 * blockMinGram D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
include k a
end PureShimura2.SubdataAndModularForms.R
