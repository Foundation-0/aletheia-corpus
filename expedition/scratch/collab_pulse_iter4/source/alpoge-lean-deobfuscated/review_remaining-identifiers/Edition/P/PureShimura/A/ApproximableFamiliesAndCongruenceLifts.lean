/- Reading edition
Gives monotonicity of approximable families in the denominator bound, intersects
finite-index subgroups with multiplied index bounds, lifts congruence subgroups to
symplectic matrices compatible with the period map, and transfers holomorphy.
-/

import P.PureShimura.S.SiegelLatticeDeterminantInvariance
import P.PureShimura.R.RationalMatrixCastsAndReductionCounting
import P.PureShimura.G.GradedAutomorphicFunctionAlgebra
import P.Siegel.E.ExistenceOfLevelStructures
import P.Siegel.N.NonexplicitPairingBoxLowerBound

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3
set_option pp.maxSteps 90
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix Complex
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient toR IsInfinitesimallySymplectic complex_structure_properties gram_bounds extendModuli thetaConstantAtLevel)
open W (realSquareMatrix reindexRat IsTrivialOn norm2 isIrreducibleDatum)
open EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
open EntrywiseAnalyticAt.P (integral_automorph_props)
open R (rhoLinear rho_linear_apply)
open H (idealUnit combinedVector G slashAction2 nilpotentExp blockMinGram_pos hTrivial)
open N (movesTo)
open ModularFunctionBounds.GradedRelations (mem_coefficientSpace_iff2 isAut_unipotent_real)
open scoped N.NilpotentOrbitDegeneration
variable {D : Datum2} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y : Vec2 D.n ℝ} {𝒥 f : Vec2 D.n ℝ → ℂ}
  {Γ : Subgroup (IntGL D.n)} {S : Matrix (SymplecticIndex g) (Fin g) ℝ}

theorem reindex_one2 {n : ℕ} (v : Vec2 n ℝ) : reindexRat 1 v = v := (congrArg (· *ᵥ v) L.realMatrix_one).trans (one_mulVec v)
theorem mem_trivialOn_one (m : y ∈ D.X) : y ∈ IsTrivialOn D (realSquareMatrix 1) := ⟨m, reindex_one2 y⟩
theorem norm_mul_pow_le {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) (c : ℂ) (n : ℕ) : ‖c‖ * ‖v‖ ^ n ≤ ‖fun i => c * v i ^ n‖ := by
  obtain ⟨i, h⟩ := Finite.exists_max fun i => ‖v i‖
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [norm_mul, norm_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem approximable_mono_bound {l : SquareMatrix D.n ℚ} {B' : ℕ} (h : ApproximableFamily D l r τ B q) (a : B ≤ B') : ApproximableFamily D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, ModularFunctionBounds.GaloisTransferData.denomBound_mono h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.lieCenter.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.trace_height_bound y m v e).imp_right fun b z => (b z).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (ModularFunctionBounds.GaloisTransferData.domainPairMatrix_nonneg m.1 v))⟩
theorem gradingRep_inf_mul {Γ' : Subgroup (IntGL D.n)} {Y' : ℕ} (L : GradingRep D Γ Y) (L' : GradingRep D Γ' Y') : GradingRep D (Γ ⊓ Γ') (Y * Y') :=
  ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L'.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul L.2.2 L'.2.2)⟩
theorem grading_rep (hDistLe6 : Siegel2.ThetaBaseExistence) (gatherAt : Siegel2.AdaptedPolynomialBasis) : Siegel2.FrobeniusGradingExists := Siegel2.level_structure_existence hDistLe6 gatherAt Siegel2.translation_rules_hold
theorem exists_congruence_subgroup_lift (up : CongruenceLiftOfLevel) (s : isIrreducibleDatum D) (h : ApproximableFamily D 1 r τ B q) {N : ℕ} (n : 0 < N) : ∃ Γ Y, GradingRep D Γ Y ∧ ∀ γ ∈ Γ, ∃ δ : Siegel2.SubFamily g,
    Siegel2.CongruentMod N δ.1 1 ∧ ∀ y ∈ D.X, τ (act2 γ y) = Siegel2.act2 δ.1 (τ y) := by
  obtain ⟨c, up⟩ := up D.n g q
  have l : B ≤ B + (killingMatrix2 D.L ℤ).det.natAbs := Nat.le_add_right _ _
  exact (up D 1 r τ (B + (killingMatrix2 D.L ℤ).det.natAbs) le_rfl s ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (Nat.le_add_left _ _))) (approximable_mono_bound h l) rfl N n).imp fun _ a => ⟨_, a⟩

variable (h : ApproximableFamily D 1 r τ B q)
include h
theorem periodPoint_mem_siegel (m : y ∈ D.X) : τ y ∈ siegelProof g := R.signMatrix h (mem_trivialOn_one m)
variable (exceptionRateNNReal : thetaChar D 1 τ p b 𝒥)
include exceptionRateNNReal
theorem holomorphic_comp_period_map {u : CoordinateFamily g → ℂ} (a : Siegel2.IsHolomorphicOnSiegel u) : D.IsHolomorphicAtIdentity fun y => u (τ y) := by
  choose f f1 f2 using exceptionRateNNReal.holomorphic.2
  choose φ p1 p2 using f1
  have e : ∀ y ∈ D.X, τ y = of fun i j => φ i j (D.co D.y₀ y) := fun y m => Matrix.ext fun i j => (f2 i j y (mem_trivialOn_one m)).trans (p2 i j y m)
  exact ⟨_, DifferentiableOn.comp a (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (p1 i))
    (Set.forall_mem_image.2 fun y m => Set.mem_of_eq_of_mem (e y m).symm (periodPoint_mem_siegel h m)), fun y m => congrArg u (e y m)⟩

end PureShimura2.SubdataAndModularForms.U
