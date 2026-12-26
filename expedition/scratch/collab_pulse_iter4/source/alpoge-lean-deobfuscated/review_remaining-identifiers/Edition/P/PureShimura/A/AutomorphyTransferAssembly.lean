/- Reading edition
Assembles the automorphy transfer statement from the configuration, model dimension and
theta setup hypotheses, choosing exponents built from the scale denominator, numerator and
a factorial.
-/

import P.PureShimura.R.RationalSubdatumEmbeddings
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitModularApproximationStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.logDisc
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A
open W (FrameworkConditions isIrreducibleDatum IsTrivialOn realSquareMatrix reindexRat)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram ProjectiveThetaImageInvariance domainActionMatrix)
open EntrywiseAnalyticAt.P (base_point_mem_domain)
open Z.Lattice5 (realAut_of_intAut)
variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : Vec2 D.n ℝ} {q : ℚ} {l : SquareMatrix D.n ℚ} {γ : IntGL D.n} {γ' : IntGL H.n}
theorem automorphy_transfer_holds2 (cn : ProjectiveThetaImageInvariance) (k : ModelDimensionFormula) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) : automorphyFactorPullbackExplicit := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z hZCond _ i hIndexBound s t => ?_⟩
  have h := equivariantEmbedding_of_sub s t
  have q0 := Rat.num_pos.2 (hqSuccPos s t)
  have hDenMulQ : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, hUAux, hUConclusion⟩ := exists_automorphy_factor3 h cn k
  refine ⟨fun f => ⟨up k s i hIndexBound, fun ⟨F, a, b⟩ => (h.holomorphic k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := EntrywiseAnalyticAt.P.relMatrix H) u1 _, EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn (pow_mem (S := EntrywiseAnalyticAt.P.relMatrix H) hUAux _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (blockMinGram H y), ← h.channelSide.blockMinGram cn rfl hDenMulQ m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (hUConclusion y m).2.1]
    rfl
  have a := realAut_of_intAut (((canonical_heights_holds3 D 3).1 γ).1 g).1
  have b := congruence_preserves_embedding s g e f m
  have c := (hUConclusion y m).2.2 _ (act2 γ' y) (Z.Lattice5.map_ofReal a.1) (mulVec_affine_eq b.1 y ▸ Z.Lattice5.movesTo_map_ofReal a (h.mem y m))
  have d := tailWittPolynomial (D := EntrywiseAnalyticAt.P.channelSide (h.mem _ base_point_mem_domain)) h.channelSide cn rfl hDenMulQ (congruence_mem_of_component _ g)
    (dropUnit inner_frame_apply_eq_matrix_sum s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (congruence_preserves_embedding s g e f m).2) b.1 hZCond m
  rw [domainActionMatrix_eq_map, domainActionMatrix_eq_map, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end PureShimura2.ModularFunctionBounds.logDisc
