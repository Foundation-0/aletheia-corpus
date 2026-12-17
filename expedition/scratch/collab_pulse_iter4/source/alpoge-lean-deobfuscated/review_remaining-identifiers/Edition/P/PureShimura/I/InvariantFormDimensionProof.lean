/- Reading edition
Combines height theory, dominating sections, interpolation and the squared dimension bound
to prove a linear bound on dimensions of invariant function spaces.
-/

import P.PureShimura.A.AlgebraicDependenceOfModularForms
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.J
open Matrix Complex Filter Topology Metric HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.heightSubmodule.P
open PureShimura2.W (directionalDeriv domainComplexDimension Int IsNondegenerate2 isIrreducibleDatum AdmissibleExtension boundedIntegralGeneratorData ExpansionTermIndex CoordinateRankEmbedding norm2 IsReduced2 approxClosure IsTrivialOn isLieEmbeddingWithBasepoint IsGenericPair reindexRat realSquareMatrix hasBoundedDenominator)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled eval_mvPolynomial_mem)
open PureShimura2.N.ComplexStructureProjections (analyticAtSubalgebra)
open MvPolynomial (eval aeval IsHomogeneous)
open Siegel2.FrobeniusProjectiveFiltration
variable {D : Datum2} {w k c δ Y : ℕ} {s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ} {f g : Vec2 D.n ℝ → ℂ} {Γ : Subgroup (IntGL D.n)}
section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (HasBoundedProjectiveCoords D) B] [IsScalarTower ℂ (HasBoundedProjectiveCoords D) B] [Algebra.IsIntegral (HasBoundedProjectiveCoords D) B]
  [FaithfulSMul (HasBoundedProjectiveCoords D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (HasBoundedProjectiveCoords D) B Q) = eval (t ^ w • s x) Q) (w0 : 0 < w)
  (e3 : ∀ k f, coefficientSpace D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : GradingRep D Γ Y)
include e1 e2 w0 e3 l
end
theorem invariant_dimension_bound_holds (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hyPolar : heightSubmodule.AuxiliaryPolynomialExistence4) (hDistLe6 : ThetaBaseExistence) (bp : BoundedWeightDominatingSections) (fs : ModularFunctionBounds.LinearProjectiveEmbedding) (hSeparating3 : SectionInterpolationVanishing)
    (d0 : ModularFormDimSqBound) (h0 : E.GlobalSections2) : InvariantFormDimensionBound := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := hSeparating3 n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := .of_dist_le2 <| show encodedChartWitness _ from by pb
  refine ⟨e, fun D ι X Γ Y k j f hFCondition hn hInputProperties l a li => ?_⟩
  obtain ⟨w, r, w0, hRCondition, z, f₁, b₁⟩ := H₁ D X hn hFCondition hInputProperties.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, hSConstruction, hSProperty⟩ := exists_integral_generating_sections lv fs three_pos dvd_rfl w0 f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, e3⟩ := exists_integral_extension_eval overflow_le_bucket_capacity w0 (fun i => (s1 i).1) s2
  replace e3 := fun k f (q : coefficientSpace D Γ 1 k f) => e3 k f (mem_coefficientSpace_iff2.1 q).1 (hSConstruction Γ Y k _ l (pow_mem_coefficientSpace q w))
  have dg := fun f => @minpoly_degree_le_mul D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 w0 e3 l lv cn height_bound_of_offdiag hDistLe6 hyPolar s1 (eval2 e1 e2 w0 e3 l (c := c₂) (fun y m =>
    (H₂ D X hn hFCondition hInputProperties.2.2.2.2.1 3 w s three_pos dvd_rfl w0 s1 (fun k f => hSProperty 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((relMatrix D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => exists_annihilating_polynomial2 s1 (fun k j f => H₃ D ι X k j f hFCondition hn hInputProperties) rfl)
  have en : domainComplexDimension D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | hJCastNonneg
  · exact Nat.zero_le _
  have a' : ∀ i, coefficientSpace D Γ 1 (w * k) fun x => f i x * f ⟨0, hJCastNonneg⟩ x ^ (w - 1) := fun i => by
    rw [mul_eq_add_pred_mul w0]; exact coefficientSpace_mul (a i) (pow_mem_coefficientSpace (a _) _)
  choose b hb using fun i => e3 _ _ (a' i)
  have hEvalLinearCombination : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, hJCastNonneg⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (hRankLe3 h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((eq_zero_or_eq_zero_of_mul_eq_zero_on_X overflow_le_bucket_capacity _ (mem_coefficientSpace_iff2.1 (sum_mem_coefficientSpace a u)).1 _ (mem_coefficientSpace_iff2.1 (pow_mem_coefficientSpace (a ⟨0, hJCastNonneg⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (hEvalLinearCombination u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, hJCastNonneg⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (sum_mem_coefficientSpace a' u) (hEvalLinearCombination u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (hRCondition.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, hPProperty⟩ := hSConstruction Γ Y k _ l (sum_mem_coefficientSpace a' u)
  have := e1 _ 0 fun x t => (eval_aeval_homogeneous (f := fun x => ∑ i, u i * (f i x * f ⟨0, hJCastNonneg⟩ x ^ (w - 1))) e2 (hEvalLinearCombination u) P x t).trans
    ((eval_homogeneous_scaling (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (hPProperty x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩
end PureShimura2.SubdataAndModularForms.J
