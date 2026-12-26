/- Reading edition
Shows the identity gives a self-embedding under a Killing determinant bound, and combines
invariant, vanishing and period bounds with iterated growth functions to derive datum,
dimension and dichotomy statements.
-/

import P.SpecialPoints.H.HeightBlocksVersusExplicitBounds
import P.PureShimura.T.ThetaHeightAndGradedFamilyStatements
import P.SpecialPoints.S.SupplementaryBoundStatements
import P.SpecialPoints.I.IntegralDescentBoundStatements
import P.SpecialPoints.N.NormalizedThetaReductionStatements
import P.SpecialPoints.W.WittFamilyMonotoneBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.WeightedTensor.ProjectiveImageBounds
open PureShimura2 Matrix
open PureShimura2.W (reindexRat AdmissibleExtension isIrreducibleDatum)
open K (levelPowerOperator le_affineLineGrading_of_le)
open ThetaCoordinateBounds.ProjectiveImageBounds (exists_iterate_scale rank_embedding_mono boundedCoords_mono)
variable {D : Datum2} {R : ℕ}
theorem self_embedding_of_det_bound (p : 0 < R) (k : |(killingMatrix2 D.L ℤ).det| ≤ R) : AdmissibleExtension D D 1 R R :=
  ⟨⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _),
    fun x => by rw [one_mul, mul_one, one_mulVec], fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) L.realMatrix_one).trans (one_mulVec y)) m, k,
    fun x _ => Submodule.subset_span ⟨1, x, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, one_mulVec]⟩⟩

variable [Sc] {F : ℕ → ℕ}
variable (F) in
def Top : Prop := ∀ h ≤ 104, ∀ R, ScaleAtLeast65536 R → PortIndex (affineLineGrading h) R ≤ F R
variable (K : Top F)
include K
theorem coefficient_descent_at_iterated_scale (h : SubdataAndModularForms.InvariantFormDimensionBound) : Ackermann2.IrreducibleDatumRowScheduleBound F := fun D R s a =>
  ((h D a D.n).outputMatrix ⟨datum_bound_iff.2 s, s.2.1.1⟩).imp fun _ u => ⟨le_trans u.1 (K 48 (by omega) R s.1), u.2⟩
theorem vertexSetoid (h : SubdataAndModularForms.SmallPointVanishingCriterion) : Ackermann2.VanishingCriterionRowScheduleBound F := fun n R b l =>
  ((h n).outputMatrix ⟨l, trivial⟩).imp fun _ u => ⟨le_trans u.1 (K 56 (by omega) R b), u.2⟩
variable (g : MonotoneWithAckermannLowerBound F) (emb : SubdataAndModularForms.BoundedCoordinateEmbedding) (growthBound_scale : SubdataAndModularForms.GaloisPointVanishingCriterion) (liftWittFamily : FurtherProperties.boundedHeightBasisExplicit)
include g emb growthBound_scale liftWittFamily
theorem queryKey (c : LatticeExpressionJoinBound.hasBoundedRepresentationData R D) (k : |(killingMatrix2 D.L ℤ).det| ≤ R) : ThetaCoordinateBounds.FixedPointSamplingData (hxPolar F) D R := by
  obtain ⟨y, t, c⟩ := c
  obtain ⟨cr, hCrSpec⟩ := coord_step_of_bounded c
  have hCutOut : SubdataAndModularForms.CutOutInWeight2 D y t := let ⟨_, _, _, _, _, _, d⟩ := cr; d.cut
  have sd := datum_bound_iff.1 hCrSpec.1.1.1
  have n : D.n ≤ R := sd.2.1.1
  have hRLeF : R ≤ F R := (PureShimuraBounds2.K.P.le_ack_iterate2 9 R).trans (g.le R)
  have hStep := self_embedding_of_det_bound (lt_of_lt_of_le (by decide) sd.1) k
  have ex : W.ExponentVector D 1 t t := fun i => ⟨(mul_one _).trans (one_mul _).symm, (hCutOut.inv i).2.2.1⟩
  obtain ⟨c₁, l₁, h₁⟩ := (growthBound_scale D y t hCutOut D.n).outputMatrix ⟨hCrSpec.1, n, trivial⟩
  obtain ⟨c₃, l₃, h₃⟩ := (liftWittFamily D y t cr D.n).outputMatrix ⟨hCrSpec, n, trivial⟩
  obtain ⟨w₀, l₀, hW0, h₃⟩ := h₃.outputMatrix ⟨hCrSpec, n, trivial⟩
  replace l₀ : w₀ ≤ F R := le_trans l₀ (K 104 (by omega) R sd.1)
  obtain ⟨c₂, l₂, h₂⟩ := (emb w₀ hW0 D y t hCutOut D.n).outputMatrix (R := F R) ⟨(transport2 D y t).mono hCrSpec.1 hRLeF, n.trans hRLeF, l₀⟩
  replace l₁ : c₁ ≤ F R := le_trans l₁ (K 56 (by omega) R sd.1)
  replace l₃ : c₃ ≤ F R := le_trans l₃ (K 104 (by omega) R sd.1)
  replace l₂ : c₂ ≤ F (F R) := le_trans l₂ (K 56 (by omega) _ (le_trans sd.1 hRLeF))
  obtain ⟨⟨_, _, h₁⟩, _, _, h₂⟩ := And.intro h₁.to_combined_input h₂.to_combined_input
  replace h₁ := h₁ D 1 R t hCutOut.chartData2.1 le_rfl hStep ex
  replace h₂ := h₂ D 1 R t hCutOut.chartData2.1 le_rfl hStep ex
  replace h₃ := h₃ D 1 R t hCutOut.chartData2.1 le_rfl hStep ex
  have N : ∀ B, R ≤ B → ∀ a ≤ B, (R + B + a + 2) ^ c₁ ≤ hxPolar F B ∧ (R + a + 2) ^ c₂ ≤ hxPolar F B ∧ ∀ w ≤ (R + a + 2) ^ c₂,
      (R + a + w + 2) ^ c₃ ≤ hxPolar F B ∧ A 1 ((R + a + w + B + 2) ^ c₃) ≤ hxPolar F B := fun B b a l => by
    obtain ⟨s, e, -, hsSpec⟩ := exists_iterate_scale g (le_trans sd.1 b)
    have : levelPowerOperator s B 0 := ⟨(e 0).ge⟩
    have : levelPowerOperator s R 0 := ⟨b.trans (e 0).ge⟩
    have : levelPowerOperator s a 0 := ⟨l.trans (e 0).ge⟩
    have : levelPowerOperator s c₁ 1 := ⟨l₁.trans ((g.mono b).trans (e 1).ge)⟩
    have : levelPowerOperator s c₃ 1 := ⟨l₃.trans ((g.mono b).trans (e 1).ge)⟩
    have : levelPowerOperator s c₂ 2 := ⟨l₂.trans ((g.mono (g.mono b)).trans (e 2).ge)⟩
    rw [show hxPolar F B = s.affineLineGrading 99 from (e 99).symm]
    refine ⟨le_affineLineGrading_of_le s _ _, le_affineLineGrading_of_le s _ _, fun w u => ?_⟩
    have : levelPowerOperator s w 3 := ⟨u.trans (le_affineLineGrading_of_le s _ _)⟩
    exact ⟨le_affineLineGrading_of_le s _ _, (ack_mono_right 6 (le_affineLineGrading_of_le s _ 9)).trans ((hsSpec 1 9 1 (by omega)).trans s.up)⟩
  refine ⟨t 0, fun B b => ⟨fun Γ j l f u v => h₁ Γ B j _ f u (N B b j l).1 v, fun M L => ?_⟩⟩
  obtain ⟨w, d, em⟩ := h₂ M L.1 L.2.1
  refine ⟨w, fun r z u v => rank_embedding_mono (em r z u v) (N B b M L.2.2).2.1, fun B' b' => ?_⟩
  obtain ⟨r, z, w', v, li, sp, u, nz, p⟩ := h₃ M w B' L.1 L.2.1 d
  have E := em r z li sp
  have lw := le_of_add_le_left E.pos.2.2.2.2
  refine ⟨r, z, w', v, li, sp, u.trans ((N B b M L.2.2).2.2 w lw).1, nz, fun l x a1 a2 a3 hLast => ?_⟩
  obtain ⟨z0, s, s0, q⟩ := p l x a1 a2 a3 hLast (ModelValuationsAndHeights.K.coord_ne_zero_of_mem E a3.1.1)
  exact boundedCoords_mono ⟨z0, s, s0, fun i => FurtherProperties.P.flagWeights_of_le (q i) (le_of_eq (by push_cast; rfl))⟩ ((N B' (le_trans b b') M (L.2.2.trans b')).2.2 w lw).2
theorem dichotomy_of_period_bounds {E : ℕ → ℕ} (e : ∀ R, E R ≤ F R) (main_reduction_of_inputs : LatticeExpressionJoinBound.PeriodRepresentationBounds E) : ThetaCoordinateBounds.BoundedPeriodDichotomy (hxPolar F) := fun D R s h => by
  have l : E R ≤ hxPolar F R :=
    (e R).trans (Function.monotone_iterate_of_id_le (fun x => (PureShimuraBounds2.K.P.le_ack_iterate2 9 x).trans (g.le x)) (show 1 ≤ 99 by omega) R)
  by_cases c : ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D.L D.y₀ g m)
  · obtain ⟨a, a1, m, m1, c, c1, c2, hCycleSpec⟩ := main_reduction_of_inputs.2 D R s h c
    exact .inl ⟨a, a1.trans l, m, m1.trans l, c, fun i j k => alg_bound_mono (c1 i j k) l, fun i j k => alg_bound_mono (c2 i j k) l,
      fun i => alg_bound_mono (hCycleSpec i) l⟩
  obtain ⟨D', ι, X, x, ⟨-, -, _, ⟨sd, -⟩, -⟩, cr, b, q⟩ := main_reduction_of_inputs.1 D R s h c
  have k := b.2.2.2.2.1.trans (Nat.cast_le.2 x)
  obtain ⟨t, z⟩ := queryKey K g emb growthBound_scale liftWittFamily cr k
  obtain ⟨_, _, _, _, _, _, _, _, ⟨d, -⟩, -⟩ := cr
  exact .inr ⟨D', ι, datum_bound_iff.1 ((Condition D').mono (datum_bound_iff.2 sd) l), d.cut.chartData2.1, fun i j => alg_bound_mono (q i j) l,
    ⟨ModularFunctionBounds.GaloisTransferData.denomBound_mono b.1 (le_trans (le_trans (by decide) sd.1) l), b.2.1, b.2.2.1, b.2.2.2.1, k.trans (Nat.cast_le.2 l), b.2.2.2.2.2⟩,
    t, fun B u => z B (le_trans l u)⟩

omit K g emb growthBound_scale liftWittFamily [Sc]
theorem ground_relation_iterate_and_le (g : MonotoneWithAckermannLowerBound F) (i : ℕ) : MonotoneWithAckermannLowerBound (hxPolar^[i] F) ∧ ∀ R, F R ≤ hxPolar^[i] F R := by
  have l : ∀ R, F R ≤ F^[99 ^ i] R :=
    Function.monotone_iterate_of_id_le (fun x => (PureShimuraBounds2.K.P.le_ack_iterate2 9 x).trans (g.le x)) (Nat.one_le_pow i 99 (by decide))
  rw [iterate_ninety_nine_eq_pow_iterate]
  exact ⟨⟨g.mono.iterate _, fun R => (g.le R).trans (l R)⟩, l⟩
theorem top_of_iterate_ge (g : MonotoneWithAckermannLowerBound F) {i : ℕ} (l : 728 ≤ i) : @Top (degree_scaleCols_le g) (hxPolar^[i] F) := fun _ _ R _ => iterate_le_ninety_nine_iter g (by omega) R
theorem simple_datum_bound_of_invariant (g : MonotoneWithAckermannLowerBound F) (h : @SubdataAndModularForms.InvariantFormDimensionBound (degree_scaleCols_le g)) : Ackermann2.IrreducibleDatumRowScheduleBound (hxPolar^[784] F) := @coefficient_descent_at_iterated_scale (degree_scaleCols_le g) _ (top_of_iterate_ge g (by omega)) h
theorem dimension_bound_of_small_point (g : MonotoneWithAckermannLowerBound F) (h : @SubdataAndModularForms.SmallPointVanishingCriterion (degree_scaleCols_le g)) : Ackermann2.VanishingCriterionRowScheduleBound (hxPolar^[784] F) := @vertexSetoid (degree_scaleCols_le g) _ (top_of_iterate_ge g (by omega)) h
theorem period_dichotomy_of_inputs (g : MonotoneWithAckermannLowerBound F) (emb : @SubdataAndModularForms.BoundedCoordinateEmbedding (degree_scaleCols_le g)) (growthBound_scale : @SubdataAndModularForms.GaloisPointVanishingCriterion (degree_scaleCols_le g)) (liftWittFamily : @FurtherProperties.boundedHeightBasisExplicit (degree_scaleCols_le g)) (main_reduction_of_inputs : LatticeExpressionJoinBound.PeriodRepresentationBounds F) :
    ThetaCoordinateBounds.BoundedPeriodDichotomy (hxPolar^[784] F) := (congrArg ThetaCoordinateBounds.BoundedPeriodDichotomy (Function.iterate_succ_apply' hxPolar 783 F)).mpr
  (@dichotomy_of_period_bounds (degree_scaleCols_le g) _ (top_of_iterate_ge g (by omega)) (ground_relation_iterate_and_le g 783).1 emb growthBound_scale liftWittFamily _ (ground_relation_iterate_and_le g 783).2 main_reduction_of_inputs)

end PureShimuraBounds2.WeightedTensor.ProjectiveImageBounds
