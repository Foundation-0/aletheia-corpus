/- Reading edition
Uses reduction estimates and the tail weight identity to bound local pairings minus degree
at infinity and zero above the upper endpoint.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.C.CapPairingsAboveUpperEndpoint
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SphereCapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

theorem dist_reduction_le_three {Γ : Type} (Z : SampleDomain → Γ) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • partitionValue w.W Z) ≤ 3) :
    dist (t • D.stepFiber Z) (S.res.restrictValue y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  change dist (t • S.res.restrictValue (partitionValue w.W Z)) _ ≤ 3
  rw [← S.res.reduce_smul t, dist_comm]
  exact (S.res.reduceFiltration_dist_le _ _).trans hy

theorem coord_eq_chainIndex : D.projectiveFiltration = S.res.normalizedProjectiveFiltration D.cur.D.supportFiltration D.cur.k D.transfer16.betaScale2.toNNReal := rfl

theorem three_mul_reduction_norm_le_err : 3 * norm2 (S.res.projectiveReduction D.cur.D.supportFiltration) ≤ D.cur.err := by
  rw [S.res.normFromZero_projectiveReduction D.cur.D.supportFiltration (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.hTripleNormLeErr

theorem T_pow_sixty_le_k4 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem sum_tail_weight_eq_scaled_moment :
    ∑ τ', totalWeight5 sc.n (D.transfer16.b (some (.inr D.transfer16.j), τ')) = D.transfer16.betaScale2 * D.hDigitSumMem := by
  have hA : 0 ≤ D.transfer16.betaScale2 := g.betaPos.le.trans D.transfer16.betaLower
  simp only [ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4.totalWeight_b_eq_mul D.transfer16 hA, SphereCapData.hDigitSumMem, Finset.mul_sum]

theorem scaled_tail_add_degree_le_empty_sum (t : ℝ≥0) (ht : D.hi ≤ t) :
    D.transfer16.betaScale2 * (t * D.hDigitSumMem) + D.transfer16.D₁ ≤ D.transfer16.truncatedProfileSum t ∅ := by
  rw [ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4.sectionProduct_empty_eq D.transfer16 D.joinShiftedUnit ht, D.sum_tail_weight_eq_scaled_moment]
  exact le_of_eq (by ring)

variable {D}

theorem tail_moment_le_pairing_infty_sub_degree (t : ℝ≥0) (hOneLeT4 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.hDigitSumMem - D.o ≤ ProjectiveFiltration.localPairing OnePoint.infty (t • D.stepFiber D.Y) D.projectiveFiltration - D.projectiveFiltration.degree4 := by
  have hβ : 0 < g.β := g.betaPos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hNormNonneg5 : 0 < D.transfer16.betaScale2 := lt_of_lt_of_le hβ D.transfer16.betaLower
  have hOneLeT7 : (1 : ℝ) ≤ t := by exact_mod_cast hOneLeT4
  have hY : Uniform2 D.Y := D.transfer16.uniformBound2 (.inr ())
  obtain ⟨y, hyI, hyCondition2, hyg⟩ := D.cur.hUniformEstimate3 (t : ℝ) hOneLeT7 ht' (ResidueVector w.D (AlgNumbers (.inr ())))
    (ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4.card_residueVectors_le_exp hTPos4.le (D.transfer16.qBounds (.inr ())).2) D.Y hY
    (fun x => lift2 (w.galoisConjugateBasis 1) x)
    (ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4.pointMap_le_of_forall_not (fun o h => h rfl) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have hDetOne5 : (toCoordPolynomial !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [toCoordPolynomial, Matrix.det_fin_two]
  have hF : toF (toCoordPolynomial !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      chartMatrix (OnePoint.infty : OnePoint L) := by
    rw [chartMatrix_infty_eq_map]; ext i j; fin_cases i <;> fin_cases j <;> simp [toCoordPolynomial, toF]
  have hgx : (toCoordPolynomial !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      chartMatrix (OnePoint.infty : OnePoint (algClosureZMod p.1.P)) := by
    rw [chartMatrix_infty_eq_map]; ext i j; fin_cases i <;> fin_cases j <;> simp [toCoordPolynomial]
  have hc := S.res.le_localPairing_sub_degree D.cur.D.supportFiltration D.cur.k D.transfer16.betaScale2.toNNReal hDetOne5 hgx hyI
    (D.dist_reduction_le_three D.Y t y hyCondition2)
  rw [hF, Real.coe_toNNReal _ hNormNonneg5.le] at hc
  rw [coord_eq_chainIndex]
  unfold SphereCapData.o
  exact ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4.sub_scaled_error_le hβ (by linarith) D.T_pow_sixty_le_k4 D.transfer16.betaLower D.cur.graded_piece_map_le hyg
    D.cur.degree_le2 D.three_mul_reduction_norm_le_err (D.scaled_tail_add_degree_le_empty_sum t ht) hc

theorem local_pairing_sub_degree_lower_bound (t : ℝ≥0) (hOneLeT4 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.hDigitSumMem - D.o ≤ ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (t • D.stepFiber D.transfer16.X) D.projectiveFiltration - D.projectiveFiltration.degree4 := by
  have hβ : 0 < g.β := g.betaPos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hNormNonneg5 : 0 < D.transfer16.betaScale2 := lt_of_lt_of_le hβ D.transfer16.betaLower
  have hOneLeT7 : (1 : ℝ) ≤ t := by exact_mod_cast hOneLeT4
  have hX : Uniform2 D.transfer16.X := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E := D.transfer16.X)
    (E' := fun o => (D.transfer16.T₀ o, D.transfer16.T₁ o)) D.transfer16.exists_uniform_multiplier_of_lifts
  have hu : ∀ v, D.transfer16.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.cN_bounds v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, hyCondition2, hyg⟩ := D.cur.hUniformEstimate4 0 hu hh (t : ℝ) hOneLeT7 ht' (ResidueVector w.D N)
    (ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4.card_residueVectors_le_exp hTPos4.le D.transfer16.cardBounds.2) D.transfer16.X hX (fun x => lift2 (w.galoisConjugateBasis 1) x)
    (ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4.pointMap_le_of_forall_not (fun o h => h (by simp [ProfilePerturbationData.V]))
      (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have hDetOne5 : (upperShear2 (D.transfer16.τ • (0 : 𝓞 L))).det = 1 := by simp [upperShear2, Matrix.det_fin_two_of]
  have hgx : (upperShear2 (D.transfer16.τ • (0 : 𝓞 L))).map p.1.ι =
      chartMatrix ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear2, chartMatrix]
  have hc := S.res.le_localPairing_sub_degree D.cur.D.supportFiltration D.cur.k D.transfer16.betaScale2.toNNReal hDetOne5 hgx hyI
    (D.dist_reduction_le_three D.transfer16.X t y hyCondition2)
  rw [Real.coe_toNNReal _ hNormNonneg5.le] at hc
  rw [coord_eq_chainIndex]
  unfold SphereCapData.o
  exact ZeroEstimates.Field.Quantitative2.LowerBound.ScaleData4.sub_scaled_error_le hβ (by linarith) D.T_pow_sixty_le_k4 D.transfer16.betaLower D.cur.graded_piece_map_le hyg
    D.cur.degree_le2 D.three_mul_reduction_norm_le_err (D.scaled_tail_add_degree_le_empty_sum t ht) hc

end SphereCapData

end ZetaTheory.SmallDigitFold
