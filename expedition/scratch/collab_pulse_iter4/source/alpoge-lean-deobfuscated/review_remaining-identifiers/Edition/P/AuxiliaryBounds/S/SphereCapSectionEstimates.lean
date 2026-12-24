/- Reading edition
Collects estimates for sphere cap setups, including vacuous point-map bounds, an
exponential cardinality bound on residue vectors, weight scaling identities, nonnegativity
of total weight and lower bounds on local pairings.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSetupData
public import P.ZeroEstimates.S.ScaledReductionPairingAndDegreeBounds
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.C.ChartMatrixAndSymPowMapIdentities
public import P.ZeroEstimates.S.ShearMatrixAndLocalFiberInfimum
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.CapSetup

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pointMap_le_of_forall_not {A : SampleDomain → Prop} (h : ∀ o, ¬ A o) {r : ℝ} (hr : 0 ≤ r) : prob A ≤ r := by
  have hA : {o | A o} = ∅ := by ext o; simp [h o]
  simp [prob, hA, hr]

theorem card_residueVectors_le_exp {D' : Type} [Fintype D'] [DecidableEq D'] {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 ≤ T)
    (h : (Fintype.card D' : ℝ) * Real.log q ≤ T) : (Fintype.card (ResidueVector D' q) : ℝ) ≤ Real.exp (2 * T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.2 (by linarith)

theorem sub_scaled_error_le {K A e β T G D1 dg errorTerm13 ci X M : ℝ} (hβ : 0 < β) (hT : 1 ≤ T) (hK : T ^ 60 ≤ K) (hA : β ≤ A)
    (he : e ≤ β ^ 2 * T ^ 30) (hCiLower : K * G - 2 * e ≤ ci) (third_joint_of_generation_and_bounds : dg ≤ K * D1 + e) (hnr : 3 * errorTerm13 ≤ e)
    (hG : A * M + D1 ≤ G) (hc : (ci - dg - 6 * errorTerm13) / (K * A) ≤ X) : M - 20 * β * T ^ (-20 : ℤ) ≤ X := by
  have hNormNonneg5 : 0 < A := lt_of_lt_of_le hβ hA
  have hT60Pos : 0 < T ^ 60 := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le hT60Pos hK
  have hKA : 0 < K * A := mul_pos hK0 hNormNonneg5
  have hnum : K * A * M - 5 * e ≤ ci - dg - 6 * errorTerm13 := by
    nlinarith [mul_le_mul_of_nonneg_left hG hK0.le]
  have h1 : T ^ (-20 : ℤ) * T ^ 60 = T ^ 40 := by
    rw [← zpow_natCast T 60, ← zpow_add₀ (ne_of_gt (by linarith)), show (-20 : ℤ) + ((60 : ℕ) : ℤ) = ((40 : ℕ) : ℤ) by norm_num,
      zpow_natCast]
  have h2 : T ^ 30 ≤ T ^ 40 := pow_le_pow_right₀ hT (by norm_num)
  have hTm : 0 ≤ T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
  have hFiveEBound : 5 * e ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) := by
    calc 5 * e ≤ 5 * (β ^ 2 * T ^ 30) := by linarith
      _ ≤ 20 * (β ^ 2 * T ^ 40) := by
        have hBetaSqMulLe := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
        have h7 : 0 ≤ β ^ 2 * T ^ 30 := by positivity
        linarith
      _ = 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) := by
        rw [show 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) = 20 * β ^ 2 * (T ^ (-20 : ℤ) * T ^ 60) by ring, h1]; ring
      _ ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hK hA hβ.le hK0.le) (by positivity)
  have h3 : 5 * e / (K * A) ≤ 20 * β * T ^ (-20 : ℤ) := (div_le_iff₀ hKA).2 hFiveEBound
  have h4 : (K * A * M - 5 * e) / (K * A) = M - 5 * e / (K * A) := by
    rw [sub_div, mul_div_cancel_left₀ M hKA.ne']
  have h5 : (K * A * M - 5 * e) / (K * A) ≤ (ci - dg - 6 * errorTerm13) / (K * A) :=
    div_le_div_of_nonneg_right hnum hKA.le
  linarith

section DenseSection

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

theorem totalWeight_b_eq_mul (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers) (hA : 0 ≤ frame4.betaScale2) (i) :
    totalWeight5 sc.n (frame4.b i) = frame4.betaScale2 * totalWeight5 sc.n (frame4.a i) := by
  simp only [totalWeight5, ProfilePerturbationData.b, NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc,
    integral_const_mul, Finset.mul_sum]

theorem totalWeight_nonneg (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ totalWeight5 n a :=
  Finset.sum_nonneg fun _ _ =>
    setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)

theorem sectionProduct_empty_eq (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers) {lo hi t : ℝ} (hSubset36 : frame4.IntervalBounds2 lo hi)
    (ht : hi ≤ t) :
    frame4.profileTransferCost t ∅ = t * ∑ τ', totalWeight5 sc.n (frame4.b (some (.inr frame4.j), τ')) + frame4.D₁ := by
  unfold ProfilePerturbationData.profileTransferCost ProfilePerturbationData.D₁ positiveProfileGap
  rw [Finset.sum_empty, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ => setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : 0 < μ := hμ
  have hb : ((frame4.b (none, frame4.τ) m μ : ℝ) - frame4.b (some (.inr frame4.j), frame4.τ) m μ) =
      (frame4.betaScale2.toNNReal : ℝ) * ((frame4.a (none, frame4.τ) m μ : ℝ) - frame4.a (some (.inr frame4.j), frame4.τ) m μ) := by
    simp only [ProfilePerturbationData.b, NNReal.coe_mul]; ring
  by_cases hd : (frame4.a (none, frame4.τ) m μ : ℝ) - frame4.a (some (.inr frame4.j), frame4.τ) m μ = 0
  · simp only [hb, hd, mul_zero, zero_mul, zero_div]
  · have hMinEqMu : min t μ = μ := min_eq_right ((hSubset36 m μ hd).2.trans ht)
    simp only [hMinEqMu]
    exact mul_div_cancel_right₀ _ hμ0.ne'

end DenseSection

namespace Data2

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (D : Data2 w sc g c σ₀ Nodes Grid N AlgNumbers C p)

theorem dist_res_reduce_le_three {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • partitionValue w.W Z) ≤ 3) :
    dist (t • partitionValue (w.A.res p.1.P) Z) ((w.res p).restrictValue y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  rw [← ZeroEstimates.Field.Quantitative2.LowerBound.reduce_partitionElement w.toLocalExpansionData p hDataZ]
  change dist (t • (w.res p).restrictValue (partitionValue w.W Z)) _ ≤ 3
  rw [← (w.res p).reduce_smul t, dist_comm]
  exact (ZeroEstimates.Field.LocalExpansionData.lipschitz_reduce w.toLocalExpansionData p y _).trans hy

theorem coord_def2 : D.currentChainFiltration = (w.res p).normalizedProjectiveFiltration D.cur.D.supportFiltration D.cur.k D.frame4.betaScale2.toNNReal := rfl

theorem three_norm_le_err : 3 * norm2 ((w.res p).projectiveReduction D.cur.D.supportFiltration) ≤ D.cur.err := by
  rw [(w.res p).normFromZero_projectiveReduction D.cur.D.supportFiltration (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.hTripleNormLeErr

theorem T_pow_sixty_le_k2 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem tail_sum_eq_mul_tailMoment :
    ∑ τ', totalWeight5 sc.n (D.frame4.b (some (.inr D.frame4.j), τ')) = D.frame4.betaScale2 * D.hDigitSumMem := by
  have hA : 0 ≤ D.frame4.betaScale2 := g.beta_pos.le.trans D.frame4.base_le
  simp only [totalWeight_b_eq_mul D.frame4 hA, Data2.hDigitSumMem, Finset.mul_sum]

theorem localPairing_infty_lower (t : ℝ≥0) (hOneLe41 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.hDigitSumMem - D.o ≤ ProjectiveFiltration.localPairing OnePoint.infty (t • D.residuePartitionElement D.Y) D.currentChainFiltration - D.currentChainFiltration.degree4 := by
  have hβ : 0 < g.β := g.beta_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hNormNonneg5 : 0 < D.frame4.betaScale2 := lt_of_lt_of_le hβ D.frame4.base_le
  have hOneLeT7 : (1 : ℝ) ≤ t := by exact_mod_cast hOneLe41
  have hY : Uniform2 D.Y := D.frame4.cont2 (.inr ())
  obtain ⟨y, hyI, hyCondition2, hyg⟩ := D.cur.hUniformEstimate3 (t : ℝ) hOneLeT7 ht' (ResidueVector w.D (AlgNumbers (.inr ())))
    (card_residueVectors_le_exp hTPos4.le (D.frame4.pow_bounds2 (.inr ())).2) D.Y hY (fun x => lift2 (w.galoisConjugateBasis 1) x)
    (pointMap_le_of_forall_not (fun o h => h rfl) (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have hDetOne5 : (toCoordPolynomial !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [toCoordPolynomial, Matrix.det_fin_two]
  have hF : toF (toCoordPolynomial !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) = chartMatrix (OnePoint.infty : OnePoint L) := by
    rw [chartMatrix_infty_eq_map]; ext i j; fin_cases i <;> fin_cases j <;> simp [toCoordPolynomial, toF]
  have hgx : (toCoordPolynomial !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      chartMatrix (OnePoint.infty : OnePoint (algClosureZMod p.1.P)) := by
    rw [chartMatrix_infty_eq_map]; ext i j; fin_cases i <;> fin_cases j <;> simp [toCoordPolynomial]
  have hc := (w.res p).le_localPairing_sub_degree D.cur.D.supportFiltration D.cur.k D.frame4.betaScale2.toNNReal hDetOne5 hgx hyI
    (dist_res_reduce_le_three hY.1 t y hyCondition2)
  rw [hF, Real.coe_toNNReal _ hNormNonneg5.le] at hc
  rw [coord_def2]
  have hG : D.frame4.betaScale2 * (t * D.hDigitSumMem) + D.frame4.D₁ ≤ D.frame4.profileTransferCost t ∅ := by
    rw [sectionProduct_empty_eq D.frame4 D.joinShiftedUnit ht, D.tail_sum_eq_mul_tailMoment]; exact le_of_eq (by ring)
  unfold Data2.o
  exact sub_scaled_error_le hβ (by linarith) D.T_pow_sixty_le_k2 D.frame4.base_le D.cur.graded_piece_map_le hyg D.cur.degree_le2 D.three_norm_le_err hG hc

theorem localPairing_base_lower (t : ℝ≥0) (hOneLe41 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (t • D.residuePartitionElement D.frame4.X) D.currentChainFiltration - D.currentChainFiltration.degree4 := by
  have hβ : 0 < g.β := g.beta_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hNormNonneg5 : 0 < D.frame4.betaScale2 := lt_of_lt_of_le hβ D.frame4.base_le
  have hOneLeT7 : (1 : ℝ) ≤ t := by exact_mod_cast hOneLe41
  have hX : Uniform2 D.frame4.X := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E := D.frame4.X) (E' := fun o => (D.frame4.T₀ o, D.frame4.T₁ o)) D.frame4.exists_uniform_multiplier_of_lifts
  have hu : ∀ v, D.frame4.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.cN_bounds v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, hyCondition2, hyg⟩ := D.cur.hUniformEstimate4 0 hu hh (t : ℝ) hOneLeT7 ht' (ResidueVector w.D N)
    (card_residueVectors_le_exp hTPos4.le D.frame4.scale_bounds2.2) D.frame4.X hX (fun x => lift2 (w.galoisConjugateBasis 1) x)
    (pointMap_le_of_forall_not (fun o h => h (by simp [ProfilePerturbationData.V])) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have hDetOne5 : (upperShear2 (D.frame4.τ • (0 : 𝓞 L))).det = 1 := by simp [upperShear2, Matrix.det_fin_two_of]
  have hgx : (upperShear2 (D.frame4.τ • (0 : 𝓞 L))).map p.1.ι =
      chartMatrix ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear2, chartMatrix]
  have hc := (w.res p).le_localPairing_sub_degree D.cur.D.supportFiltration D.cur.k D.frame4.betaScale2.toNNReal hDetOne5 hgx hyI
    (dist_res_reduce_le_three hX.1 t y hyCondition2)
  rw [Real.coe_toNNReal _ hNormNonneg5.le] at hc
  rw [coord_def2]
  have hG : D.frame4.betaScale2 * 0 + D.frame4.D₁ ≤ D.frame4.profileTransferCost t ∅ := by
    rw [sectionProduct_empty_eq D.frame4 D.joinShiftedUnit ht, mul_zero, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg t.2 (Finset.sum_nonneg fun _ _ => totalWeight_nonneg _ _))
  have h := sub_scaled_error_le hβ (by linarith) D.T_pow_sixty_le_k2 D.frame4.base_le D.cur.graded_piece_map_le hyg D.cur.degree_le2 D.three_norm_le_err hG hc
  unfold Data2.o
  linarith

end Data2

end ZeroEstimates.Field.Quantitative2.LowerBound.CapSetup
