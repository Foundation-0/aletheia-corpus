/- Reading edition
Identifies the auxiliary rectangle structure at the natural height with the weighted
rectangle sum, rewrites scaled indicator sums as box sums of partition elements, and
bounds their norm by t·√(|σ|·N·z).
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.MultiModulusAssembly.IndicatorSumBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem auxiliary_at_height_eq_rectangleSum {g : ExtendedGridPoint} (sc : InfiniteDepthScaling) (s : RectangleRepresentation g) (hf : ∀ i, s.f i ≤ sc.n) {P : ℕ}
    (hP : 3 * Real.exp (g.K * g.η) ≤ P) :
    s.cappedRectangleSumAboveCutoff (g.β * Real.exp (g.K * g.η)) (heightScale5 sc g) P = s.weightedRectangleSum := by
  have hβ := g.betaPos
  have hη := g.etaPos
  have hE := Real.exp_pos ((g.K : ℝ) * g.η)
  have hP0 : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) hP
  unfold RectangleRepresentation.cappedRectangleSumAboveCutoff RectangleRepresentation.weightedRectangleSum heightScale5
  rw [Finset.filter_true_of_mem]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hiLt : i < g.K := Finset.mem_range.mp hi
    have hExpLe : Real.exp ((i : ℝ) * g.η) ≤ Real.exp (g.K * g.η) := by
      apply Real.exp_le_exp.2
      have : (i : ℝ) ≤ g.K := by exact_mod_cast hiLt.le
      nlinarith
    have hfi : (s.f i : ℝ) ≤ sc.n := by exact_mod_cast hf i
    have hTermNonneg : 0 ≤ g.β * Real.exp ((i : ℝ) * g.η) := mul_nonneg hβ.le (Real.exp_pos _).le
    have h1 : (s.f i : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * (g.β * Real.exp ((i : ℝ) * g.η)) :=
      mul_le_mul_of_nonneg_right hfi hTermNonneg
    have h2 : (sc.n : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * (g.β * Real.exp (g.K * g.η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExpLe hβ.le) (Nat.cast_nonneg _)
    have hle : (s.f i : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * g.β * Real.exp (g.K * g.η) := by
      have e : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) = sc.n * g.β * Real.exp (g.K * g.η) := by ring
      linarith
    rw [min_eq_left hle]
  · intro i _
    have h1 : 3 * (g.β * Real.exp (g.K * g.η)) / P ≤ g.β := by
      rw [div_le_iff₀ hP0]
      nlinarith
    have h2 : g.β ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by positivity)
      nlinarith
    linarith

theorem rectangle_sum_zero {g : ExtendedGridPoint} (s : RectangleRepresentation g) (hi : ℝ) (P : ℕ) : s.cappedRectangleSumAboveCutoff hi 0 P = 0 := by
  unfold RectangleRepresentation.cappedRectangleSumAboveCutoff
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg g.betaPos.le (Real.exp_pos _).le)), mul_zero]

theorem le_ack_five_factorial_add {g : ExtendedGridPoint} (s : RectangleRepresentation g) : s.ImportedBelow (g.β * Real.exp (g.K * g.η)) := by
  intro i hi _ _
  have h1 : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast Nat.succ_le_of_lt hi
  have h2 : ((i : ℝ) + 1) * g.η ≤ g.K * g.η := mul_le_mul_of_nonneg_right h1 g.etaPos.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) g.betaPos.le

theorem combinedApproximant_norm_le (w : Setup2) {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α)) {g : ExtendedGridPoint}
    (ht : ∀ α, g.IsBandConstant (a α)) {z : ℝ} (hz : sc.n * (g.K * g.η) ≤ z) (he : 100 * sc.e * sc.T ≤ 1)
    (X : ∀ α, SampleDomain → ZMod (q α)) (hX : Uniform2 fun ω α => X α ω) :
    norm2 (w.combinedApproximant J X) ≤ √(Fintype.card σ * (z + 1)) := by
  obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun α ω => X α ω)).mp hX
  have hc : ∀ α, ((J α).Y (X α)).mean2 = 0 ∧ Invariant2 (X α) ((J α).Y (X α)) :=
    fun α => ⟨(J α).mean _ (hU α), (J α).fix _ (hU α)⟩
  obtain ⟨-, hn, -⟩ := splitPowerCoordinates hI hc hc
  have hper : ∀ α, norm2 ((J α).Y (X α)) ^ 2 ≤ z + 1 := by
    intro α
    have h1 := Setup2.VanishingWeights.normSq_sub_crossEnergy_le w (J α) (hU α)
    have h2 := selfPairing_le (n := sc.n) (ht α) (J α).le_one (J α).toBoundedStep.1
    have h3 := le_abs_self (norm2 ((J α).Y (X α)) ^ 2 - crossEnergy sc.n (a α) (a α))
    linarith
  have h2 : norm2 (w.combinedApproximant J X) ^ 2 ≤ Fintype.card σ * (z + 1) := by
    rw [show w.combinedApproximant J X = coneSum Finset.univ (fun α => (J α).Y (X α)) from rfl, hn]
    calc _ ≤ ∑ _α : σ, (z + 1) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc norm2 (w.combinedApproximant J X) = √(norm2 (w.combinedApproximant J X) ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h2

variable (w : Setup2) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem scaled_partition_element_props {N : ℕ} (Ω : σ → ℕ) (P : Nat.Primes) (X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1))
    (hX : Uniform2 fun ω k => X k ω) (r : σ × Fin N → ℝ≥0) (k : σ × Fin N) :
    (r k • partitionValue w.A.toEquivariantModel (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))).mean2 = 0 ∧
      Invariant2 (X k) (r k • partitionValue w.A.toEquivariantModel (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ∧
      Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) ∧
      determinedBy (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) (X k) := by
  obtain ⟨hU, -⟩ := (nondegenerate_family_iff (E := fun k ω => X k ω)).mp hX
  have hDetermined10 : determinedBy (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) (X k) := by
    intro ω ω' h
    dsimp only
    rw [h]
  have hL : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) := Loc.of_determined (hU k).1 hDetermined10
  have hm : (partitionValue w.A.toEquivariantModel (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))).mean2 = 0 :=
    (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hL)).1
  refine ⟨by rw [Filtration2.degree_smul, hm, mul_zero], (stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer hL).mono hDetermined10), hL, hDetermined10⟩

theorem indicatorSum_eq_boxSum (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (hX : Uniform2 fun ω k => X k ω) :
    w.residueQuotientPartitionSum N t Ω P A X = coneSum Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then t else 0).toNNReal • partitionValue w.A.toEquivariantModel
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) := by
  classical
  obtain ⟨-, hI⟩ := (nondegenerate_family_iff (E := fun k ω => X k ω)).mp hX
  have hc : ∀ k : σ × Fin N, InFixedPolar ((if k.1 ∈ A then t else 0).toNNReal • partitionValue w.A.toEquivariantModel
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ∧
      Invariant2 (X k) ((if k.1 ∈ A then t else 0).toNNReal • partitionValue w.A.toEquivariantModel
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := by
    intro k
    obtain ⟨h1, h2, -, -⟩ := scaled_partition_element_props w Ω P X hX (fun k => (if k.1 ∈ A then t else 0).toNNReal) k
    exact ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod h1, h2⟩
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hI hc
  have hsplit : (Finset.univ : Finset (σ × Fin N)) =
      Finset.univ.filter (fun k : σ × Fin N => k.1 ∈ A) ∪ Finset.univ.filter (fun k : σ × Fin N => ¬ k.1 ∈ A) :=
by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  rw [hsplit, boxSum_union hK (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1) (fun k _ => hmem k)]
  have h0 : coneSum (Finset.univ.filter fun k : σ × Fin N => ¬ k.1 ∈ A) (fun k : σ × Fin N =>
      (if k.1 ∈ A then t else 0).toNNReal • partitionValue w.A.toEquivariantModel
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) = 0 := by
    rw [finsetBoxSum_congr (v := fun _ => (0 : w.A.M.F)) fun k hk => by
      rw [if_neg (Finset.mem_filter.mp hk).2, Real.toNNReal_zero, MetricCone.zero_smul2]]
    exact finset_box_sum_zero6 _
  rw [h0, box_zero]
  unfold Setup2.residueQuotientPartitionSum
  exact finsetBoxSum_congr fun k hk => by rw [if_pos (Finset.mem_filter.mp hk).2]

theorem indicatorSum_moment_and_norm_bound (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (hX : Uniform2 fun ω k => X k ω) {z : ℝ}
    (hZNonneg3 : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z) :
    norm2 (w.residueQuotientPartitionSum N t Ω P A X) ≤ t * √(Fintype.card σ * N * z) := by
  classical
  rw [indicatorSum_eq_boxSum w N t Ω P A X hX]
  obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun k ω => X k ω)).mp hX
  have hc := fun k => scaled_partition_element_props w Ω P X hX (fun k => (if k.1 ∈ A then t else 0).toNNReal) k
  obtain ⟨-, hn, -⟩ := splitPowerCoordinates hI (fun k => ⟨(hc k).1, (hc k).2.1⟩) (fun k => ⟨(hc k).1, (hc k).2.1⟩)
  have hper : ∀ k : σ × Fin N, norm2 ((if k.1 ∈ A then t else 0).toNNReal • partitionValue w.A.toEquivariantModel
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤ t ^ 2 * z := by
    intro k
    obtain ⟨-, -, hL, hDetermined10⟩ := hc k
    have hEntropyLeOfDetermined := entropy_le_of_measurable (hU k).1 hDetermined10
    have hEntropyLeLogCard : H (X k) ≤ Real.log (Fintype.card (ZMod (q k.1))) := ZeroEstimates.entropy_le_log_card (hU k).1
    rw [ZMod.card] at hEntropyLeLogCard
    have hNormSqLe : norm2 (partitionValue w.A.toEquivariantModel (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤ z := by
      rw [normFromZero_partitionElement_sq hL]; linarith [hq k.1]
    have hs : (((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) : ℝ) ≤ t := by
      split_ifs <;> simp [ht]
    have hs0 : (0 : ℝ) ≤ ((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) := NNReal.coe_nonneg _
    rw [normOf_smul, mul_pow]
    have hSqLe : (((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0 hs 2
    exact mul_le_mul hSqLe hNormSqLe (sq_nonneg _) (sq_nonneg _)
  have h2 : norm2 (coneSum Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal • partitionValue w.A.toEquivariantModel
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        (t * √(Fintype.card σ * N * z)) ^ 2 := by
    rw [hn]
    calc _ ≤ ∑ _k : σ × Fin N, t ^ 2 * z := Finset.sum_le_sum fun k _ => hper k
      _ = t ^ 2 * (Fintype.card σ * N * z) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ = (t * √(Fintype.card σ * N * z)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ = √(norm2 (coneSum Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal •
        partitionValue w.A.toEquivariantModel (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2) :=
        (Real.sqrt_sq (normOf_nonneg _)).symm
    _ ≤ √((t * √(Fintype.card σ * N * z)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = t * √(Fintype.card σ * N * z) := Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _))

end ZetaTheory.MultiModulusAssembly.IndicatorSumBounds
