/- Reading edition
Shows that support fiber limits commute with inverse prime-power rescaling and pass to
ultraproduct filtrations. It also proves that families of ultraproduct points are
approximated by rescaled integer-step points.
-/

module
public import P.Auxiliary.U.UltraproductFiltrationLimits
public import P.PrimeCoordinates.S.SupportFiberLimitMonotonicity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Approximation11
open MetricCone LocalModels
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem interp_inv_pow_smul_eq_frobenius [DecidableEq (OnePoint K)] {M : FiniteRankModel.{0} K} (w : OnePoint K → TriBits M) (e : ℕ) :
    supportFiberLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • supportFiberLimit p (N.image (invFrobeniusPow p e)) (fun v => w ((FrobeniusData.iterateFrobenius2 K p).up e v)) (invFrobeniusPow p e s) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have h := supportFiberLimit_frobenius p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hq, one_smul] at h
  rw [h, smul_smul, inv_mul_cancel₀ hq, one_smul]

omit [Infinite K] in
theorem dist_inv_smul_normalize_trunc_le {M : FiniteRankModel.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • normalizeTrunc R (Q • x.truncate2 A)) ≤ dist x (x.truncate2 A) + (Q⁻¹ : ℝ≥0) * √M.mass2 := by
  have hz : (Q • x.truncate2 A).SupportedIn ((R : ℝ≥0) : ℝ) :=
    ((Filtration2.truncate_supportedIn x A).smul Q).mono (by exact_mod_cast hR)
  have hr : dist (Q • x.truncate2 A) (normalizeTrunc R (Q • x.truncate2 A)) ≤ √M.mass2 := by
    simpa [normalizeTrunc, hz.truncate_eq_self, FiniteRankModel.lattice_unitDim_eq] using Filtration2.dist_discretize_le (θ := 0) one_pos (Q • x.truncate2 A)
  have hd : dist (x.truncate2 A) (Q⁻¹ • normalizeTrunc R (Q • x.truncate2 A)) =
      ((Q⁻¹ : ℝ≥0) : ℝ) * dist (Q • x.truncate2 A) (normalizeTrunc R (Q • x.truncate2 A)) := by
    rw [← MetricCone.dist_smul_smul, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  calc _ ≤ dist x (x.truncate2 A) + dist (x.truncate2 A) (Q⁻¹ • normalizeTrunc R (Q • x.truncate2 A)) := dist_triangle _ _ _
    _ ≤ _ := by rw [hd]; gcongr

omit [Infinite K] in
theorem supported_in_of_is_integer_step {M : FiniteRankModel.{0} K} {x : M.F} {R : ℕ} (h : IsIntegerStep x R) : x.SupportedIn (R : ℝ≥0) := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← hlo]
    exact x.anti (by simpa using ha)
  · have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [hc a, ← hhi]
    exact x.anti (by exact_mod_cast (show (R : ℤ) + 1 ≤ ⌈a⌉ by omega))

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteRankModel.{0} K} {M' : FiniteRankModel.{0} K} {U : FiniteRankModel.UltraLimit 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → TriBits M'} {R : ℕ}

theorem ultraproduct_supportFiberLimit (hw : ∀ v ∈ N, ∀ i, IsIntegerStep (w v i) R) (hy : ∀ v ∈ N, isUltraproductFiltration U (w v) (y v)) :
    isUltraproductFiltration U (fun i => supportFiberLimit p N (fun v => w v i) s) (supportFiberLimit p N y s) := by
  have hyR : ∀ v ∈ N, IsIntegerStep (y v) R := fun v hWitness => (hy v hWitness).isIntegerStep_even_smul (hw v hWitness)
  have e1 : ∀ i, supportFiberLimit p N (fun v => w v i) s = truncatedSupportFiber N (fun v => w v i) R s :=
    fun i => supportFiberLimit_eq_truncated p N _ s fun v hWitness => hw v hWitness i
  refine is_ultraproduct_of_step_eq fun a => ?_
  simp only [e1, supportFiberLimit_eq_truncated p N y s hyR]
  refine level_set_generic_fiber_step (D := fun i => chartSupportData N (fun v => w v i) R) (D' := chartSupportData N y R) (fun _ => rfl) (fun _ => rfl)
    (fun v b => ?_) (pointToModel_ne_zero s) a
  have hWitness := (N.equivFin.symm v).2
  have e2 : ∀ i, normalizeTrunc R (w (N.equivFin.symm v).1 i) = w _ i := fun i => (hw _ hWitness i).normalizeTrunc
  show (U.weightLevelSet fun i => (normalizeTrunc R (w (N.equivFin.symm v).1 i)).step b) = (normalizeTrunc R (y (N.equivFin.symm v).1)).step b
  simp only [e2, (hyR _ hWitness).normalizeTrunc]
  exact (hy _ hWitness).step_eq3 (hw _ hWitness) b

theorem ultraproduct_scaled_support_fiber (hw : ∀ v ∈ N, ∀ i, IsIntegerStep (w v i) R) (hy : ∀ v ∈ N, isUltraproductFiltration U (w v) (y v)) (e : ℕ) :
    isUltraproductFiltration U (fun i => supportFiberLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (supportFiberLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  simp only [interp_inv_pow_smul_eq_frobenius]
  refine isUltraproductFiltration.smul ?_ (inv_ne_zero (pow_ne_zero _ (NeZero.ne _)))
  refine ultraproduct_supportFiberLimit p _ _ (w := fun v => w ((FrobeniusData.iterateFrobenius2 K p).up e v)) (R := R)
    (Finset.forall_mem_image.2 fun u hu => by simpa [FrobeniusData.up_down2] using hw u hu)
    (Finset.forall_mem_image.2 fun u hu => by simpa [FrobeniusData.up_down2] using hy u hu)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem exists_eventually_reindex_sequence {C : ℝ} (hC : ∀ i, (M i).mass2 ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, uniformlyApproximableAlong 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, IsIntegerStep (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := exists_common_truncation_finset N hx (half_pos hε)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  have hQ : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have key : (((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0)) : ℝ) * √C ≤ ε / 2 := by
    rw [div_lt_iff₀ (half_pos hε)] at he
    rw [NNReal.coe_inv, inv_mul_le_iff₀ (by positivity)]
    push_cast
    linarith
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => normalizeTrunc _ (((p : ℝ≥0) ^ e) • (x v i).truncate2 A),
    fun v i => boundedBy_rounded_truncation _ _, ?_⟩
  filter_upwards [hA] with i hi v hWitness
  refine (dist_inv_smul_normalize_trunc_le _ hQ (Nat.le_ceil _)).trans ?_
  linarith [hi v hWitness, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) (NNReal.coe_nonneg _)).trans key]

end AuxiliaryTheory.PrimeCoordinates.Approximation11
