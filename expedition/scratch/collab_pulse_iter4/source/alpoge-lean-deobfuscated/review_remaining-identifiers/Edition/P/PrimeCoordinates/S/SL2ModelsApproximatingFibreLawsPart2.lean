/- Reading edition
Computes the prime field embedding at 0, 1 and ∞, then builds graded SL2 models whose
rescaled point filtrations approximate a given projective law within (3/2)√mass / pʲ.
-/

module
public import P.PrimeCoordinates.B.BinomialSubstitutionStepShifts
public import P.PrimeCoordinates.I.IntegerGradingFromComplementaryTails
public import P.PrimeCoordinates.P.PointFiltrationSupportLimitSplit

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreSystem
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section Branching
omit [CharP K p] [IsAlgClosed K]
theorem projective_embedding_zero : embed2 (K := K) p (0 : ZMod p) = (0 : K) :=
  congrArg _ (map_zero _)
theorem primeFieldProjectiveEmbedding_one : embed2 (K := K) p (1 : ZMod p) = (1 : K) :=
  congrArg _ (map_one _)
theorem projective_embedding_infty : embed2 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def threeBranchMatrices : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem card_prime_projective_line : (threeBranchMatrices p).card = 3 := by
  simp [threeBranchMatrices]

open Classical in
theorem map_three_points : (threeBranchMatrices p).map (embed2 (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  simp [threeBranchMatrices, projective_embedding_zero, primeFieldProjectiveEmbedding_one, projective_embedding_infty]
end Branching

theorem exists_graded_sl2_filtrations {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L) (ha : hasAtomlessProjectiveLaws p L) (j : ℕ) :
    ∃ S : SL2GradedModel M, (∀ y, cancelsOnTriple L y → ∀ a, S.BoundedTensorSublattice (y.step a)) ∧
      (∀ i : ℤ, S.toIntegerGrading.upperTail i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toIntegerGrading.upperTail i).mapEnd (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toIntegerGrading.lowerTail i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have a₀ := projective_embedding_zero (K := K) p ▸ ha (0 : ZMod p)
  have a₁ := primeFieldProjectiveEmbedding_one (K := K) p ▸ ha (1 : ZMod p)
  have hZeroInfinity := projective_embedding_zero (K := K) p ▸ hL.of_equiv2 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ := primeFieldProjectiveEmbedding_one (K := K) p ▸ hL.of_equiv2 (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have hOneZeroEquiv := projective_embedding_zero (K := K) p ▸ primeFieldProjectiveEmbedding_one (K := K) p ▸ hL.of_equiv2 (1 : ZMod p) (0 : ZMod p) (by simp)
  obtain ⟨G, ge, lt, hGCondition⟩ := exists_grading_of_opposite hZeroInfinity
    (one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j))
  simp only [mul_one_div] at ge lt
  have hPointwiseLt := fun i : ℤ => lt i (a₀ _)
  let P : ℤ → M.Sub Unit := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := (L (1 : K)).anti.comp_monotone fun _ _ h => by gcongr
  have k := hL.localPairScore p ha j G fun i => ⟨ge i, hPointwiseLt i⟩
  obtain ⟨k₁, k₂⟩ := binomial_step_bounds_extend G P anti fun n i => by
    simpa [P, sub_div] using k n (i / p ^ j)
  obtain ⟨S, hS2, hu, hst⟩ := exists_grading_extension_of_complements G P anti (fun i => by rw [hPointwiseLt]; exact o₁.isCompl_step_of_no_atom (a₁ _))
    (fun i => by rw [ge, Int.cast_neg, neg_div]; exact hOneZeroEquiv.isCompl_step_of_no_atom (a₁ _)) k₁ k₂
  obtain ⟨S', rfl⟩ := S.exists_sl_two_representation
  subst hS2
  refine ⟨S', fun y hy a => hst _ (fun i => hGCondition _ (hy.2.1 a) i) (fun i => ?_) (fun i => ?_), ge, hu, hPointwiseLt⟩
  · rw [hPointwiseLt]
    exact (o₁.isCellSplit_iff _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge, Int.cast_neg, neg_div]
    exact (hOneZeroEquiv.isCellSplit_iff _).1 (hy.1 a).symm _ (a₁ _)

theorem dist_rounded_rescale_le {L : Type*} [CompleteValuedLattice L] {x w : Filtration2 L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(mass2 L) / Q := by
  have hQ' : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [Filtration2.smul_step_of_ne_zero (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  have e : ∀ a : ℝ, (a - 1 / (2 * Q)) * Q = a * Q - 1 / 2 := fun a => by field_simp
  refine (Filtration2.dist_le_of_le_translate (δ := 1 / (2 * Q)) (by positivity) (fun a => ?_) (fun a => ?_)).trans_eq (by ring)
  all_goals simp only [step, Filtration2.step_translate]
  · refine x.anti ((le_div_iff₀ hQ').2 ?_)
    linarith [e a, Int.le_ceil (a * Q - 1 / 2)]
  · refine x.anti ((div_le_iff₀ hQ').2 ?_)
    linarith [e a, Int.ceil_lt_add_one ((a - 1 / (2 * Q)) * Q - 1 / 2)]

omit [IsAlgClosed K] in
theorem zero_step_compatible (S : GradedSL2Data M) (a : ℝ) : S.BoundedTensorSublattice ((0 : TriBits M).step a) := by
  rw [Filtration2.zero_step]
  split_ifs <;> simp [GradedSL2Data.BoundedTensorSublattice, Stab, SubmoduleModel.Sub.endoMap_bot]

theorem supportFiberLimit_three_points (S : SL2GradedModel M) (s : OnePoint (ZMod p)) :
    supportFiberLimit p ((threeBranchMatrices p).map (embed2 p)) S.pointFiltration (embed2 p s) = S.pointFiltration (embed2 p s) := by
  have h := S.supportFiberLimit_add_weighted p (threeBranchMatrices p) (fun _ => 0) (fun _ _ a => zero_step_compatible S.toGradedSL2Data a) (fun _ => 1) (fun _ => 1)
    (fun _ _ => rfl) s
  obtain ⟨d, φ⟩ := constant_weight_formula_le_one (threeBranchMatrices p) 1 (by norm_num [card_prime_projective_line]) le_rfl
  have d₁ : limitDensity (threeBranchMatrices p) (fun _ => (1 : ℝ≥0)) = 1 := by norm_num [card_prime_projective_line] at d; exact d
  rw [d₁, show limitSlopeMap (threeBranchMatrices p) (fun _ => (1 : ℝ≥0)) = id from
    φ (by rw [show uniformLimitDensity (threeBranchMatrices p) 1 = 1 from d₁]; exact one_pos)] at h
  simpa only [one_smul, box_zero, supportFiberLimit_zero, id_eq] using h

theorem supportFiberLimit_three_points_scaled (S : SL2GradedModel M) (j : ℕ) (s : OnePoint (ZMod p)) :
    supportFiberLimit p ((threeBranchMatrices p).map (embed2 p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration v) (embed2 p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration (embed2 p s) := by
  have hq : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h := supportFiberLimit_prime_smul p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration v) (embed2 p s) (threeBranchMatrices p) j
  simp only [smul_inv_smul₀ hq, (frobenius_fixes_prime_points p j s).1, supportFiberLimit_three_points] at h
  rw [h, inv_smul_smul₀ hq]

theorem exists_sl_two_representation {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L) (ha : hasAtomlessProjectiveLaws p L) (j : ℕ) :
    ∃ S : SL2GradedModel M, (∀ y, cancelsOnTriple L y → ∀ a, S.BoundedTensorSublattice (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration (embed2 p s)) (L (embed2 p s)) ≤ 3 / 2 * √M.mass2 / p ^ j := by
  obtain ⟨S, hS, ge, u, lt⟩ := exists_graded_sl2_filtrations p hL ha j
  refine ⟨S, hS, fun s => ?_⟩
  have flag : ∀ x w : TriBits M, (∀ a, w.step a = x.step (⌈a - 1 / 2⌉ / p ^ j)) →
      dist (((p : ℝ≥0) ^ j)⁻¹ • w) x ≤ 1 / 2 * √M.mass2 / p ^ j := fun x w hw => by
    have := dist_rounded_rescale_le (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) fun a => by simpa using hw a
    rwa [show mass2 (UnitSubobject M) = M.mass2 from FiniteRankModel.lattice_unitDim_eq, NNReal.coe_pow, NNReal.coe_natCast] at this
  have node : ∀ v ∈ (threeBranchMatrices p).map (embed2 (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.pointFiltration v) (L v) ≤ 1 / 2 * √M.mass2 / p ^ j := fun v hVMem => by
    simp only [map_three_points, Finset.mem_insert, Finset.mem_singleton] at hVMem
    rcases hVMem with rfl | rfl | rfl <;> refine flag _ _ fun a => ?_
    · rw [S.projective_filtration_zero]; exact ge _
    · rw [S.projective_filtration_one_step, u]
    · rw [S.projective_filtration_infty]
      show S.toIntegerGrading.lowerTail (-⌈a - 1 / 2⌉) = _
      rw [lt, Int.cast_neg, neg_div, neg_neg]
  have e₂ := hL.hPreservesExtremal2 s
  rw [← map_three_points (K := K) p] at e₂
  rw [← supportFiberLimit_three_points_scaled, ← e₂]
  refine (dist_supportFiberLimit_le p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ node).trans_eq ?_)
  rw [Finset.card_map, card_prime_projective_line, nsmul_eq_mul]
  push_cast
  ring
end AuxiliaryTheory.PrimeCoordinates.FibreSystem
