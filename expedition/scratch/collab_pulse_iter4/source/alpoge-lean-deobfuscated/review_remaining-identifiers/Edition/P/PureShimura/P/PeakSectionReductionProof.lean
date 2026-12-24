/- Reading edition
Shifts the separated kernel sum bound to a higher level and combines numerical domain
bounds with kernel sums and reduction theory to establish the peak section approximation
reduction.
-/

import P.PureShimura.P.PoincareSeriesPeakFunctions
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.N.NumericalDomainAndReductionBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex Filter Topology
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2 ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (arithmeticAction_mul_apply arithmeticAction_mem_of_terms finite_coord_valuations_below_one action_mul6 matrixPointMap_mem_polyGrowth base_point_mem_domain one_le_one_add_norm3 arithmeticAction_one_apply)
open Z.Lower (isAut_unipotent_real)
section Approximation6
variable {D : Datum2} {x y z : Vec2 D.n ℝ} {c k : ℕ} {γ : IntGL D.n} {ι : Type}
theorem kernel_bound_higher_level (h : SeparatedKernelSumBound) : uniformInDimension (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 17)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) SeparatedSumBound := fun n => (h n).imp_of_const fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 hrZeroCond hExpLe24 sep hSep9 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(rho2 D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, dist_self_eq_zero]))]
  refine a.2 D l δ R k _ x hx d0 d1 hrZeroCond hExpLe24 fun y m => ?_
  obtain ⟨i, hiMem, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, hSep9 i hiMem, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
attribute [local irreducible] rho2 domainSeparation EntrywiseAnalyticAt.blockMinGram Datum2.idx5
variable (cn : ProjectiveThetaImageInvariance) (modelDim3 : ModelDimensionFormula)
include cn
include modelDim3
end Approximation6
set_option maxHeartbeats 1000000 in
theorem peak_section_reduction_holds (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : PeakSectionReduction := fun modelDim3 nu ta hBound41 n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := kernel_bound_higher_level ta n
  obtain ⟨growthExponent, hBound41⟩ := hBound41 n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  try have hEqA := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hK
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  try have hEqA := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hA
  refine ⟨4 * growthExponent + A + K, fun D X hn hs hX Z k y b ℓ hy2 hk hb hl => ?_⟩
  have hy : y ∈ D.X := hy2.1
  have N : RhoComparison c₀ D := fun x a y b => let ⟨u1, hLeMul3, hMemCover2, u4, _⟩ := nu D hn x a y b
    ⟨u1, hLeMul3, hMemCover2, ((modelDim3 D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ growthExponent := ⟨_, rfl⟩
  rw [← hW] at hk
  have hPowDiv2 : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have hKBounds : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have hKLeA : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have hATPowLeK : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * growthExponent) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left hPowDiv2 A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * growthExponent) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * growthExponent + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have hALeATPow : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have hCTwoLeK : c₂ ≤ k := by omega
  have hCProdLeK : c₀ * c₂ * 2 ≤ k := by omega
  have hCZeroLeK : c₀ ≤ k := by omega
  have hOneLeK : 1 ≤ k := by omega
  have hFourTLeK : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨tReal, hTRealEq⟩ : ∃ tReal : ℝ, tReal = ((X : ℝ) + Z + 2) ^ growthExponent := ⟨_, rfl⟩
  have hTCastEq : (T : ℝ) = tReal := by rw [hTRealEq, hT, hW]; push_cast; ring
  have hTRealPos : 0 < tReal := hTCastEq ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have hOneLeTReal : 1 ≤ tReal := hTCastEq ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = tReal⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 hTRealPos
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ hOneLeTReal
  have hOneLeKReal : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK
  have hOneLeKDelta : 1 ≤ (k : ℝ) * δ := by
    have : tReal ≤ k := hTCastEq ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ hTRealPos, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ hOneLeKDelta (by positivity)]) _
  have hDeltaLeDisplacement : ∀ γ : IntGL D.n, γ ∈ D.level2 3 → γ ≠ 1 → δ ≤ domainSeparation D y (act2 γ y) := fun γ m ne => by
    have := ((hBound41 D X hn hs hX 3 Z y hy2).2 γ m ne (dvd_refl 3)).1
    rw [← hTRealEq] at this
    refine le_of_mul_le_mul_left ?_ hTRealPos
    rw [hδ, mul_inv_cancel₀ hTRealPos.ne']
    exact this
  have hOrbitSeparation : ∀ γ γ' : D.level2 3, γ ≠ γ' → δ ≤ domainSeparation D (act2 γ.1⁻¹ y) (act2 γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← dist_invariant_of_aut cn (isAut_unipotent_real γ.2), ← arithmeticAction_mul_apply, ← arithmeticAction_mul_apply, mul_inv_cancel, arithmeticAction_one_apply]
    exact hDeltaLeDisplacement _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have hFiniteSumBound : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.level2 3)) (x : Vec2 D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ domainSeparation D x (act2 γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(rho2 D x (act2 γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx hrZeroCond hExpLe24 hSep9 => ta D hn (D.level2 3) (fun γ => act2 γ.1⁻¹ y) δ R k' s x hx d0 d1 hrZeroCond hExpLe24
      (fun γ => ⟨arithmeticAction_mem_of_terms (isAut_unipotent_real (inv_mem γ.2)) hy, fun γ' ne => hOrbitSeparation γ γ' ne⟩) hSep9
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, hPowerBound, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (hPowerBound.trans ?_))
    calc (c₀ : ℝ) * min 1 (domainSeparation D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : Vec2 D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have hPsiNormBound : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.polynomialGrowthFunctions := ⟨((modelDim3 D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact hPsiNormBound x hx⟩
  have hSqrtRhoSummable : Summable fun γ : D.level2 3 => √(rho2 D D.y₀ (act2 γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      hFiniteSumBound 0 (c₂ * 2) s _ base_point_mem_domain le_rfl (by omega) fun _ _ => dist_nonneg3 base_point_mem_domain
  have hSqrtGramPos : ∀ x ∈ D.X, 0 < √(blockMinGram D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have hWeightedTermBound : ∀ x ∈ D.X, ∀ γ : D.level2 3, ‖ψ (act2 γ.1 x) * kernelTerm k y γ.1 x‖ * √(blockMinGram D x ^ k) ≤
      (1 + c₀) * √(rho2 D x (act2 γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (kernel_term_norm_eq cn modelDim3 γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (hPsiNormBound _ (arithmeticAction_mem_of_terms (isAut_unipotent_real γ.2) hx)) (Real.sqrt_nonneg _)
  have hPsiMulSummable : ∀ x ∈ D.X, Summable fun γ : D.level2 3 => ψ (act2 γ.1 x) * kernelTerm k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      hFiniteSumBound 0 k s x hx le_rfl hCTwoLeK fun _ _ => dist_nonneg3 hx).mul_left (1 + (c₀ : ℝ))).div_const (√(blockMinGram D x ^ k)))
      fun γ => (le_div_iff₀ (hSqrtGramPos x hx)).2 (hWeightedTermBound x hx γ)
  refine ⟨fun x => ∑' γ : D.level2 3, ψ (act2 γ.1 x) * kernelTerm k y γ.1 x,
    poincare_series_automorphic cn modelDim3 height_bound_of_offdiag N p0 le_rfl hy (e := c₂) hCProdLeK hSqrtRhoSummable hψ hPsiNormBound, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (hPsiMulSummable x hx).hasSum.mul_right (√(blockMinGram D x ^ k) : ℂ)
    have := norm_hasSum_le_of_partial_bound hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hWeightedTermBound x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (hFiniteSumBound 0 k s x hx le_rfl hCTwoLeK fun _ _ => dist_nonneg3 hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * growthExponent + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * growthExponent + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have hDistLeInvSq : domainSeparation D y x ≤ 1 / k ^ 2 := dist_eq_quadratic_form.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have hInvSqLeQuarterDelta : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have hFourTRealLeK : 4 * tReal ≤ (k : ℝ) := by rw [← hTCastEq]; exact_mod_cast hFourTLeK
      rw [hδ, show tReal⁻¹ / 4 = 1 / (4 * tReal) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hDistLeOne : domainSeparation D y x ≤ 1 := hDistLeInvSq.trans (hInvSqLeQuarterDelta.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have hRNonneg : 0 ≤ R := hR ▸ by positivity
    have hSep9 : ∀ γ : D.level2 3, γ ≠ 1 → R ≤ domainSeparation D x (act2 γ.1⁻¹ y) := fun γ ne => by
      have a := hDeltaLeDisplacement _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : domainSeparation D y (act2 γ.1⁻¹ y) ≤ 2 * domainSeparation D y x + 2 * (2 ^ c₀ * domainSeparation D x (act2 γ.1⁻¹ y)) := N.hTriangleMeet hy hx hDistLeOne
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.idx5 (tensor2 D y) x ^ k / (√(blockMinGram D y ^ k) : ℂ) := ⟨_, rfl⟩
    have hPairAux := ((modelDim3 D y hy).2.2.1 x hx).2.1
    have s0 : (√(blockMinGram D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hSqrtGramPos y hy).ne'
    have h1 : kernelTerm k y 1 x * G = 1 := by
      rw [hG, kernelTerm, show domainActionMatrix D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have hNormGMulSqrtRho : ‖G‖ * √(rho2 D x y ^ k) = √(blockMinGram D x ^ k) := by
      have t1 := (kernel_term_norm_eq (k := k) cn modelDim3 (one_mem (D.level2 3)) hx hy).2
      rw [inv_one, EntrywiseAnalyticAt.P.arithmeticAction_one_apply] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ rho2 D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have hDistNonneg : 0 ≤ domainSeparation D y x := dist_nonneg3 hy
      have hDistPowBound : (1 + domainSeparation D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have hExponentMulInvSqLeOne : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCZeroLeK) (by positivity)
      have e1 : (1 + domainSeparation D y x) ^ (c₀ * k) ≤ 3 := hDistPowBound.trans (one_add_pow_le_three (by positivity) hExponentMulInvSqLeOne)
      have hrZeroCond : 0 ≤ rho2 D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ rho2 D x y ^ k * (1 + domainSeparation D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have hRhoMulPowBound : rho2 D x y ^ k * (1 + domainSeparation D y x) ^ (c₀ * k) ≤ rho2 D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 hrZeroCond
      linarith
    have sr : 1 / 2 ≤ √(rho2 D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.level2 3, ‖ψ (act2 γ.1 x) * kernelTerm k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(rho2 D x (act2 γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact mul_le_of_half_le_factor (norm_nonneg _) (norm_nonneg _) sr (by rw [hNormGMulSqrtRho]; exact hWeightedTermBound x hx γ)
    have h := (hPsiMulSummable x hx).hasSum.mul_right G
    have t1 : ψ (act2 (1 : D.level2 3).1 x) * kernelTerm k y (1 : D.level2 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, arithmeticAction_one_apply, mul_assoc, h1, mul_one]
    have key := norm_hasSum_le_of_partial_bound (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.level2 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((hFiniteSumBound R k (s.erase 1) x hx hRNonneg hCTwoLeK fun γ m => hSep9 γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have hOneLeV : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := cubic_le_pow_of_large K V k K1 hOneLeV (le_of_eq_of_le (by rw [hA, hV]; ring) hATPowLeK)
    have hRDivCTwoEq : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact inv_div_eq_one_div_nat_cast tReal T c₀ c₂ hTCastEq hTRealPos p2
    have hKCastEq : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact weighted_tail_le_inv_cube K V k c₀ c₂ R hRDivCTwoEq hKCastEq ar hOneLeK
end PureShimura2.SubdataAndModularForms
