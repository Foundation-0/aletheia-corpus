/- Reading edition
Collects explicit bounds on constants for trace descent, algebraic roots, power
absorption, conductor estimates and well-formedness, each controlled by tower-type
functions of a base parameter.
-/

import P.SpecialPoints.A.AckermannBoundMonotonicity
import P.PureShimura.E.ExponentBoundAndThreeAdicNormalSubgroup
import P.PureShimura.I.IdealDivisorCountsAndUnitModulus
import P.PureShimura.B.BoundedAlgebraicReductionModPrimes
import P.PureShimura.G.GaloisClosureAndFixingSubgroups
import P.PureShimura.W.WeylGroupFinitenessForLieBlocks
import P.PureShimura.C.CentralizerExtensionAndDenominatorBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.E
open Pointwise
theorem exists_trace_descent_constant {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) {c : ℕ} (_ : c ≤ bitBound) : ∃ e ≤ PureShimuraBounds2.A 9 bitBound, PureShimuraBounds2.Setup6.frobeniusDegreeConst c e := ⟨2 * c + 2 * ((c + 1).factorial * 2 ^ c) * c, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun P X hX h0 h => by
  classical
  obtain ⟨y', p, b⟩ := h _ (Nat.find_spec h0)
  refine ⟨_, Nat.find_spec h0, ?_⟩
  replace b := (Nat.cast_le.2 (Nat.find_min' h0 p)).trans b
  generalize Nat.find h0 = y at b
  have hLogYNonneg := Real.log_natCast_nonneg y
  have hOneLeX : 1 ≤ X := by linarith
  rcases le_total (Real.log y) X with l | l
  · refine b.trans ((pow_le_pow_left₀ (by linarith) (show _ ≤ X ^ 2 by nlinarith) c).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hOneLeX le_self_add
  have hCastYPos : (0 : ℝ) < y := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at l; linarith))
  have e := Real.pow_div_factorial_le_exp _ hLogYNonneg (c + 1)
  rw [Real.exp_log hCastYPos, div_le_iff₀ (by positivity)] at e
  have hYLeTwoLogPow : (y : ℝ) ≤ (2 * Real.log y) ^ c := b.trans (pow_le_pow_left₀ (by linarith) (by linarith) c)
  have k : Real.log y ≤ ((c + 1).factorial * 2 ^ c : ℕ) := le_of_mul_le_mul_left (a := Real.log y ^ c) (by
    rw [← pow_succ]
    refine e.trans ((mul_le_mul_of_nonneg_right hYLeTwoLogPow (by positivity)).trans_eq ?_)
    push_cast
    ring) (pow_pos (by linarith) c)
  generalize (c + 1).factorial * 2 ^ c = K at k ⊢
  have k2 : 2 * Real.log y ≤ X ^ (2 * K) :=
    calc _ ≤ ((2 * K : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (2 * K) : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self.le
      _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (by norm_num) hX _
  refine hYLeTwoLogPow.trans ((pow_le_pow_left₀ (by linarith) k2 c).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ hOneLeX le_add_self⟩
end PureShimura2.E
namespace PureShimura2.PadicLevelBounds.HasBoundedProjectiveCoords
open NumberField Finset
open Module (finrank)
open E (ComplexSubfield)
open GeometricPointStabilizers.HasBoundedProjectiveCoords (exists_complex_auto_extending)
theorem exists_bounded_constant (d : ℕ) : ∃ c ≤ (d.factorial + d * d) * 2, PureShimuraBounds2.Setup6.projectionBoundConst d c := ⟨(d.factorial + d * d) * 2, le_rfl, fun F K _ _ S H hd e l h => by
  let _ := (IntermediateField.inclusion l).toRingHom.toAlgebra
  refine (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natAbs_dvd_natAbs.2 (discr_dvd_discr K F))).trans ?_
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set F, ∀ k z, z ∈ T k ↔ IsIntegral ℤ z ∧ ∀ φ : F →+* ℂ, ‖φ z‖ ≤ ((H + 2) ^ k : ℕ) :=
    ⟨fun k => {z | _}, fun _ _ => Iff.rfl⟩
  have m : Monotone fun k => Submodule.span ℚ (T k) := fun i j c => Submodule.span_mono fun z a => (hT _ _).2
    (((hT _ _).1 a).imp_right fun b φ => (b φ).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) c)))
  obtain ⟨k, hkAdjoint, k2⟩ := exists_stabilize_of_monotone m
  have t := (congrArg IntermediateField.toSubalgebra e).trans
    (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z c => (h z c).1.tower_top.isAlgebraic)
  have a : ∀ z (c : z ∈ Algebra.adjoin ℚ S), ∀ y ∈ Submodule.span ℚ (T k), (⟨z, t.ge c⟩ : F) * y ∈ Submodule.span ℚ (T k) :=
    fun z c => by
      induction c using Algebra.adjoin_induction with
      | mem z c =>
        refine fun y b => Submodule.span_le (p := (Submodule.span ℚ (T k)).comap (LinearMap.mulLeft ℚ _)).2
          (fun y b => k2 (Submodule.subset_span ((hT _ _).2 ⟨((isIntegral_algebraMap_iff (B := ℂ)).1 (h z c).1).mul
            ((hT _ _).1 b).1, fun φ => ?_⟩))) b
        obtain ⟨s, hs⟩ := exists_complex_auto_extending (algebraMap F ℂ) φ
        rw [LinearMap.mulLeft_apply, map_mul, norm_mul, pow_succ', Nat.cast_mul, ← hs]
        exact mul_le_mul (((h z c).2 s).trans (Nat.cast_le.2 (Nat.le_add_right _ _))) (((hT _ _).1 b).2 φ) (norm_nonneg _)
          (Nat.cast_nonneg _)
      | algebraMap q => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (Algebra.smul_def q y)).mp (Submodule.smul_mem _ q b)
      | add x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (add_mul _ _ y)).mpr (add_mem (u y b) (v y b))
      | mul x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (mul_assoc _ _ y)).mpr (u _ (v y b))
  refine (log_discr_le_of_bounded_span (T := T d) (fun z _ => m (hkAdjoint.trans hd) ((congrArg (· ∈ Submodule.span ℚ (T k)) (mul_one z)).mp
    (a z (t.le z.2) 1 (m k.zero_le (Submodule.subset_span ((hT _ _).2 ⟨isIntegral_one, by simp⟩)))))) fun z => (hT _ _).1).trans ?_
  rw [pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul ((Nat.factorial_le hd).trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_right (by positivity) hd)) 2⟩
end PureShimura2.PadicLevelBounds.HasBoundedProjectiveCoords
namespace PureShimura2.E.galoisDescent2
open Polynomial
open W (IsBoundedAlgebraic)
open Transfer4 (RulePiece)
theorem exists_bounded_constant3 {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) (S : Scheme2) (D : Datum2) (_ : (S.C D).r 3 ≤ bitBound) : ∃ c ≤ PureShimuraBounds2.A 9 bitBound, PureShimuraBounds2.Setup6.envelopeAuxConst S D c := ⟨(S.C D).r 3 + 4, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun y k η ⟨hy, fd, _, _⟩ ⟨hFinite36, s, s0, hs⟩ => by
  choose N hPos13 b hN using fun i => one2 (hs i).1 (hs i).2 hFinite36
  have hModel := ((S.C D).base 3 three_pos dvd_rfl).1.model
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => hPos13 i, ?_, fun p v d f => ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (hPos13 i).ne', pow_add]
    refine (Finset.sum_le_sum fun i _ => b i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ zero_le_two (le_add_of_nonneg_left (by positivity)) _))
      (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le
  replace hN := fun i => hN i p v (fun z => d (z.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) (f _ (hs i).1)
  have n1 : ∀ i, (S.C D).θ 3 y i ≠ 0 → v.ν ((S.C D).θ 3 y i) = (v.ν s)⁻¹ := fun i z =>
    eq_inv_of_mul_eq_one_right ((map_mul _ _ _).symm.trans ((hN i).1 (mul_ne_zero s0 z)))
  obtain ⟨i₀, z₀⟩ := Function.ne_iff.1 (hModel.ne y hy)
  have neg_one_zpow_mul_self3 : Transfer4.digitIndex (S.C D) v y = (v.ν s)⁻¹ := le_antisymm (Real.iSup_le (fun i => by
      by_cases z : (S.C D).θ 3 y i = 0
      · rw [z, map_zero]; positivity
      · exact (n1 i z).le) (by positivity))
    ((n1 i₀ z₀).symm.trans_le (le_ciSup (f := fun i => v.ν ((S.C D).θ 3 y i)) (Set.finite_range _).bddAbove i₀))
  obtain ⟨T, hTMem, hT⟩ := hModel.ratIndicator y hy
  refine ⟨hy, ⟨T, hTMem, ?_⟩, fun i j ε e => ?_⟩
  · rw [map_prod, neg_one_zpow_mul_self3, Finset.prod_congr rfl fun i m => n1 i (Finset.prod_ne_zero_iff.1 hT i m), Finset.prod_const]
  by_cases z : (S.C D).θ 3 y j = 0
  · exact ⟨0, by simpa [z] using e⟩
  rw [← mul_div_mul_left _ _ s0]
  have u := (hN j).1 (mul_ne_zero s0 z)
  have le := hStepLe3 v (hs i).2.1
  obtain ⟨q, d⟩ := (hN i).2 ε e
  obtain ⟨q', d'⟩ := (hN j).2 _ (lt_min e one_pos)
  generalize s * (S.C D).θ 3 y i = a at d le
  generalize s * (S.C D).θ 3 y j = b at d' u
  have u' := first_joint_of_inputs v u (d'.trans_le (min_le_right _ _))
  have hNeZero := v.ν.ne_zero_iff.1 (u.trans_ne one_ne_zero)
  have q0 := v.ν.ne_zero_iff.1 (u'.trans_ne one_ne_zero)
  refine ⟨q / q', ?_⟩
  rw [Rat.cast_div, div_sub_div _ _ hNeZero q0, map_div₀, map_mul, u, u', mul_one, div_one,
    show a * q' - b * q = b * (a - q) + -(a * (b - q')) by ring]
  refine (v.add7 _ _).trans_lt (max_lt ?_ ?_)
  · rwa [map_mul, u, one_mul]
  · rw [v.ν.map_neg, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) le).trans_lt (d'.trans_le (min_le_left _ _))⟩
end PureShimura2.E.galoisDescent2
namespace PureShimura2.E.galoisDescent2
open Polynomial NumberField Module
open W (IsBoundedAlgebraic)
theorem exists_algebraic_root_constant {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) (S : Scheme2) (D : Datum2) (az : PureShimuraBounds2.flagWeightsSatisfy bitBound ((S.C D).ζ 3)) : ∃ c ≤ PureShimuraBounds2.A 9 bitBound, PureShimuraBounds2.Setup6.envelopeConst S D c := by
  obtain ⟨bs, al⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨m, c, cl, m0, hm⟩ := PureShimuraBounds2.Setup6.exists_int_multiple_bounded az
  have : bitBound ≤ bitBound := le_rfl
  replace cl : c ≤ PureShimuraBounds2.A 2 bitBound := cl.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  refine ⟨c + 7, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun y k η ⟨hy, fd, hCond, rk⟩ ⟨hFinite36, s, s0, hs⟩ => ?_⟩
  obtain ⟨j, z⟩ := Function.ne_iff.1 (bs.model.ne y hy)
  obtain ⟨N, w, hPos13, e, hw, -⟩ := norm2 (hs j).1 (hs j).2 (mul_ne_zero s0 z)
  have hWSNeZero : w * s ≠ 0 := mul_ne_zero (by rintro rfl; exact Int.cast_ne_zero.2 hPos13 (e.symm.trans (mul_zero _))) s0
  have hb : ∀ i, IsBoundedAlgebraic (finrank ℚ k * η) (w * s * (S.C D).θ 3 y i) := fun i =>
    (mul_assoc w s _).symm ▸ W.CramerKernelSpan.mono (W.CramerKernelSpan.mul hw (hs i).2) (le_of_eq (by ring))
  obtain ⟨G, hG⟩ : ∃ G : Set ℂ, G = insert (m * (S.C D).ζ 3) (Set.range fun i => w * s * (S.C D).θ 3 y i) := ⟨_, rfl⟩
  have le : IntermediateField.adjoin ℚ G ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact mul_mem (intCast_mem k m) hCond
    · have := mul_mem (intCast_mem k N) (rk i j)
      rw [← e] at this
      have z' : (S.C D).θ 3 y j ≠ 0 := z
      rwa [show s * (S.C D).θ 3 y j * w * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) = w * s * (S.C D).θ 3 y i by field_simp] at this)
  haveI := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  haveI : NumberField (IntermediateField.adjoin ℚ G) := ⟨⟩
  have hScaledThetaMemAdjoin : ∀ i, w * s * (S.C D).θ 3 y i ∈ IntermediateField.adjoin ℚ G := fun i =>
    IntermediateField.subset_adjoin _ _ (hG ▸ Or.inr ⟨i, rfl⟩)
  have p0 : 0 ≤ finrank ℚ k * η := by positivity
  refine ⟨_, inferInstance, le, ⟨hy, inferInstance, ?_, fun i i' => mul_div_mul_left _ _ hWSNeZero ▸ div_mem (hScaledThetaMemAdjoin i) (hScaledThetaMemAdjoin i')⟩,
    ⟨p0, _, hWSNeZero, fun i => ⟨hScaledThetaMemAdjoin i, hb i⟩⟩, (log_discr_le_of_bounded_span (span_bounded_algebraic_eq_top (B := finrank ℚ k * η + c) (by positivity) ?_)).trans ?_⟩
  · have := div_mem (IntermediateField.subset_adjoin ℚ G (hG.ge (Or.inl rfl))) (intCast_mem _ m)
    rwa [mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 m0)] at this
  · rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact W.CramerKernelSpan.mono hm (le_add_of_nonneg_left p0)
    · exact W.CramerKernelSpan.mono (hb i) (le_add_of_nonneg_right c.cast_nonneg)
  · have d1 : (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) ≤ finrank ℚ k := Nat.cast_le.2
      (LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
        (IntermediateField.inclusion_injective le))
    have d0 := (finrank ℚ (IntermediateField.adjoin ℚ G)).cast_nonneg (α := ℝ)
    generalize (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) = d₀ at d0 d1
    generalize (finrank ℚ k : ℝ) = d at d1
    obtain ⟨T, hT⟩ : ∃ T, T = d + η + 2 := ⟨_, rfl⟩
    rw [← hT]
    have hTwoLeT : 2 ≤ T := by linarith
    have a1 : d₀ ≤ T := by linarith
    have a2 : d ≤ T := by linarith
    have a3 : η ≤ T := by linarith
    have hCLeTPow : (c : ℝ) ≤ T ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hTwoLeT c)
    have hOneLeTPow : 1 ≤ T ^ c := one_le_pow₀ (by linarith)
    have hOneLeTMulT : 1 ≤ T * T := by nlinarith
    have a7 : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two hTwoLeT 3
    have hdNonneg2 : 0 ≤ d := d0.trans d1
    rw [pow_add]
    generalize T ^ c = Y at hCLeTPow hOneLeTPow
    calc _ ≤ 2 * (T * (T * (T * T * 1 + 1 * Y) + T * 1 * 1)) := by simp only [mul_one, one_mul]; gcongr
      _ ≤ 2 * (T * (T * (T * T * Y + T * T * Y) + T * (T * T) * Y)) := by gcongr
      _ = 6 * (T ^ 4 * Y) := by ring
      _ ≤ T ^ 3 * (T ^ 4 * Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
end PureShimura2.E.galoisDescent2
namespace PureShimura2.EffectiveLieBound
open NumberField Module
open E (ComplexSubfield BoundedFrobeniusPrime)
open Cardinal
theorem exists_power_absorbing_constant (c₁ e : ℕ) : ∃ C ≤ 4 ^ (2 * c₁ + e + 3), 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have hSqLe := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have hPowGe : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, ht ▸ le_rfl, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC
theorem exists_conductor_constant {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) (hFrobPrime : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.frobeniusPrimeConst c) (hCoordDen : PadicFrobeniusLift.CoordinateDenominatorBound) (hD : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.fieldEnlargementConst c) (hR : _root_.Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) : ∃ c ≤ PureShimuraBounds2.A 9 bitBound, PureShimuraBounds2.Setup6.globalConst c := by
  classical
  obtain ⟨c₁, _, hc₁⟩ := hFrobPrime
  obtain ⟨c₂, _, hc₂⟩ := hD
  obtain ⟨C, hCFirst, hCSecond, hCA⟩ := exists_power_absorbing_constant c₁ ((c₂ + 2) * c₁)
  refine ⟨C, hCFirst.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods), fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, hkSpec⟩ := hO
  have hNumField : NumberField k := ⟨⟩
  obtain ⟨L, hFixed⟩ := exists_fixed_subfield2 k N
  have hLocalData : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((hFixed y).1 hy).2 σ hσ
  have hLLe : L ≤ galoisClosure k := fun y hy => ((hFixed y).1 hy).1
  have hFinite : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion hLLe).toLinearMap
      fun a b h => (IntermediateField.inclusion hLLe).toRingHom.injective h
  have hNumFieldL : NumberField L := ⟨⟩
  have hNLe : N ≤ hgLe2 L := fun σ hσ => (mem_fixingSubgroup_iff IsIntegralAutomorph).2 fun y hy => hLocalData σ hσ y hy
  have hIndexNe : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le hkSpec
    rw [fixing_subgroup_index_eq_finrank k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le hNLe
    rw [fixing_subgroup_index_eq_finrank L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hIndexNe) this
  have hClosed : ∀ (σ : IsIntegralAutomorph) (x : ℂ), x ∈ galoisClosure k → σ x ∈ galoisClosure k := fun σ x hx =>
    (restrict_to_closure_apply k σ ⟨x, hx⟩) ▸ (restrictToClosure k σ ⟨x, hx⟩).2
  have hInvMem : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨hAdjoin7, hfix⟩ := (hFixed x).1 hx
    refine (hFixed _).2 ⟨hClosed _ _ hAdjoin7, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let invHom : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, hInvMem x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : IsIntegralAutomorph))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : IsIntegralAutomorph) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : IsIntegralAutomorph))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : IsIntegralAutomorph) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := invHom.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have hRestrict : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let fixedField2 := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have hNumFieldF : NumberField fixedField2 := ⟨⟩
  have hGalois : IsGalois fixedField2 L := is_galois_fixed_field _
  let σ : L ≃ₐ[fixedField2] L := zpowersFixedEquiv σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨smallSet, hSetEq⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have hSetMem : ∀ b, b ∈ smallSet ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [hSetEq, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ smallSet, b := ⟨_, rfl⟩
  have hDiscPos : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ smallSet, b := Finset.prod_pos fun b hb => ((hSetMem b).1 hb).2.1
  have hrPos : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr hDiscPos) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, hFrob, hSpec⟩ := hc₁ fixedField2 L σ r' hrPos
  have hDiscDvd : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ smallSet, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans hDiscDvd)
  obtain ⟨v, hvSpec, hv, -, -⟩ := hCoordDen fixedField2 L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm hFrob
  have hρ : τ⁻¹ * v.σ ∈ N := mem_of_fixes_fixed_field2 k N hkSpec _ fun x hAdjoin7 hfix => by
    have hxL : x ∈ L := (hFixed x).2 ⟨hAdjoin7, hfix⟩
    have e' : v.σ x = τ x := (hv ⟨x, hxL⟩).trans (hRestrict ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have hPrimeSub : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨hPrime, hDvd, -⟩ := hℓ
    refine ⟨hPrime, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, hSpec2⟩ := hR L ℓ hPrime (Int.natCast_dvd.2 hDvd)
    exact hSpec2 (hLocalData σ' (hU ℓ O σ' hPrime hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have hPrimeFactorsNeZero : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg hPrimeSub fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (hPrimeFactorsNeZero ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 hPrimeFactorsNeZero)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have hLogRNonneg : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have hIndexNonneg : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hLogRLeA : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have hLogANonneg : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hLogALeA : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogDiscrLePow : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans hLogRLeA) hS0 (by positivity)
  have hLogDiscrNonneg : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have hLogRPrimeEq : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ smallSet, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ smallSet, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have neg_one_zpow_mul_self3 : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have hCastFactorsNeZero : ∀ b ∈ smallSet, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((hSetMem b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 neg_one_zpow_mul_self3) (Finset.prod_ne_zero_iff.2 hCastFactorsNeZero), Real.log_mul n1 neg_one_zpow_mul_self3,
      Real.log_prod hCastFactorsNeZero]
  have hSumLogLe : ∑ b ∈ smallSet, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ smallSet, Real.log b ≤ ∑ b ∈ smallSet, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((hSetMem b).1 hb).2.1) ((hSetMem b).1 hb).2.2
      _ = smallSet.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSetEq ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) hLogANonneg)
  have hALePow : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hPowSuccLe : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSqLePow : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left hLogALeA (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) hLogANonneg) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left hSqLePow (Nat.cast_nonneg _)
  have hRankLogSumLe : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [hLogRPrimeEq]
    push_cast
    nlinarith
  have hRankLogSumNonneg : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := hSpec
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ hRankLogSumNonneg hRankLogSumLe _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, hvSpec, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ smallSet, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((hSetMem p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩
end PureShimura2.EffectiveLieBound
namespace PureShimura2.EffectiveLieBound
open Matrix LieModule LieAlgebra PureShimura2.L
open PadicLevelBounds (Condition RootDecomposition)
open GeometricPointStabilizers (centralizerSet lieNormalizer)
open LieAlgebra.IsKilling
theorem exists_wellformed_constant_pow (n : ℕ) : ∃ c ≤ n ^ n, PureShimuraBounds2.Setup6.dimensionConst2 n c := by
  exact ⟨n ^ n, le_rfl, fun L e 𝔰 _ hs hc => ⟨WellFormed.fin hs hc, WellFormed.le_span_mulVec_image hs hc, WellFormed.span_bounded_elements_eq_top hs hc⟩⟩
end PureShimura2.EffectiveLieBound
namespace PureShimura2.EffectiveLieBound
open Matrix
theorem primeToPTorsion_of_core_inputs {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (D : Datum2) (scaleChain : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.ProjectionAndSpanExponent D c) : ∃ c ≤ PureShimuraBounds2.A 9 bitBound, PureShimuraBounds2.Setup6.orbitConst D c := by
  obtain ⟨c, _, hc⟩ := scaleChain
  refine ⟨((c + 1) * c + 1) * c + 1, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun y U t B h hProp => ?_⟩
  have r := framework_extension_properties overflow_le_bucket_capacity minLie main_statement_of_component_inputs y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, exists_regular_element_in_sup main_statement_of_component_inputs y U t B h hProp⟩, denominator_bound_of_framework minLie main_statement_of_component_inputs c hc y U t B h, r.2.1, r.2.2⟩
end PureShimura2.EffectiveLieBound
