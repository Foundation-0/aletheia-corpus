/- Reading edition
Deduces an effective Ackermann-scale constant bound for the torus element witness of a Lie
domain from a bounded stabilizer constant and dimension bounds.
-/

import P.PureShimura.P.PrimeReductionStatementsAndAssembly
import P.PureShimura.I.IntegralProjectionsAndHeightEstimates

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix
open Polynomial GeometricPointStabilizers.SpecialPointTorsion PureShimura2.L
open Transfer4 (queryKey Lower2)
theorem exists_torus_element_witness_bound {bound22 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bound22) (D : Datum2) (hn : D.n ≤ bound22) {mm : ℕ} (_ : mm ≤ bound22) (hExistsCode : ∃ c ≤ bound22, PureShimuraBounds2.Setup6.stabilizerConst ((mm + 1) * (1 + D.n + D.n)) c) :
    ∃ c ≤ PureShimuraBounds2.A 14 bound22, PureShimuraBounds2.Setup6.torusElementWitness D mm c := by
  obtain ⟨c, _, hExistsCode⟩ := hExistsCode
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, hExpDef⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨(mm + 1) * (c + e1 + e2 * D.n), by subst hExpDef he1; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun 𝔱 x B₀ a f d hData hT mp => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = mm * B₀ := ⟨_, rfl⟩
  set ι := Int.castRingHom ℂ
  set intAd := ad D.L ℤ a
  set complexAd := intAd.map ι
  have hRatAdEqCast : ad D.L ℚ (matrixCentralizer a) = queryKey intAd := (scaleFactor5.SpecialPointStructure.ad_map_ringHom (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (matrixCentralizer a)).map (Rat.cast : ℚ → ℂ) = complexAd := hRatAdEqCast ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := hData.1
  have H : LinearGroup.IsKilledByAd D x (matrixCentralizer a) := by
    show ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0) ?_ ?_ ?_ ?_ hData.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [ad_mul_vec_antisymm, ad_rat_cast_real, realMatrix_mulVec_cast, show ad D.L ℚ (matrixCentralizer a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [countable_algebraicClosure_rat]
    · rw [ad_zero, zero_mulVec]
    · intro y z _ _ hy hz; rw [ad_add, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [ad_smul, smul_mulVec, hy, smul_zero]
  have hAdExistence := @ex D x hx (matrixCentralizer a) H complexAd hA
  have ex' : ∀ hSqLeCube M2 : SquareMatrix D.n ℂ, (∀ μ ∈ SubFamily complexAd, ∀ v, complexAd *ᵥ v = μ • v → hSqLeCube *ᵥ v = M2 *ᵥ v) → hSqLeCube = M2 :=
    fun hSqLeCube M2 hh => hAdExistence fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, hSpectrumAux⟩ := toFamily2 intAd
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → complexAd *ᵥ v = μ • v → ‖μ‖ ≤ B₀ := fun μ v z e => by
    have t := aeval_mulVec_eigen e (f.map ι)
    rw [← map_aeval_eq_aeval_map5, hT.right_base_of_compatible_forms.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.right_base_of_compatible_forms.2.2.2.2 μ (mem_rootSet.2 ⟨hT.right_base_of_compatible_forms.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have hEigenNormBound : ∀ μ ∈ SubFamily complexAd, ‖μ‖ ≤ B₀ := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨𝓡, hR⟩ : ∃ 𝓡 : Set ℂ, 𝓡 = (fun p : ℕ × ℂ => p.1 * p.2) '' Set.Iic mm ×ˢ SubFamily complexAd := ⟨_, rfl⟩
  have sk : ∀ k ≤ mm, ∀ {μ}, μ ∈ SubFamily complexAd → k * μ ∈ 𝓡 := fun k h μ m => hR.ge ⟨(k, μ), ⟨h, m⟩, rfl⟩
  have hEigenMemR : ∀ {μ}, μ ∈ SubFamily complexAd → μ ∈ 𝓡 := fun m => by simpa using sk 1 mp m
  have hScaledSpectrumSubset : ((mm : ℂ) * ·) '' SubFamily complexAd ⊆ 𝓡 := Set.forall_mem_image.2 fun _ => sk mm le_rfl
  have fn := (Set.finite_Iic mm).prod s1
  have hRb : ∀ μ ∈ 𝓡, IsIntegral ℤ μ ∧ ‖μ‖ ≤ B ∧ ∀ σ : ℂ ≃+* ℂ, σ μ ∈ 𝓡 := fun μ m₀ => by
    obtain ⟨⟨k, μ⟩, ⟨h, m⟩, rfl⟩ := hR.le m₀
    refine ⟨(isIntegral_natCast k).mul (hSpectrumAux μ m).1, ?_, fun σ => by simpa using sk k h ((hSpectrumAux μ m).2 σ)⟩
    rw [norm_mul, Complex.norm_natCast, hB, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 h) (hEigenNormBound μ m) (norm_nonneg _) mm.cast_nonneg
  obtain ⟨scaledAd, hScaledAdDef⟩ : ∃ scaledAd, scaledAd = mm • intAd := ⟨_, rfl⟩
  have eg : ∀ (μ : ℂ) v, complexAd *ᵥ v = μ • v → scaledAd.map ι *ᵥ v = (mm * μ) • v := fun μ v k => by
    rw [hScaledAdDef, ← RingHom.mapMatrix_apply, map_nsmul, smul_mulVec, mul_smul, Nat.cast_smul_eq_nsmul]; exact congrArg _ k
  obtain ⟨P, q, m, z₀, u⟩ := hExistsCode 𝓡 B (hR ▸ fn.image _) (by
    rw [hR]
    refine (Set.ncard_image_le fn).trans ?_
    rw [Set.ncard_prod, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
    exact Nat.mul_le_mul_left _ s2) hRb
  obtain ⟨sizeWitness, hPc, hqs, hm0, hz₀, hSizeAux, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ ((mm : ℂ) * ·) '' SubFamily complexAd, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [eval_specialized_sub_const, Int.cast_natCast, ← u.zero (hEigenMemR (.inl rfl)), sub_eq_zero]
    exact ⟨fun t => u.inj (hScaledSpectrumSubset hμ) (hEigenMemR (.inl rfl)) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, hRhoNeZero, hVSpec, hRhoVAux, hPowerEstimate⟩ := exists_integral_projection_scaled scaledAd _ (s1.image _) (fun hSqLeCube M2 hh => ex' hSqLeCube M2 fun μ m v k => hh _ ⟨μ, m, rfl⟩ v (eg μ v k)) _ hy0
  obtain ⟨C1, hCoeffBoundDef⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := hCoeffBoundDef ▸ abs_eval_nat_le_of_coeff_bound hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => hCoeffBoundDef ▸ abs_eval_nat_le_of_coeff_bound (hPc k).1 (hPc k).2 hz₀
  have hSpecializedDegreeLe : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans sizeWitness) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨evalBound, hEvalBoundDef⟩ : ∃ evalBound : ℕ, evalBound = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have hCoeffBoundPos : 0 < C1 := by rw [hCoeffBoundDef]; positivity
  have hEvalBoundPos : 0 < evalBound := by rw [hEvalBoundDef]; positivity
  have hRhoAbsLePow : ρ.natAbs ≤ evalBound ^ D.n := by
    have t := hPowerEstimate evalBound (by exact_mod_cast hEvalBoundPos) fun μ hμ => (norm_eval_le_of_coeff_bound4 hSpecializedDegreeLe hyc (hRb μ (hScaledSpectrumSubset hμ)).2.1).trans_eq (by rw [hEvalBoundDef]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (evalBound : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero hSizeAux hqz) hRhoNeZero), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have hTwoLeBAddTwo : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have hCoeffBoundLePow : C1 ≤ (B + 2) ^ e1 := by
      rw [hCoeffBoundDef, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self2 _ _) le_rfl) (Nat.pow_le_pow_left (le_add_two_pow_self2 _ _) _)
    have hEvalBoundLePow : evalBound ≤ (B + 2) ^ e2 := by
      calc evalBound = (c + 1) * (2 * C1) * (B + 1) ^ c := hEvalBoundDef
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self2 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact hTwoLeBAddTwo) hCoeffBoundLePow)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [hExpDef, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans hCoeffBoundLePow)) (hRhoAbsLePow.trans (Nat.pow_le_pow_left hEvalBoundLePow _))
      _ = (B + 2) ^ (c + e1 + e2 * D.n) := by rw [pow_add, pow_add, pow_mul]
      _ ≤ _ := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by have := @Nat.lt_pow_self mm (B₀ + 2) (by omega); rw [hB, pow_succ]; nlinarith) _
  · intro l _ N hl hN hCoprime
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have hQZeroModNeZero : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have hQAtZModNeZero : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have hRhoModNeZero : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have hPrimeNotDvdN : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 hCoprime)
    have fN : (N : ZMod l) ≠ 0 := fun h => hPrimeNotDvdN ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have hMapQEvalNeZero : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ hQAtZModNeZero
    have hQEvalNeZero : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => hMapQEvalNeZero (by rw [h, map_zero])
    obtain ⟨evalQuotient, hEvalSubEqMul⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have hQEvalFactor : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * evalQuotient) := by linear_combination hEvalSubEqMul
    have hu0 : (1 + N * w * evalQuotient : ℤ) ≠ 0 := fun h => hQEvalNeZero (by rw [hQEvalFactor, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_int_cast_eq]; exact Int.cast_ne_zero.2 hQEvalNeZero
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have hAevalZeroEqOne : aeval (0 : ℂ) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(hLePowOne P q _ 0).1, u.zero (hEigenMemR (.inl rfl)), ← (hLePowOne P q _ 0).2, inv_mul_cancel₀ n']
    have hAevalAddEqMul : ∀ μ ∈ 𝓡, ∀ ν ∈ 𝓡, μ + ν ∈ 𝓡 → aeval (μ + ν) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        aeval μ (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) * aeval ν (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) := fun μ m ν m' hSumMemR => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' hSumMemR)
      rw [eval_mul, eval_mul, ← (hLePowOne P q _ 0).2] at this
      rw [(hLePowOne P q _ _).1, (hLePowOne P q _ _).1, (hLePowOne P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    obtain ⟨Is, inv, fix⟩ := first_joint_of_inputs hx H hA hAevalZeroEqOne fun μ m ν m' h => hAevalAddEqMul μ (hEigenMemR m) ν (hEigenMemR m') (hEigenMemR h)
    have hAevalMulEqPow : ∀ μ ∈ SubFamily complexAd, ∀ k ≤ mm, aeval (k * μ) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) = aeval μ (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ k := fun μ m k => by
      induction k with
      | zero => intro; rw [Nat.cast_zero, zero_mul, hAevalZeroEqOne, pow_zero]
      | succ k i =>
        intro h
        have := sk _ h m
        rw [Nat.cast_succ, add_one_mul] at this ⊢
        rw [hAevalAddEqMul _ (sk k (by omega) m) μ (hEigenMemR m) this, i (by omega), pow_succ]
    have hAdPowEqScaledEval : aeval (ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ mm = aeval (queryKey scaledAd) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) :=
      Matrix.map_injective (algebraMap ℚ ℂ).injective (hAdExistence fun μ m _ v k => by
        simp only [← map_pow, map_aeval_eq_aeval_map5]
        rw [aeval_mulVec_eigen (M := (ad D.L ℚ (matrixCentralizer a)).map (algebraMap ℚ ℂ)) (hA.symm ▸ k :), aeval_mulVec_eigen (M := (queryKey scaledAd).map (algebraMap ℚ ℂ))
          ((congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Rat.cast_intCast _)).trans (eg μ v k)), eval_map_algebraMap, eval_map_algebraMap,
          map_pow, hAevalMulEqPow μ m mm le_rfl])
    set s := aeval (ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have hEigenActionAux : ∀ (A' : SquareMatrix D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, complexAd *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ SubFamily complexAd, -μ ∈ SubFamily complexAd → sg μ ∈ SubFamily complexAd) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg hMapped5 hEigenImageMem i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (hAdExistence (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : SquareMatrix D.n ℤ)).map ι) fun μ m m' v k => (mulVec_coeff_eigen P 0 (hMapped5 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.jets _ (hEigenMemR (hEigenImageMem μ m m'))).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have hAdIdentityCase := hEigenActionAux intAd id (fun μ v k => k) fun μ m _ => m
    have G2 := hEigenActionAux (-intAd) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, hFirstMatrixSpec⟩ := exists_integral_correction_matrix _ _ hAdIdentityCase N w q _ hQEvalFactor hu0 hSizeAux
    obtain ⟨H2, hSecondMatrixSpec⟩ := exists_integral_correction_matrix _ _ G2 N w q _ hQEvalFactor hu0 hSizeAux
    have hs : s = ((1 + N * w * evalQuotient : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • queryKey H1) := by
      rw [← hFirstMatrixSpec, ← aeval_int_cast_eq, ← evalTwo, ← hRatAdEqCast]
    have hs' : aeval (-ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * evalQuotient : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • queryKey H2) := by
      rw [← hSecondMatrixSpec, ← aeval_int_cast_eq, ← evalTwo, hRatAdEqCast, queryKey, queryKey, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (intAd.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (matrixCentralizer a)) _ = _
      rw [hRatAdEqCast]; exact evalTwo P q _ intAd
    generalize hu : (1 + N * w * evalQuotient : ℤ) = u at hs hs' hQEvalFactor hu0
    obtain ⟨ε, hNatAbsEqSignMul, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have hRatNatAbsEqSignMul : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, hNatAbsEqSignMul, Int.cast_mul]
    have hRatUNeZero : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - evalQuotient • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, aeval_mem_adjoin_singleton ℚ _, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hMapQEvalNeZero ?_)
        rw [hQEvalFactor, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) evalQuotient)
          rwa [show u - ↑N * w * evalQuotient = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hRatNatAbsEqSignMul]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hRatNatAbsEqSignMul]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hRatNatAbsEqSignMul]
      have hu' : (u : ℚ) = 1 + N * w * evalQuotient := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro testVector _
      set evalDiffAtZ := aeval scaledAd (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set evalDiffAtMultiple := aeval scaledAd (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set correctionMatrix : SquareMatrix D.n ℚ := 1 - (ρ : ℚ)⁻¹ • queryKey (V * evalDiffAtZ)
      have hRatRhoNeZero : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 hRhoNeZero
      have hCastMul : ∀ A X : SquareMatrix D.n ℤ, queryKey A * queryKey X = queryKey (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have hScaledAdMulCorrectionZero : queryKey scaledAd * correctionMatrix = 0 := by
        have e : correctionMatrix = (ρ : ℚ)⁻¹ • queryKey (ρ • 1 - V * evalDiffAtZ) := Matrix.ext fun i j => by
          simp only [correctionMatrix, queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, hCastMul, hRhoVAux]
        ext i j; simp [queryKey]
      have hcol : ∀ j, ad D.L ℚ (matrixCentralizer a) *ᵥ (fun k => correctionMatrix k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun hScaledAdMulCorrectionZero i) j
        rw [hScaledAdDef, show queryKey (mm • intAd) = (mm : ℚ) • queryKey intAd from (map_nsmul (Int.castRingHom ℚ).mapMatrix mm intAd).trans
          (Nat.cast_smul_eq_nsmul ℚ mm _).symm, Matrix.smul_mul] at this
        rw [hRatAdEqCast]; exact ((mul_eq_zero (a := (mm : ℚ)) (b := (queryKey intAd * correctionMatrix) i j)).1 this).resolve_left (Nat.cast_ne_zero.2 mp.ne')
      have hsP : s * correctionMatrix = correctionMatrix := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      replace hsP : s ^ mm * correctionMatrix = correctionMatrix := Nat.rec (motive := fun k => s ^ k * correctionMatrix = correctionMatrix) (by rw [pow_zero, one_mul])
        (fun k i => by rw [pow_succ, mul_assoc, hsP, i]) mm
      have hmem : (E.toPadicSquareMatrix correctionMatrix : SquareMatrix D.n ℚ_[l]) *ᵥ testVector ∈ hsCompat l 𝔱 := by
        have e : (E.toPadicSquareMatrix correctionMatrix : SquareMatrix D.n ℚ_[l]) *ᵥ testVector = ∑ j, testVector j • GeometricPointStabilizers.indexMap2 (fun k => correctionMatrix k j) := funext fun i => by
          simp [mulVec, dotProduct, E.toPadicSquareMatrix, GeometricPointStabilizers.indexMap2, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have hCastEvalDiff : queryKey evalDiffAtMultiple = (aeval (scaledAd.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have hMapped5 := map_aeval_eq_aeval_map5 (evalRingHom (q.eval 0 * N * w)) (scaledAd.map C) P
        rw [show (scaledAd.map C).map (evalRingHom (q.eval 0 * N * w)) = scaledAd from Matrix.ext fun i j => by simp] at hMapped5
        ext i j
        simp only [evalDiffAtMultiple, map_sub, aeval_C, ← hMapped5, Algebra.algebraMap_eq_smul_one, queryKey, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_int_cast_eq, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have hQSmulPowSubOne : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s ^ mm - 1) = queryKey evalDiffAtMultiple := by
        rw [hCastEvalDiff, hAdPowEqScaledEval, evalTwo, aeval_int_cast_eq, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hQEvalNeZero), one_smul]
      have hS := padic_cast_scaled_diff (l := l) hQSmulPowSubOne
      rw [padic_cast_one] at hS
      have hRhoSmulOneSubCorrection : ((ρ : ℤ) : ℚ) • (1 - correctionMatrix) = queryKey (V * evalDiffAtZ) := by
        simp only [correctionMatrix, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hRatRhoNeZero, one_smul]
      have hP := padic_cast_scaled_diff (l := l) hRhoSmulOneSubCorrection
      rw [padic_cast_one] at hP
      have hK : V * evalDiffAtMultiple * (V * evalDiffAtZ) = (ρ • 1 + V * (evalDiffAtMultiple - evalDiffAtZ)) * (V * evalDiffAtZ) := by
        calc V * evalDiffAtMultiple * (V * evalDiffAtZ) = V * evalDiffAtZ * (V * evalDiffAtZ) + V * (evalDiffAtMultiple - evalDiffAtZ) * (V * evalDiffAtZ) := by noncomm_ring
          _ = _ := by rw [hVSpec, add_mul, smul_mul, one_mul]
      have hEvalDiffMapEq : evalDiffAtMultiple.map φ = evalDiffAtZ.map φ := by
        simp only [evalDiffAtMultiple, evalDiffAtZ]
        rw [map_aeval_eq_aeval_map5, map_aeval_eq_aeval_map5, map_specialize_sub_const, map_specialize_sub_const, hφt]
      have hMapCorrectionEqScalar : φ.mapMatrix (ρ • 1 + V * (evalDiffAtMultiple - evalDiffAtZ)) = φ ρ • (1 : SquareMatrix D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ evalDiffAtMultiple, RingHom.mapMatrix_apply φ evalDiffAtZ, hEvalDiffMapEq, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hPrimeNotDvdDet : ¬ (l : ℤ) ∣ (ρ • 1 + V * (evalDiffAtMultiple - evalDiffAtZ)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, hMapCorrectionEqScalar, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ hRhoModNeZero e
      have hSP : (E.toPadicSquareMatrix (s ^ mm) : SquareMatrix D.n ℚ_[l]) * E.toPadicSquareMatrix correctionMatrix = E.toPadicSquareMatrix correctionMatrix :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.toPadicSquareMatrix correctionMatrix *ᵥ testVector, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact norm_sub_proj_le_norm_sub _ _ _ V evalDiffAtMultiple (V * evalDiffAtZ) _ ρ hQEvalNeZero hRhoNeZero hS hP hK hPrimeNotDvdDet hSP testVector
end PureShimura2.EffectiveLieBound
