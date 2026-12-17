/- Reading edition
Gives union bounds and an overflow probability estimate for residues near the modulus,
numeric threshold inequalities, and assembles them into universal constants for a window
transfer statement.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.S.ShiftStabilityOfApproximants

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.OverflowEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem prob_exists_le_sum7 {ι : Type} [Fintype ι] (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i, A i o) ≤ ∑ i, prob (A i) := by
  unfold prob
  have e : {o : SampleDomain | ∃ i, A i o} = ⋃ i, {o | A i o} := by ext; simp
  rw [e]
  exact measureReal_iUnion_fintype_le _

theorem probability_mono4 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem card_zmod_overflow_le2 (N N₁ : ℕ) [NeZero N] :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card ≤ N₁ := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card
      ≤ (Finset.Ico (N - N₁) N).card := by
        refine Finset.card_le_card_of_injOn (fun a => a.val) ?_ ?_
        · intro a ha
          have ha' : N ≤ a.val + N₁ := by simpa using ha
          have hl := ZMod.val_lt a
          simp only [Finset.mem_coe, Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico]
          omega
        · intro a _ b _ h
          exact ZMod.val_injective N h
    _ = N - (N - N₁) := Nat.card_Ico _ _
    _ ≤ N₁ := by omega

theorem prob_val_overflow_le {N N₁ : ℕ} [NeZero N] {ξ : SampleDomain → ZMod N} (hξ : Uniform2 ξ) :
    prob (fun o => N ≤ (ξ o).val + N₁) ≤ (N₁ : ℝ) / N := by
  rw [prob_uniform_pred hξ (fun a : ZMod N => N ≤ a.val + N₁)]
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h' : ((Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card : ℝ) ≤ N₁ := by
    exact_mod_cast card_zmod_overflow_le2 N N₁
  convert div_le_div_of_nonneg_right h' hN.le using 3
  congr 1
  ext a
  simp

theorem sixteen_le_rpow_of_exponent_ge {T a : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : 1 / 1000 ≤ a) : 16 ≤ T ^ a := by
  have h0 : (16 : ℝ) ^ (1000 : ℕ) ≤ (10 : ℝ) ^ 5000 := by
    calc (16 : ℝ) ^ (1000 : ℕ) ≤ ((10 : ℝ) ^ 5) ^ (1000 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) 1000
      _ = (10 : ℝ) ^ 5000 := by rw [← pow_mul]
  have h1 : (16 : ℝ) ^ (1000 : ℕ) ≤ T := le_trans h0 hT
  have hOneLeT12 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) h1
  calc (16 : ℝ) = ((16 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast (16 : ℝ) 1000, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le hOneLeT12 ha

theorem coord_count_le_rpow {Θ T : ℝ} {κ m r : ℕ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : m ≤ r)
    (hr : (r : ℝ) ≤ Θ) (hThetaPowLe16 : Θ ^ 3000 ≤ T) : ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hThetaCubeLeTPow : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast (Θ ^ 3) 1000, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact hThetaPowLe16) (by norm_num)
  have hm' : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hm) hr
  have hKappaRealNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h2 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
  have h3 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * Θ ^ 2 :=
    mul_le_mul hκ h2 (by positivity) hThetaNonneg
  have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  push_cast
  linarith

theorem sqrt_error_add_remainder_le_neg_rpow {T k τ S : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hk : k ≤ T ^ (1 / 1000 : ℝ))
    (hTauLower : 0 ≤ τ) (hτ : τ ≤ T ^ (-2 : ℝ)) (hS0 : 0 ≤ S) (hST : S ≤ T) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) * √k + 8 * hKBound6 τ S ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have hOneLeT12 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hSixteenLeTQuarter : 16 ≤ T ^ (1 / 4 : ℝ) := sixteen_le_rpow_of_exponent_ge hT (by norm_num)
  have h2' : 2 ≤ T ^ (5 / 36 : ℝ) := le_trans (by norm_num) (sixteen_le_rpow_of_exponent_ge hT (by norm_num))
  clear hT
  have hTPos13 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT12
  have hsk : √k ≤ T ^ (1 / 2000 : ℝ) := by
    calc √k ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hk
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos13.le]; norm_num
  have ha : T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-(1 / 4 : ℝ)) := by
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsk (by positivity)
      _ = T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by rw [Real.rpow_add hTPos13]
      _ ≤ T ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOneLeT12 (by norm_num)
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hTauLower hτ (by norm_num)
      _ = T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul hTPos13.le]; norm_num
  have h2 : τ * S ≤ T ^ (-2 : ℝ) * T := mul_le_mul hτ hST hS0 (by positivity)
  have h3 : T ^ (-2 : ℝ) * T = T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one hTPos13.ne']; norm_num
  have h4 : T ^ (-(3 : ℝ) / 2) ≤ T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT12 (by norm_num)
  have h5 : 3 * τ ^ ((3 : ℝ) / 4) + τ * S ≤ 4 * T ^ (-1 : ℝ) := by linarith
  have hTauSBound : hKBound6 τ S ≤ 2 * T ^ (-(1 / 2 : ℝ)) := by
    unfold hKBound6
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √(4 * T ^ (-1 : ℝ)) := Real.sqrt_le_sqrt h5
      _ = 2 * T ^ (-(1 / 2 : ℝ)) := by
        have hSqrtFour : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rw [Real.sqrt_mul (by norm_num), hSqrtFour, Real.sqrt_eq_rpow (T ^ (-1 : ℝ)), ← Real.rpow_mul hTPos13.le]
        norm_num
  have h7 : 16 * T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 4 : ℝ)) := by
    have e : T ^ (-(1 / 4 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hTPos13]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right hSixteenLeTQuarter (by positivity)
  have hTwoMulNegQuarterLe : 2 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 2)) = T ^ (5 / 36 : ℝ) * T ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hTPos13]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h2' (by positivity)
  linarith

theorem shift_lift_compatible {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (CoordIndex2 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} (x : weightedSimplex 𝓔 N) (d : CoordIndex2 κ m → ZMod N₁) (b : ResidueBox (κ := κ) Q)
    (h : ∀ α, (x.2 α).val + N₁ < N) :
    shiftModVector 1 b (residualShiftAct x d) = liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 b x) d := by
  funext α
  have hlt := h α
  have hd : (d α).val < N₁ := ZMod.val_lt _
  have hCastDVal : (((d α).val : ℕ) : ZMod N).val = (d α).val := ZMod.val_natCast_of_lt (by omega)
  have hsum : (x.2 α + (((d α).val : ℕ) : ZMod N)).val = (x.2 α).val + (d α).val := by
    rw [ZMod.val_add, hCastDVal, Nat.mod_eq_of_lt (by omega)]
  simp only [shiftModVector, residualShiftAct, liftAdd, gridLiftInt, hsum]
  push_cast
  ring

theorem exists_constants_window_transfer (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : SampleDomain → weightedSimplex 𝓔 N) (D : SampleDomain → (CoordIndex2 κ m → ZMod N₁)) (B' : SampleDomain → ResidueBox (κ := κ) Q),
      Uniform2 (fun o => (X₀ o, D o, B' o)) →
      dist ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B' o) (residualShiftAct (X₀ o) (D o))) ⊞₂ partitionValue w.A.toEquivariantModel B')
        ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y
            (fun o => liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o)) ⊞₂ partitionValue w.A.toEquivariantModel B') ≤ PrimePowerApproximation.lowDigitSum sc 2 := by
  refine ⟨1, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 _ radius9 _ _ Q _ _ hQ J N₁ _ hN₁ _ X₀ D B' hU
  have hT := hE.prime_power_scale_of_bounds
  have hOneLeT12 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos13 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT12
  have hc : Fintype.card (CoordIndex2 κ m) = κ * (m + 1) := by simp [CoordIndex2]
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hc]; exact coord_count_le_rpow hS.theta_ge_hundred hS.kappaLe hS.mLeR hS.r_le hS.baseLe2
  have hTRootNonneg : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  set S : ℝ := ∑ α : CoordIndex2 κ m, Real.log (Q α.2) with hSEq3
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α.2)))
  have hST : S ≤ sc.T := by
    have h1 : S ≤ (Fintype.card (CoordIndex2 κ m) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
      calc S ≤ ∑ _α : CoordIndex2 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 := Finset.sum_le_sum fun α _ => hQ α.2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add hTPos13]; norm_num
    have hTPowLeT : sc.T ^ (1 / 500 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT12 (show (1 / 500 : ℝ) ≤ 1 by norm_num)
    nlinarith
  set τ : ℝ := (Fintype.card (CoordIndex2 κ m) : ℝ) * ((N₁ : ℝ) / N) with hTauDef2
  have hNPos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hNOneDivNLeInvTPow : (N₁ : ℝ) / N ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hNPos, inv_mul_eq_div, le_div_iff₀ (pow_pos hTPos13 10)]
    exact hN₁
  have hTauLower : 0 ≤ τ := by positivity
  have hτ2 : τ ≤ sc.T ^ (-2 : ℝ) := by
    have hle : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT12 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have hTMulInvPow : sc.T * (sc.T ^ 10)⁻¹ = (sc.T ^ 9)⁻¹ := by field_simp
    have e2 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by rw [Real.rpow_neg hTPos13.le, Real.rpow_two]
    calc τ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ 10)⁻¹ := mul_le_mul hcard hNOneDivNLeInvTPow (by positivity) hTRootNonneg
      _ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (sc.T ^ 9)⁻¹ := hTMulInvPow
      _ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (pow_pos hTPos13 2) (pow_le_pow_right₀ hOneLeT12 (by norm_num))
      _ = sc.T ^ (-2 : ℝ) := e2.symm
  have hτ1 : τ ≤ 1 := hτ2.trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeT12 (by norm_num))
  have hQCardEstimate := PrimePowerApproximation.asympMonotone_stack hT hcard (Q := fun α : CoordIndex2 κ m => Q α.2)
    (fun α => by linarith [hQ α.2]) J (S := S) le_rfl
  have hξ : ∀ α : CoordIndex2 κ m, Uniform2 (fun o => (X₀ o).2 α) := by
    intro α
    have h1 := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.fst_isBalanced _ hU
    have h2 := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.snd_isBalanced _ h1
    have h3 := TransferCertificate.nondegenerate_comp_balanced
      (TransferCertificate.uniform_fibers_equiv (Equiv.piSplitAt α fun _ : CoordIndex2 κ m => ZMod N)) _ h2
    exact TransferCertificate.nondegenerate_comp_balanced TransferCertificate.fst_isBalanced _ h3
  have hEncodingInjective : Function.Injective fun p : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod N₁) × ResidueBox (κ := κ) Q =>
      (p.1, p.2.1, shiftModVector 1 p.2.2 (residualShiftAct p.1 p.2.1)) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [shiftModVector] using congrFun h3 α
    rw [hb]
  have hEncodingInjective2 : Function.Injective fun p : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod N₁) × ResidueBox (κ := κ) Q =>
      (p.1, p.2.1, liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 p.2.2 p.1) p.2.1) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [liftAdd, shiftModVector] using congrFun h3 α
    rw [hb]
  have hCombinedNondegenerate : Uniform2 (fun o => shiftModVector 1 (B' o) (residualShiftAct (X₀ o) (D o))) := by
    have h1 := TransferCertificate.nondegenerate_comp_balanced
      (is_balanced_map_of_bijective (Finite.injective_iff_bijective.mp hEncodingInjective)) _ hU
    have h2 := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.snd_isBalanced _ h1
    exact TransferCertificate.nondegenerate_comp_balanced TransferCertificate.snd_isBalanced _ h2
  have hActionNondegenerate : Uniform2 (fun o =>
      liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o)) := by
    have h1 := TransferCertificate.nondegenerate_comp_balanced
      (is_balanced_map_of_bijective (Finite.injective_iff_bijective.mp hEncodingInjective2)) _ hU
    have h2 := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.snd_isBalanced _ h1
    exact TransferCertificate.nondegenerate_comp_balanced TransferCertificate.snd_isBalanced _ h2
  have himp : ∀ o, shiftModVector 1 (B' o) (residualShiftAct (X₀ o) (D o)) ≠
      liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o) →
      ∃ α : CoordIndex2 κ m, N ≤ ((X₀ o).2 α).val + N₁ := by
    intro o ho
    by_contra hc
    push_neg at hc
    exact ho (shift_lift_compatible (X₀ o) (D o) (B' o) hc)
  have hpr : prob (fun o => shiftModVector 1 (B' o) (residualShiftAct (X₀ o) (D o)) ≠
      liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o)) ≤ τ := by
    calc _ ≤ prob (fun o => ∃ α : CoordIndex2 κ m, N ≤ ((X₀ o).2 α).val + N₁) := probability_mono4 himp
      _ ≤ ∑ α : CoordIndex2 κ m, prob (fun o => N ≤ ((X₀ o).2 α).val + N₁) := prob_exists_le_sum7 _
      _ ≤ ∑ _α : CoordIndex2 κ m, (N₁ : ℝ) / N := Finset.sum_le_sum fun α _ => prob_val_overflow_le (hξ α)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd := hQCardEstimate _ _ hCombinedNondegenerate hActionNondegenerate τ hTauLower hτ1 hpr
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact hd.trans (sqrt_error_add_remainder_le_neg_rpow hT.1 hcard hTauLower hτ2 hS0 hST)

end ZetaTheory.Filter.OverflowEstimates
