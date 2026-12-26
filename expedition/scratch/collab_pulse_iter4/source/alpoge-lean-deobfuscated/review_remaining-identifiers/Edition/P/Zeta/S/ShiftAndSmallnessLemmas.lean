/- Reading edition
Collects congruence of the comparison relation, a projection identity for swapped product
pullbacks, and numerical bounds, then assembles a shift comparison for residual-shifted
grid families.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.R.ResidueBoxCarryCounting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.SmallShift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem le_congr_of_Y_eq {w : ZeroEstimates.Setup2} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ compositeMap : StructuralData w Γ} {y y' : StructuralData w Δ} {δ : ℝ} (hξ : ∀ X, ξ.Y X = compositeMap.Y X) (hy : ∀ X, y.Y X = y'.Y X)
    (h : Le act ξ y δ) : Le act compositeMap y' δ := by
  refine ⟨h.1, fun A X hAX => ?_⟩
  simp only [← hξ, ← hy]
  exact h.2 A X hAX

private theorem push_comap_prodComm_Y {w : ZeroEstimates.Setup2} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : StructuralData w (Γ × Δ))
    (X : SampleDomain → Δ) :
    (TransferCertificate.push (TransferCertificate.comap2 (Equiv.prodComm Δ Γ) (TransferCertificate.uniform_fibers_equiv _) y)).Y X = (StructuralData.proj y).Y X := by
  classical
  by_cases h : ∃ U : SampleDomain → Γ, Uniform2 (pair2 X U)
  · obtain ⟨U, hU⟩ := h
    have hU' : Uniform2 (pair2 U X) := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hU (Equiv.prodComm Δ Γ)
    rw [TransferCertificate.push_apply_of_nondegenerate_pair _ X U hU, StructuralData.proj_Y_eq y U X hU']
    rfl
  · have h' : ¬ ∃ C : SampleDomain → Γ, Uniform2 (pair2 C X) := by
      rintro ⟨C, hC⟩
      exact h ⟨C, AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hC (Equiv.prodComm Γ Δ)⟩
    show TransferCertificate.pushY _ X = StructuralData.hProjNormSq y X
    unfold TransferCertificate.pushY StructuralData.hProjNormSq
    simp [h, h']

private theorem weighted_simplex_shift_bijective2 {κ m N N₁ : ℕ} {𝓔 : Finset (CoordIndex2 κ m → ℤ)} (D : CoordIndex2 κ m → ZMod N₁) :
    Function.Bijective fun x : weightedSimplex 𝓔 N => residualShiftAct x D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x => (x.1, fun α => x.2 α - ((D α).val : ZMod N)), fun x => ?_, fun x => ?_⟩
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [residualShiftAct, liftAdd]
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [residualShiftAct, liftAdd]


private theorem small_parameter_bounds {sc : InfiniteDepthScaling} {Θ x S τ : ℝ} (hT : PrimePowerApproximation.isAdmissible2 sc) (hΘ : 100 ≤ Θ)
    (hThetaPowLe15 : Θ ^ 3000 ≤ sc.T) (hx0 : 0 ≤ x) (hx : x ≤ 2 * Θ ^ 2) (hTauLower : 0 ≤ τ) (hτ : τ ≤ x * (sc.T ^ 10)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ x * sc.T ^ (1 / 1000 : ℝ)) :
    x ≤ sc.T ^ (1 / 1000 : ℝ) ∧ τ ≤ 1 ∧ PrimePowerApproximation.lowDigitSum sc 1 * √x + 8 * hKBound6 τ S ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
  have hTLower : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTLower
  set t := sc.T ^ (1 / 27000 : ℝ) with ht
  have hTPos2 : 0 < t := Real.rpow_pos_of_pos hTPos _
  have hTPow : ∀ r : ℝ, sc.T ^ r = t ^ (27000 * r) := by
    intro r
    rw [ht, ← Real.rpow_mul hTPos.le]
    congr 1
    ring
  have hRpowNat : ∀ k : ℕ, t ^ (k : ℝ) = t ^ k := fun k => Real.rpow_natCast t k
  have hTEq : sc.T = t ^ 27000 := by
    have h1 := hTPow 1
    rw [Real.rpow_one, mul_one] at h1
    rw [h1]
    exact_mod_cast hRpowNat 27000
  have hTLower3 : 3 / 2 ≤ t := by
    by_contra h
    rw [not_le] at h
    have h1 : t ^ 27000 < (3 / 2 : ℝ) ^ 27000 := pow_lt_pow_left₀ h hTPos2.le (by norm_num)
    have h2 : (3 / 2 : ℝ) ^ 27000 ≤ 10 ^ 5000 := by
      have h3 : (3 / 2 : ℝ) ^ 27 ≤ 10 ^ 5 := by norm_num
      calc (3 / 2 : ℝ) ^ 27000 = ((3 / 2) ^ 27) ^ 1000 := by rw [← pow_mul]
        _ ≤ (10 ^ 5) ^ 1000 := pow_le_pow_left₀ (by norm_num) h3 _
        _ = 10 ^ 5000 := by rw [← pow_mul]
    rw [hTEq] at hTLower
    exact absurd (lt_of_lt_of_le h1 h2) (not_lt.mpr hTLower)
  have hOneLeT : 1 ≤ t := by linarith
  have hThetaLe : Θ ≤ t ^ 9 := by
    have h1 : Θ ^ 3000 ≤ (t ^ 9) ^ 3000 := by
      calc Θ ^ 3000 ≤ sc.T := hThetaPowLe15
        _ = (t ^ 9) ^ 3000 := by rw [hTEq, ← pow_mul]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have hTRootEq : sc.T ^ (1 / 1000 : ℝ) = t ^ 27 := by
    rw [hTPow, ← hRpowNat]
    norm_num
  have hLowDigitFormula : ∀ k : ℕ, ∀ n : ℕ, (27000 : ℝ) * (1 / 3) ^ k = n → PrimePowerApproximation.lowDigitSum sc k = (t ^ n)⁻¹ := by
    intro k n hKN
    unfold PrimePowerApproximation.lowDigitSum
    rw [hTPow, mul_neg, hKN, Real.rpow_neg hTPos2.le, hRpowNat]
  have hLowDigitOne : PrimePowerApproximation.lowDigitSum sc 1 = (t ^ 9000)⁻¹ := hLowDigitFormula 1 9000 (by norm_num)
  have hLowDigitThree : PrimePowerApproximation.lowDigitSum sc 3 = (t ^ 1000)⁻¹ := hLowDigitFormula 3 1000 (by norm_num)
  have hTwoLeTPow : 2 ≤ t ^ 9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTLower3 9)
  have hx' : x ≤ t ^ 27 := by
    have hThetaNonneg : 0 ≤ Θ := by linarith
    calc x ≤ 2 * Θ ^ 2 := hx
      _ ≤ t ^ 9 * (t ^ 9) ^ 2 := by gcongr
      _ = t ^ 27 := by ring
  have hpos : ∀ n : ℕ, 0 < t ^ n := fun n => pow_pos hTPos2 n
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b h => pow_le_pow_right₀ hOneLeT h
  have hτ' : τ ≤ (t ^ 4000)⁻¹ := by
    calc τ ≤ x * (sc.T ^ 10)⁻¹ := hτ
      _ ≤ t ^ 27 * (t ^ 270000)⁻¹ := by
          rw [hTEq, ← pow_mul]
          gcongr
      _ = (t ^ 269973)⁻¹ := by
          rw [show (270000 : ℕ) = 27 + 269973 by norm_num, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (hpos 27).ne', one_mul]
      _ ≤ (t ^ 4000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  refine ⟨hTRootEq ▸ hx', le_trans hτ' (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)), ?_⟩
  have hS' : S ≤ t ^ 54 := by
    calc S ≤ x * sc.T ^ (1 / 1000 : ℝ) := hS
      _ ≤ t ^ 27 * t ^ 27 := by rw [hTRootEq]; gcongr
      _ = t ^ 54 := by ring
  have hTauPowLe : τ ^ (3 / 4 : ℝ) ≤ (t ^ 3000)⁻¹ := by
    calc τ ^ (3 / 4 : ℝ) ≤ ((t ^ 4000)⁻¹) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hTauLower hτ' (by norm_num)
      _ = (t ^ 3000)⁻¹ := by
          rw [Real.inv_rpow (hpos _).le, ← hRpowNat, ← hRpowNat, ← Real.rpow_mul hTPos2.le]
          norm_num
  have hTauSLe : τ * S ≤ (t ^ 3000)⁻¹ := by
    calc τ * S ≤ (t ^ 4000)⁻¹ * t ^ 54 := mul_le_mul hτ' hS' hS0 (by positivity)
      _ = (t ^ 3946)⁻¹ := by
          rw [show (4000 : ℕ) = 3946 + 54 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 54).ne', mul_one]
      _ ≤ (t ^ 3000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have hNineLeTPow : 9 ≤ t ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTLower3 6)
  have hFourLeTPow : 4 ≤ t ^ 800 := by linarith [hmono 6 800 (by norm_num)]
  have hk : hKBound6 τ S ≤ (t ^ 1100)⁻¹ := by
    unfold hKBound6
    rw [Real.sqrt_le_left (by positivity)]
    calc 3 * τ ^ (3 / 4 : ℝ) + τ * S ≤ 4 * (t ^ 3000)⁻¹ := by linarith
      _ ≤ ((t ^ 1100)⁻¹) ^ 2 := by
          rw [inv_pow, ← pow_mul, show (3000 : ℕ) = 800 + 1100 * 2 by norm_num, pow_add, mul_inv,
            ← mul_assoc]
          have : 4 * (t ^ 800)⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ (hpos _)]
            linarith
          have h0 : 0 ≤ (t ^ (1100 * 2))⁻¹ := by positivity
          nlinarith
  have hsx : √x ≤ t ^ 27 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [hmono 0 27 (by norm_num), pow_zero t]
  have h1 : PrimePowerApproximation.lowDigitSum sc 1 * √x ≤ (t ^ 1100)⁻¹ := by
    rw [hLowDigitOne]
    calc (t ^ 9000)⁻¹ * √x ≤ (t ^ 9000)⁻¹ * t ^ 27 := by gcongr
      _ = (t ^ 8973)⁻¹ := by
          rw [show (9000 : ℕ) = 8973 + 27 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 27).ne', mul_one]
      _ ≤ (t ^ 1100)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have hNineLeTHundred : 9 ≤ t ^ 100 := by linarith [hmono 6 100 (by norm_num)]
  rw [hLowDigitThree]
  have hNineInvLe : 9 * (t ^ 1100)⁻¹ ≤ (t ^ 1000)⁻¹ := by
    rw [show (1100 : ℕ) = 100 + 1000 by norm_num, pow_add, mul_inv, ← mul_assoc]
    have : 9 * (t ^ 100)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (hpos _)]
      linarith
    have h0 : 0 ≤ (t ^ 1000)⁻¹ := by positivity
    nlinarith
  linarith


theorem shift (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)
        (TransferCertificate.reweight 1 id (TransferCertificate.topPath : StructuralData w (CoordIndex2 κ m → ZMod N₁))) (PrimePowerApproximation.lowDigitSum sc 3) := by
  refine ⟨0, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 _ radius9 _ _ Q _ _ hQSpec J N₁ _ hN₁
  classical
  set hat : StructuralData w (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) :=
    TransferCertificate.comap2 (fun p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N => shiftModVector 1 p.1 p.2) shiftModVector_balanced
      (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)
  let actPair : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N → (CoordIndex2 κ m → ZMod N₁) → ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N := fun p D =>
    (fun α => p.1 α + ((gridLiftInt 𝓔 N p.2 α - gridLiftInt 𝓔 N (residualShiftAct p.2 D) α : ℤ) : ZMod (Q α.2)), residualShiftAct p.2 D)
  let act : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N → (CoordIndex2 κ m → ZMod N₁) → ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N := fun p D =>
    (fun α => p.1 α - (((D α).val : ℕ) : ZMod (Q α.2)), residualShiftAct p.2 D)
  have hShiftSpec : ∀ (x : weightedSimplex 𝓔 N) (D : CoordIndex2 κ m → ZMod N₁),
      residualShiftAct (x.1, fun α => x.2 α - (((D α).val : ℕ) : ZMod N)) D = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [residualShiftAct, liftAdd]
  have hus : ∀ (x : weightedSimplex 𝓔 N) (D : CoordIndex2 κ m → ZMod N₁),
      ((residualShiftAct x D).1, fun α => (residualShiftAct x D).2 α - (((D α).val : ℕ) : ZMod N)) = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [residualShiftAct, liftAdd]
  have hShiftBij : ∀ D, Function.Bijective fun p => actPair p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α - ((gridLiftInt 𝓔 N (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N)) α -
        gridLiftInt 𝓔 N q.2 α : ℤ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [actPair, hus p.2 D]
      ring
    · refine Prod.ext (funext fun α => ?_) (hShiftSpec q.2 D)
      simp only [actPair, hShiftSpec q.2 D]
      ring
  have hbij : ∀ D, Function.Bijective fun p => act p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α + (((D α).val : ℕ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [act]
      ring
    · refine Prod.ext (funext fun α => ?_) (hShiftSpec q.2 D)
      simp only [act]
      ring
  have hA : Le actPair hat (TransferCertificate.topPath : StructuralData w (CoordIndex2 κ m → ZMod N₁)) 0 := by
    refine ⟨hShiftBij, fun A X _ => ?_⟩
    have hg : ∀ p D, shiftModVector 1 (actPair p D).1 (actPair p D).2 = shiftModVector (𝓔 := 𝓔) (N := N) 1 p.1 p.2 := by
      intro p D
      funext α
      simp only [shiftModVector, actPair]
      push_cast
      ring
    have e : hat.Y (fun o => actPair (A o) (X o)) = hat.Y A := by
      show (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (actPair (A o) (X o)).1 (actPair (A o) (X o)).2) =
        (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (A o).1 (A o).2)
      simp only [hg]
    rw [e, dist_self]
  have hoff : ∀ p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N, ∀ D : CoordIndex2 κ m → ZMod N₁,
      (∀ α, (p.2.2 α).val + (D α).val < N) → act p D = actPair p D := by
    intro p D hw
    refine Prod.ext (funext fun α => ?_) rfl
    have hValAdd : (p.2.2 α + (((D α).val : ℕ) : ZMod N)).val = (p.2.2 α).val + (D α).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) (hw α)),
        Nat.mod_eq_of_lt (hw α)]
    simp only [act, actPair, residualShiftAct, liftAdd, gridLiftInt, hValAdd]
    push_cast
    ring
  set x : ℝ := ((κ * (m + 1) : ℕ) : ℝ) with hx
  set τ : ℝ := ((κ * (m + 1) * N₁ : ℕ) : ℝ) / N with hτ
  set S : ℝ := ∑ α : CoordIndex2 κ m, Real.log (Q α.2) with hSEq3
  have hNPos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hTPos : (0 : ℝ) < sc.T := by have := sc.hundred_le_T; linarith
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hXLe : x ≤ 2 * Θ ^ 2 := by
    have hκ := hS.kappaLe
    have hMLeR : (m : ℝ) ≤ r := Nat.cast_le.mpr hS.mLeR
    have hr := hS.r_le
    have hΘ := hS.theta_ge_hundred
    have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    rw [hx]
    push_cast
    nlinarith
  have hTauLower : 0 ≤ τ := by positivity
  have hTauLe : τ ≤ x * (sc.T ^ 10)⁻¹ := by
    have hTPowPos : (0 : ℝ) < sc.T ^ 10 := pow_pos hTPos 10
    rw [hτ, div_le_iff₀ hNPos]
    have e1 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) = x * N₁ := by rw [hx]; push_cast; ring
    rw [e1]
    have h2 : (N₁ : ℝ) ≤ (sc.T ^ 10)⁻¹ * N := by
      rw [inv_mul_eq_div, le_div_iff₀ hTPowPos]; exact hN₁
    calc x * N₁ ≤ x * ((sc.T ^ 10)⁻¹ * N) := mul_le_mul_of_nonneg_left h2 hx0
      _ = x * (sc.T ^ 10)⁻¹ * N := by ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have hSLe : S ≤ x * sc.T ^ (1 / 1000 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
    calc S ≤ ∑ _α : CoordIndex2 κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => le_trans (hQSpec α.2) (by linarith)
      _ = x * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx]
          simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨hFirstBound, hτ1, hThirdBound⟩ := small_parameter_bounds hE.prime_power_scale_of_bounds hS.theta_ge_hundred (by simpa using hS.baseLe2) hx0 hXLe hTauLower hTauLe hS0 hSLe
  have hM : TransferCertificate.AsympMonotone hat S 8 (PrimePowerApproximation.lowDigitSum sc 1 * √x) := by
    have hσ : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simpa [CoordIndex2, Fintype.card_prod, Fintype.card_fin, hx] using hFirstBound
    have h := PrimePowerApproximation.asympMonotone_stack hE.prime_power_scale_of_bounds hσ (fun α => le_trans (hQSpec α.2) (by
      have := Real.rpow_nonneg hTPos.le (1 / 1000 : ℝ); linarith)) J (le_refl S)
    have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = x := by simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin, hx]
    rw [hcard] at h
    exact TransferCertificate.asympMonotone_comap shiftModVector_balanced h
  have hCardFilter : ((Finset.univ.filter fun p : (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁) =>
      act p.1 p.2 ≠ actPair p.1 p.2).card : ℝ) ≤
        τ * (Fintype.card (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) * Fintype.card (CoordIndex2 κ m → ZMod N₁)) := by
    refine le_trans ?_ (ZetaTheory.ShearErrorBounds.residue_box_carry_count_bound 𝓔)
    refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra hn
    push Not at hn
    exact hp (hoff p.1 p.2 hn)
  have hB := TransferCertificate.le_of_action_mostly_eq hA hbij hTauLower hτ1 (by convert hCardFilter) hM
  have hC : Le act (TransferCertificate.reweight 1 Prod.fst (TransferCertificate.topPath : StructuralData w (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N)))
      (TransferCertificate.reweight 1 id (TransferCertificate.topPath : StructuralData w (CoordIndex2 κ m → ZMod N₁))) 0 :=
    TransferCertificate.le_reweight_zero hbij 1 Prod.fst id (fun D B α => B α - (((D α).val : ℕ) : ZMod (Q α.2)))
      (fun D B B' h => funext fun α => by simpa using congrFun h α) (fun _ _ => rfl)
  have hD := TransferCertificate.add_le_two_pow hB hC
  have hE : Le act (TransferCertificate.reweight 1 Prod.fst hat) (TransferCertificate.reweight 1 id (TransferCertificate.topPath : StructuralData w (CoordIndex2 κ m → ZMod N₁)))
      (0 + PrimePowerApproximation.lowDigitSum sc 1 * √x + 8 * hKBound6 τ S + 0) := by
    refine le_congr_of_Y_eq (fun X => ?_) (fun X => ?_) hD
    · simp only [TransferCertificate.add, StructuralData.addFamily, TransferCertificate.reweight, TransferCertificate.topPath, MetricCone.zero_box]
    · simp only [TransferCertificate.add, StructuralData.addFamily, TransferCertificate.reweight, TransferCertificate.topPath, MetricCone.zero_box]
  have hF := TransferCertificate.le_comap_equiv_left hE (Equiv.prodComm (weightedSimplex 𝓔 N) (ResidueBox (κ := κ) Q))
  have hG := TransferCertificate.le_push_left (actPair := fun x D => residualShiftAct x D) (fun D => weighted_simplex_shift_bijective2 D) (fun p d => rfl) hF
  refine TransferCertificate.le_mono_error2 (le_congr_of_Y_eq (fun X => push_comap_prodComm_Y _ X) (fun _ => rfl) hG) ?_
  linarith
