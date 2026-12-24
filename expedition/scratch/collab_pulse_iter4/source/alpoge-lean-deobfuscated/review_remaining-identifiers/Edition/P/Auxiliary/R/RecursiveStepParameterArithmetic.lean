/- Reading edition
Defines a volume function W·4ᵏ·(k+1) and a recursive box-bound step, proves dyadic
splitting and stage-constant inequalities, and combines them to establish the recursive
step under explicit polynomial parameter hypotheses.
-/

module

public import P.Auxiliary.I.IteratedBoxReductionBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace StageRecursion

variable {V : Val} {Frame2 : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def stageWidth (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def recursiveStep (V : Val) (Frame2 : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ stageWidth W k → D * stageWidth W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ stageWidth W k ≤ stageWidth W' (k / μ) ∧ 2 * stageWidth W' (k / μ) ≤ A * stageWidth W k ∧
      ∀ p : BoxBudget, i + (p.span + E) ≤ i₁ → DeductionBoxBound Frame2 T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        DeductionBoxBound Frame2 T h i (p + scaledBoxBudget K E (D * stageWidth W k)) W (2 ^ (2 * k)) (b * k)

lemma exists_block_sizes {γ L k k' : ℕ} (hGammaNonneg11 : 0 < γ) (hLPos6 : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧
      G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧ 4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧
      G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have hM : γ ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left γ hLPos6).trans
    (h.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 2 * (k - k') + 3 + 2 * k' = 2 * k + 3 by omega, pow_add]; ring
  have hb : γ ≤ γ * (2 ^ (2 * k') / γ) := Nat.le_mul_of_pos_right γ (Nat.div_pos hM hGammaNonneg11)
  have hm := Nat.div_add_mod (2 ^ (2 * k')) γ
  have hl := Nat.mod_lt (2 ^ (2 * k')) hGammaNonneg11
  have hd := Nat.mul_div_le (2 ^ (2 * k')) γ
  refine ⟨2 ^ (2 * k') / γ, 2 ^ (2 * (k - k') + 3), Nat.div_pos hM hGammaNonneg11, by positivity,
    (Nat.le_div_iff_mul_le hGammaNonneg11).2 ?_, hd, e, ?_, ?_⟩
  · rw [two_mul, pow_add]; linarith [Nat.mul_le_mul_left (2 ^ k') h]
  · nlinarith [Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3))
      (show 2 ^ (2 * k') ≤ 2 * (γ * (2 ^ (2 * k') / γ)) by linarith)]
  · rw [← e]; exact Nat.mul_le_mul_left _ hd

def stageConst (C μ : ℕ) : ℕ := 2 * μ * widthFactor C + 1

lemma stageConst_bounds {μ X k k' : ℕ} (hMuPos2 : 0 < μ) (hK6 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * widthFactor C + 2) * μ ≤ X) : widthFactor C * k + 1 ≤ stageConst C μ * k' ∧
      stageConst C μ * k' + widthFactor C * k + 1 ≤ X * k' ∧
      stageConst C μ * (k' + 1) ≤ 2 * (2 * widthFactor C + 1) * (k + 1) := by
  unfold stageConst
  generalize widthFactor C = c at *
  have hMuLeMulKPrime : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ hK6
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul_left c h1, Nat.mul_le_mul_left c h2,
    Nat.mul_le_mul_right k' hX, Nat.mul_le_mul_left c (hMuLeMulKPrime.trans h1)]

set_option maxHeartbeats 1000000 in
lemma recursiveStep_of_box_reductions (H : HasThreeStepBoxReduction x c c₂ C) (H' : HasIteratedBoxBound x C C') (E : FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n)
    (c1 : 1 ≤ c) (hcLe2 : c ≤ x) (xC : x ≤ C) (hBranch5 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (hLowerPos : 0 < r)
    (hMuPos2 : 0 < μ) (hX : (4 * widthFactor C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀)
    (hw₀ : C' * (7 * T) ^ 5 ≤ w₀) (hT₀ : T ≤ w₀) (hΛ : size2 (x ^ l * w₀ * (x ^ r * (widthFactor C * T))) ≤ Λ)
    (hκ : κ * μ ≤ k₀) (hnLeKappa : n ≤ κ) (hKappaLower2 : r * C + 1 ≤ κ)
    (hStageBound5 : stageConst C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    recursiveStep V Frame2 T h i₀ i₁ K (widthFactor C) μ (3 * r) (32 * (2 * widthFactor C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * stageConst C μ * x ^ r * widthFactor C)) k₀ W₀ v₁ := by
  intro i W k hi hk hKLeT hW hV hD
  have n0 := E.2.2.2.1
  have K0 := E.2.2.2.2.2.1
  have hXCondition := E.2.2.1
  have x0 : 0 < x := by omega
  have hPowLe := Nat.pow_le_pow_left hcLe2 r
  have hCPowPos : 0 < c ^ r := pow_pos (by omega) r
  have hCTwoPowPos : 0 < c₂ ^ r := pow_pos (by omega) r
  have hSixtyLeWidthFactor : 60 ≤ widthFactor C := by unfold widthFactor; omega
  have hLambdaPos : 0 < Λ := (one_le_dim _).trans hΛ
  obtain ⟨k', hk'⟩ : ∃ k', k / μ = k' := ⟨_, rfl⟩
  rw [hk']
  have hMuMulKPrimeLeK : μ * k' ≤ k := hk' ▸ Nat.mul_div_le k μ
  have hKLtMuMulSucc : k < μ * (k' + 1) := hk' ▸ Nat.lt_mul_div_succ k hMuPos2
  have hKappaLeKPrime : κ ≤ k' := hk' ▸ (Nat.le_div_iff_mul_le hMuPos2).2 (by omega)
  have hKPrimeLeK : k' ≤ k := hk' ▸ Nat.div_le_self k μ
  have hK6 : 0 < k' := by omega
  have hμ1 : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ hK6
  obtain ⟨L1, L2, hLengthBounds⟩ := stageConst_bounds (C := C) (X := x ^ r) hMuPos2 hK6 hMuMulKPrimeLeK (by linarith) hX
  obtain ⟨w, hWEq, hWLarge, hWAux, hWeightAux, hwc⟩ :=
    exists_admissible_width (C := C) (r := r) n0 (by omega : n ≤ k') (by omega)
  set L := stageConst C μ with hL
  have hLPos6 : 0 < L := by rw [hL]; unfold stageConst; omega
  have hXPowMulWZeroPos : 0 < x ^ l * w₀ := by have := Nat.le_mul_of_pos_left w₀ (pow_pos x0 l); omega
  obtain ⟨B, G, hBPos, hBBound, hBAux, hGamma, hG, hGOne, hGSq⟩ := exists_block_sizes (γ := 4 * (x ^ l * w₀) * c₂ ^ r)
    (L := L) (Nat.mul_pos (by omega) hCTwoPowPos) hLPos6 (hStageBound5.trans (Nat.pow_le_pow_right (by norm_num) hKappaLeKPrime)) hKPrimeLeK
  obtain ⟨R, hR⟩ : ∃ R, 8 * L * x ^ r * widthFactor C * stageWidth W k = R := ⟨_, rfl⟩
  rw [mul_assoc _ (8 * L * x ^ r * widthFactor C), hR] at hD ⊢
  have hkSuccLeLMulKPrime : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k hSixtyLeWidthFactor; omega
  have hWLeWidthFactorMulT : w ≤ widthFactor C * T := by have := Nat.mul_le_mul_left (widthFactor C) (hKPrimeLeK.trans hKLeT); omega
  have hv₀ : (C' + 1) * v₀ ≤ stageWidth W k := hv₁.trans hV
  have hvol : stageWidth W k ≤ W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) := by
    have := Nat.mul_le_mul_left W (Nat.mul_le_mul (hkSuccLeLMulKPrime.trans (Nat.mul_le_mul_left L hWeightAux))
      (show 2 ^ (2 * k) ≤ G * (4 * (x ^ l * w₀) * c₂ ^ r * B) by omega))
    unfold stageWidth; linarith
  have hBlockProductLeR : W * L * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) * (x ^ r * w) ≤ R := by
    have := Nat.mul_le_mul_left (widthFactor C) (show k' ≤ k + 1 by omega)
    have := Nat.mul_le_mul_left (W * L * x ^ r)
      (Nat.mul_le_mul (show w ≤ widthFactor C * (k + 1) by omega) hGSq)
    rw [← hR]; unfold stageWidth; linarith
  have hSumLeDoubleWidth : x ^ r * w + 4 * k' + (2 * k + 3) ≤ 2 * (x ^ r * w) := by
    have := Nat.mul_le_mul_left (x ^ r) hWeightAux; have := Nat.mul_le_mul_right k hSixtyLeWidthFactor; omega
  have hBlockSizePowBound : c₂ ^ r * G * (2 * B) ≤ 4 * 2 ^ (2 * k) := by
    linarith [Nat.mul_le_mul_left (c₂ ^ r * G * B) (show 1 ≤ x ^ l * w₀ by omega)]
  have hPowAddThreeEq : 2 ^ (2 * k + 3) = 8 * 2 ^ (2 * k) := by rw [pow_add]; ring
  have hLeMulLambda := Nat.le_mul_of_pos_right (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) hLambdaPos
  have hXC : C ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_left C hLowerPos; omega
  have hTwiceCPrimeLe : 2 * C' ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_right (2 * C') (show 0 < l by omega); omega
  have hCPrimeMulVZeroLe := Nat.mul_le_mul_right v₀ (show C' ≤ C' + 1 by omega)
  have hxv := Nat.le_mul_of_pos_left (W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)))
    (pow_pos x0 r)
  have hScaledProductLe := Nat.mul_le_mul_left (8 * (W * L * widthFactor C * 2 ^ (2 * k)))
    (Nat.mul_le_mul hPowLe (show k' ≤ k + 1 by omega))
  have hTwoKPrimePowLeFour := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k' ≤ 4 * k' by omega)
  have hPowShiftLeTripleT := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k + 3 ≤ 3 * T by omega)
  have hsA := Nat.mul_le_mul_left (10 ^ 8 * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀)))
    (Nat.mul_le_mul (show L + 1 ≤ 2 * L by omega) hSumLeDoubleWidth)
  have hBlockProductMulLe := Nat.mul_le_mul_left (10 * L * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀))) hSumLeDoubleWidth
  have e1 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (k' + 1) =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (k' + 1)) := by rw [← hG]; ring
  have e2 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (widthFactor C * k') =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (widthFactor C * k')) := by rw [← hG]; ring
  have hle (q : BoxBudget) : q.Le q := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine ⟨c ^ r * (W * L * G), ?_, ?_, ?_, fun p hp hPCondition => ?_⟩
  · linarith [Nat.le_mul_of_pos_left (W * L * G) hCPowPos,
      Nat.le_mul_of_pos_right W (Nat.mul_pos hLPos6 hBBound)]
  · have := Nat.le_mul_of_pos_left (L * (k' + 1)) hCPowPos
    have := Nat.mul_le_mul_left L (show k' ≤ k' + 1 by omega)
    have := Nat.mul_le_mul_left (W * 2 ^ (2 * k))
      (show k + 1 ≤ 8 * (c ^ r * (L * (k' + 1))) by omega)
    unfold stageWidth; rw [e1]; linarith
  · have := Nat.mul_le_mul_left (16 * c ^ r * (W * 2 ^ (2 * k))) hLengthBounds
    unfold stageWidth; rw [e1]; linarith
  have S := iterate_from_plain_boxes H E c1 hcLe2 xC hBranch5 (U := W * L * G) (N := 2 * (2 * B * (x ^ l * w₀))) hWEq hWLarge
    hWAux hwc hi (by omega) (by linarith)
    (by linarith [Nat.le_mul_of_pos_right W (Nat.mul_pos hLPos6 hBBound)])
    (by linarith [Nat.mul_le_mul hBPos (hT₀.trans (Nat.le_mul_of_pos_left w₀ (pow_pos x0 l)))])
    (by have := Nat.le_mul_of_pos_left v₀ (Nat.succ_pos C'); linarith)
    (by linarith) (by rw [e2, ← hR]; unfold stageWidth; linarith)
    ((Nat.mul_le_mul_right R hXC).trans hD)
    ((dim_mono ((Nat.mul_le_mul_left _ hWLeWidthFactorMulT).trans (Nat.le_mul_of_pos_left _ hXPowMulWZeroPos))).trans hΛ) hPCondition
  have hShiftedIndexEstimate := flagged_boxes_of_uniform_spread_gain H' E (i := i + (p.span + 3 * r)) (W := W * L)
    (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * (x ^ r * w)) (R := R) (by omega) (by omega) hl (by positivity)
    (by omega) (by omega) x0 (hn.mul_right _)
    (hw₀.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos x0 r) (by omega))))
    (hW₂.trans (hW.trans (Nat.le_mul_of_pos_right W hLPos6))) (by linarith) (by linarith)
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right R hTwiceCPrimeLe).trans hD))
    ((dim_mono ((mul_assoc _ _ _).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hWLeWidthFactorMulT)))).trans hΛ)
  have Rx := plain_boxes_of_two_flagged_bounds (G := c₂ ^ r * G) (β := x ^ l * w₀) (L := L) (B := B) (n := 2 * B) (d := k')
    (τ₁ := 4 * k') (τ₂ := 2 * k + 3) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (b := x ^ r * w)
    (b' := widthFactor C * k) (N := 2 ^ (2 * k)) (W := W) (p := p + scaledBoxBudget K (3 * r) ((r * C + 2) * Λ * R))
    (q := scaledBoxBudget K (3 * l) (2 * C' * l * Λ * R)) (Nat.mul_pos hCTwoPowPos hBBound) hXPowMulWZeroPos hBPos (by linarith) L1
    (L2.trans (Nat.mul_le_mul_left _ hWeightAux)) (by omega)
    (by linarith [Nat.mul_le_mul_left (4 * B * (x ^ l * w₀)) hCTwoPowPos, Nat.zero_le (B * (x ^ l * w₀))])
    (hBlockSizePowBound.trans (by rw [hPowAddThreeEq]; omega))
    (by linarith) (by linarith)
    (FlaggedBoxBound.mono S (hle _) (flat_subinterval E.1 hi (by simp only [add_span, scaledBoxBudget]; omega))
      (le_of_eq (by ring)) le_rfl le_rfl le_rfl)
    (FlaggedBoxBound.mono hShiftedIndexEstimate (hle _) (flat_subinterval E.1 (by simp only [add_span, scaledBoxBudget]; omega)
      (by simp only [add_span, scaledBoxBudget]; omega))
      le_rfl (le_of_eq (by ring)) le_rfl (mul_assoc _ _ _).le)
    (flat_subinterval E.1 hi (by simp only [add_span, scaledBoxBudget]; omega))
  refine DeductionBoxBound.mono Rx ?_ (flat_subinterval E.1 hi (by simp only [add_span, scaledBoxBudget]; omega)) le_rfl le_rfl le_rfl
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos K0 hLambdaPos)
  simp only [BoxBudget.Le, add_span, add_cm, add_s, add_alpha, add_aux_size, scaledBoxBudget]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [Nat.zero_le (Λ * R)]

end StageRecursion
end
end AuxiliaryTheory.SignedSumProduct
