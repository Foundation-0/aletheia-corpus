/- Reading edition
Combines a three-step box reduction with an auxiliary hypothesis and arithmetic estimates
to obtain a uniform deduction box bound with an enlarged constant.
-/

module

public import P.Auxiliary.S.SpreadGainToGlobalBoxBound
public import P.Auxiliary.F.FlaggedConsistencyExactReductions
import P.Auxiliary.I.IteratedBoxBoundsAndGrowthEstimates

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def HasUniformBoxBound (e x C C' : ℕ) : Prop := ∀ (V : Val) (Frame2 : Frame) (T h i₀ i₁ v₀ K n : ℕ),
  FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z →
    (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v →
    2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    DeductionBoxBound Frame2 T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩
      W (2 ^ (2 * k)) k

private lemma affine_le_mul_of_one_le {a b c l : ℕ} (h : 1 ≤ l) :
    a + 2 * b * (l + 1) + c ≤ (a + 4 * b + c) * l := by
  nlinarith

private lemma mul_linear_le_quadratic {r l : ℕ} (h : 1 ≤ l) : l * (3 * r + 3 * (l + 1)) ≤ (3 * r + 6) * l ^ 2 := by
  nlinarith [Nat.mul_le_mul_left (r * l) h, Nat.mul_le_mul_left l h]

open StageRecursion in
theorem exists_uniform_box_bound {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C)
    (h4 : x ≤ C) (h5 : 2 ≤ c₂) (H : HasThreeStepBoxReduction x c c₂ C) (H' : HasIteratedBoxBound x C C') : ∃ C'', HasUniformBoxBound e x C C'' := by
  have hcLeX : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  obtain ⟨r, μ, hMuSpec, μ2, hX, hA⟩ :=
    exists_power_scale_parameters (32 * (2 * widthFactor C + 1)) (4 * widthFactor C + 2) (by omega) (by omega) (by omega) h2
  set A := 32 * (2 * widthFactor C + 1) * c ^ r with hAConditions
  set P := stageConst C μ * 4 * c₂ ^ r with hNatDegEq
  set g := 2 * x + (C' + 1) + 11
  set G := g + x ^ r * widthFactor C + 1 + 1 with hG
  set D1 := 8 * stageConst C μ * x ^ r * widthFactor C with hD1
  set γ := r * C + 1 + P + g with hγ
  set δ := (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * G ^ 3 * D1 with hδ
  set C'' := γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C with hC
  refine ⟨C'', ?_⟩
  intro V Frame2 T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hIL hk hkz hz hLamBound hk₀ hv2 hv' hv₀ hT'
  set l := Nat.log 2 T + 2 with hl
  set w := n * ((C' + 1) * (7 * T) ^ 5)
  set M := 2 ^ (2 * k) * (k + 1) with hMAux4
  rw [mul_assoc] at hv2
  obtain ⟨hF, -, hEPart, n0, hN0Spec, K0, -⟩ := id E
  have hLGeThree : 3 ≤ l := by have := Nat.log_pos (b := 2) (n := T) (by norm_num) (by omega); omega
  have hT : T ≤ 2 ^ l :=
    (Nat.lt_pow_succ_log_self (by norm_num) T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have lp : ∀ a ≤ C'', l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans hLamBound
  have hNLPos : 0 < n + l ^ 2 := by omega
  have hCLeK0 : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ hNLPos).trans hk₀
  have hb := polynomial_product_le_two_pow (x := x) (a := C' + 1) hLGeThree hT hN0Spec
  have hw1 : (C' + 1) * (7 * T) ^ 5 ≤ w := Nat.le_mul_of_pos_left _ n0
  have hP : P + g * l ≤ γ * (n + l ^ 2) := by
    have : l ≤ n + l ^ 2 := (Nat.le_self_pow (n := 2) (by norm_num) l).trans (Nat.le_add_left _ _)
    calc _ ≤ P * (n + l ^ 2) + g * (n + l ^ 2) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ hNLPos) (Nat.mul_le_mul_left _ this)
      _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hy : x ^ (l + 1) * w * (x ^ r * (widthFactor C * T)) ≤ 2 ^ ((g + x ^ r * widthFactor C + 1) * l) := by
    calc _ ≤ 2 ^ (g * l) * (2 ^ (x ^ r * widthFactor C * l) * 2 ^ l) := by
          rw [← mul_assoc (x ^ r)]
          exact Nat.mul_le_mul hb (Nat.mul_le_mul ((Nat.lt_pow_self (by norm_num)).le.trans
            (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (by omega)))) hT)
      _ = _ := by ring
  have hStageBound : stageConst C μ * (4 * (x ^ (l + 1) * w) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = P * (x ^ (l + 1) * w) := by rw [hNatDegEq]; ring
      _ ≤ 2 ^ P * 2 ^ (g * l) := Nat.mul_le_mul (Nat.lt_pow_self (by norm_num)).le hb
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos hP
  have hMainBound := recursiveStep_of_box_reductions (l := l + 1) (w₀ := w) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) H H' E (by omega) hcLeX h4 (by omega)
    hMuSpec (by omega) hX (by omega) (Dvd.intro _ rfl)
    ((Nat.mul_le_mul_right _ (Nat.le_succ C')).trans hw1)
    (((by omega : T ≤ 7 * T).trans (Nat.le_self_pow (n := 5) (by norm_num) _)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hw1))
    (dim_le_cube_mul_cube (by omega) hy)
    (by rw [mul_right_comm]; exact (Nat.mul_le_mul_right _ (by omega)).trans hk₀)
    ((Nat.le_add_right n _).trans (Nat.le_mul_of_pos_left _ (by omega)))
    ((by omega : r * C + 1 ≤ γ).trans (Nat.le_mul_of_pos_right _ hNLPos)) hStageBound
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← hAConditions, ← hG, ← hD1] at hMainBound
  generalize hDEq6 : (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * (G ^ 3 * l ^ 3) * D1 = D at hMainBound
  have hA2 : 2 ≤ A := (by omega : 2 ≤ 32 * (2 * widthFactor C + 1)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
  have hDLower : 4000 * (widthFactor C + 1) ≤ D := by
    rw [← hDEq6, hD1]; unfold stageConst
    have : 1 ≤ G ^ 3 * l ^ 3 := Nat.mul_pos (pow_pos (by omega) 3) (pow_pos (by omega) 3)
    have : 1 ≤ x ^ r := Nat.one_le_pow _ _ (by omega)
    calc 4000 * (widthFactor C + 1) ≤ 3 * 10 ^ 8 * 1 * (8 * 1 * 1 * widthFactor C) := by unfold widthFactor; omega
      _ ≤ _ := by gcongr <;> omega
  have hDLeLam : D ≤ lam := by
    rw [← hDEq6]
    calc _ ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * (G ^ 3 * l ^ 3) * D1 := by
          gcongr; exact affine_le_mul_of_one_le (by omega)
      _ = δ * l ^ 4 := by rw [hδ]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]; exact lp _ (by omega)
  have hgr : A ^ (Nat.log μ k + 1) ≤ z ^ 2 := pow_log_succ_le_sq h0 hA hkz (by omega) (by omega)
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam := by
    have := (Nat.log_anti_left (n := k) (by norm_num) μ2).trans (Nat.log_mono_right (b := 2) hk)
    calc _ ≤ l * (3 * r + 3 * (l + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (3 * r + 6) * l ^ 2 := mul_linear_le_quadratic (by omega)
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]; exact lp _ (by omega)
  have hM : 0 < M := by positivity
  have hPowLeDiv : 2 ^ (T / 2 + k₀) ≤ v / M := (Nat.le_div_iff_mul_le hM).2 (by
    calc _ = 2 ^ (T / 2 + 2 * k + k₀) * (k + 1) := by rw [hMAux4]; ring
      _ ≤ 2 ^ (T / 2 + 2 * k + k₀) * T ^ C'' := Nat.mul_le_mul_left _
          ((by rw [sq]; have := Nat.mul_le_mul_left T (by omega : 2 ≤ T); omega :
            k + 1 ≤ T ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ ≤ v := hv')
  have hVolumeEq : stageWidth (v / M) k = v / M * M := by unfold stageWidth; rw [mul_assoc]
  have hDivMulLe := Nat.div_mul_le_self v M
  have h7 := Nat.lt_div_mul_add (a := v) hM
  have hMLeDivMul : M ≤ v / M * M := Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow.trans hPowLeDiv)
  rw [← hVolumeEq] at hDivMulLe h7 hMLeDivMul
  have hTwoMulLe : 2 * ((C' + 1) * v₀) ≤ v := by
    rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ (by omega)).trans hv₀
  have hProdLe := Nat.mul_le_mul (Nat.mul_le_mul hgr hDLeLam) hDivMulLe
  have hStep := basic_companion hMainBound hF (by omega) (by omega) (by omega) hA2 hDLower (Nat.log μ k + 1) i (v / M) k hi
    (by omega) (Nat.lt_pow_succ_log_self (by omega) k) hk hPowLeDiv (by omega) (hProdLe.trans hT')
  have hK : K * _ ≤ z ^ 2 * lam * K * v := (Nat.mul_le_mul_left K hProdLe).trans_eq (by ring)
  exact DeductionBoxBound.mono hStep (by unfold BoxBudget.Le; exact ⟨hj, hK, Nat.mul_le_mul_right _ hK, le_rfl, hProdLe⟩)
    (flat_subinterval hF hi hIL) ((Nat.le_div_iff_mul_le hM).2 hv2) le_rfl
    (Nat.le_mul_of_pos_left _ (by unfold widthFactor; omega))

end
end AuxiliaryTheory.SignedSumProduct
