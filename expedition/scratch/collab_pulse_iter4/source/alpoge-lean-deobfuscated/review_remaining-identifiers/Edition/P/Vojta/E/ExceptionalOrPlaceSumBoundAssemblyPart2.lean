/- Reading edition
Combines lifting, specialization, denominator and triangular elimination results with
numeric level and logarithmic estimates to prove that data is either exceptional or
satisfies the scaled place-sum bound.
-/

import P.Vojta.L.LogJacobianPlaceSumBoundStatements
import P.Vojta.E.EndpointWeightAndGermBasicsPart2

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial NumberField Module Matrix Height ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.PolyNorms (Small2)
open Fintype (card)

namespace ExceptionalDichotomyAssembly

theorem exists_minor_det_ne_zero_of_rank_eq_cols {K : Type} [Field K] {m s : ℕ} (B : Matrix (Fin m) (Fin s) K)
    (hB : B.rank = s) : ∃ I : Fin s → Fin m, (B.submatrix I id).det ≠ 0 := by
  obtain ⟨κ, a, -, hSpanEq, hli⟩ := exists_linearIndependent' K B.row
  have : Finite κ := hli.finite_of_isNoetherian
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    rw [← finrank_span_eq_card hli, hSpanEq, ← rank_eq_finrank_span_row, hB]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent K (B.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

theorem aeval_ne_zero_of_algebraic_independent {K ι : Type} [Field K] [CharZero K] {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  intro h0
  apply hH
  have h1 : aeval y (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h0
  have h2 := hy.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h2, map_zero])

theorem add_two_pow_le_baseBudget (a β : ℕ) : a + 2 ^ β ≤ baseBudget a β := by
  unfold baseBudget
  have h1 : a + 2 ^ β ≤ 2 ^ (a + β + 1) := by
    have ha : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ a ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ β ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h4 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  nlinarith

theorem base_bound_le_transfer_bound (hM : RankDescentGrowthBounds) (a β : ℕ) : baseBudget a β ≤ towerBudget a β :=
  (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem level_sum_le_depth_mul (hM : RankDescentGrowthBounds) {a β L : ℕ} (hL : 0 < L) :
    L + 2 * endpointCutWeight (towerBudget a β) 1 + endpointCutWeight (towerBudget a β) 2 + endpointCutWeight (towerBudget a β) 4 + 3 ≤
      depth a β * L := by
  have hm : 0 < convolveMatrix (a ^ 2 + 1) (towerBudget a β) :=
    (hM.1 _ _ (towerBudget a β) (towerBudget a β) le_rfl le_rfl).2.2.2.2.1
  have hWeightLe : endpointCutWeight (towerBudget a β) 9 ≤ depth a β := by
    unfold depth; exact Nat.le_mul_of_pos_right _ hm
  generalize towerBudget a β = A at hWeightLe ⊢
  have h1 : 1000 ≤ endpointCutWeight A 1 := by simp [endpointCutWeight]
  have h12 : endpointCutWeight A 1 ≤ endpointCutWeight A 4 := endpointCutWeight_mono_right A (by norm_num)
  have hW2LeW4 : endpointCutWeight A 2 ≤ endpointCutWeight A 4 := endpointCutWeight_mono_right A (by norm_num)
  have hW1LeW5 : endpointCutWeight A 1 ≤ endpointCutWeight A 5 := endpointCutWeight_mono_right A (by norm_num)
  have hW9Eq : endpointCutWeight A 9 = endpointCutWeight A 4 * endpointCutWeight A 5 := by rw [← endpointCutWeight_add]
  have hc : 2 * endpointCutWeight A 1 + endpointCutWeight A 2 + endpointCutWeight A 4 + 4 ≤ endpointCutWeight A 9 := by
    rw [hW9Eq]; nlinarith [Nat.mul_le_mul_left (endpointCutWeight A 4) (h1.trans hW1LeW5)]
  calc L + 2 * endpointCutWeight A 1 + endpointCutWeight A 2 + endpointCutWeight A 4 + 3
      ≤ (2 * endpointCutWeight A 1 + endpointCutWeight A 2 + endpointCutWeight A 4 + 4) * L := by
        nlinarith [Nat.mul_le_mul_left (2 * endpointCutWeight A 1 + endpointCutWeight A 2 + endpointCutWeight A 4) hL]
    _ ≤ endpointCutWeight A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ hWeightLe

theorem size_bound_le_two_pow_size {a β L₃ D : ℕ} (ha : a ≤ L₃) (hβ : β ≤ L₃) (hD : L₃ + 2 ≤ D) :
    a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4 ≤ 2 ^ size D := by
  have hS2 : 2 ≤ size L₃ := two_le_size3 L₃
  have haS : a ≤ size L₃ := ha.trans (le_size L₃)
  have hBetaLe : β ≤ size L₃ := hβ.trans (le_size L₃)
  have hlt : size L₃ < 2 ^ size L₃ := Nat.lt_two_pow_self
  have hSizeAdd : size (L₃ + 2) = size L₃ ^ 4 := by unfold size; rw [pow_add, pow_mul]; norm_num
  have h4 : 4 * size L₃ + 4 ≤ size D := by
    have hCubeLe : 2 ^ 3 ≤ size L₃ ^ 3 := Nat.pow_le_pow_left hS2 3
    have hp : size L₃ ^ 4 = size L₃ ^ 3 * size L₃ := pow_succ _ _
    have : 4 * size L₃ + 4 ≤ size L₃ ^ 4 := by rw [hp]; nlinarith
    exact this.trans (hSizeAdd ▸ size_mono10 hD)
  have haLe : a ≤ 2 ^ size L₃ := haS.trans hlt.le
  calc a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4
      ≤ (2 ^ size L₃) ^ 2 * 2 ^ size L₃ * (4 * 2 ^ size L₃) * 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left haLe 2)
          (Nat.pow_le_pow_right (by norm_num) hBetaLe)) (by omega)) le_rfl
    _ = 2 ^ (4 * size L₃ + 4) := by ring
    _ ≤ 2 ^ size D := Nat.pow_le_pow_right (by norm_num) h4

theorem mul_dim_error_le_div_two_pow {a n d β : ℕ} {J lambdaNNReal Λ' Λ : ℝ} (hnd : n + d ≤ a) (hIndexJ : 0 ≤ J) (hLambdaNonneg8 : 0 ≤ lambdaNNReal)
    (hLambdaLe10 : lambdaNNReal ≤ J / (2 ^ (β + 3) * a ^ 2)) (hLambdaEq5 : Λ' = J / (2 ^ (β + 1) * a ^ 2)) (hΛ : 0 ≤ Λ)
    (hLevelBound15 : (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 ≤ J) :
    (d : ℝ) * n * (lambdaNNReal + Λ' + 2 * Λ + n) ≤ J / 2 ^ β := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn hd
    simp only [Nat.cast_zero, zero_mul]
    exact div_nonneg hIndexJ (by positivity)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hP : (0 : ℝ) < 2 ^ β * a ^ 2 := by positivity
  set W := J / (2 ^ β * a ^ 2) with hW
  have hWNonneg : 0 ≤ W := div_nonneg hIndexJ hP.le
  have hJEq : J / (2 ^ (β + 3) * a ^ 2) = W / 8 := by rw [hW, pow_add]; field_simp; ring
  have e2 : J / (2 ^ (β + 1) * a ^ 2) = W / 2 := by rw [hW, pow_add]; field_simp
  have hna : (n : ℝ) ≤ a := by exact_mod_cast (by omega : n ≤ a)
  have hda : (d : ℝ) ≤ a := by exact_mod_cast (by omega : d ≤ a)
  have h4 : 2 * Λ + a ≤ W / 4 := by
    rw [hW, div_div, le_div_iff₀ (by positivity)]
    calc (2 * Λ + a) * (2 ^ β * a ^ 2 * 4) = (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 := by ring
      _ ≤ J := hLevelBound15
  have hsum : lambdaNNReal + Λ' + 2 * Λ + n ≤ 7 / 8 * W := by rw [hLambdaEq5, e2]; rw [hJEq] at hLambdaLe10; linarith
  have hSumNonneg : 0 ≤ lambdaNNReal + Λ' + 2 * Λ + n := by
    rw [hLambdaEq5, e2]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hdn : (d : ℝ) * n ≤ a ^ 2 := by
    rw [sq]; exact mul_le_mul hda hna (Nat.cast_nonneg _) ha'.le
  calc (d : ℝ) * n * (lambdaNNReal + Λ' + 2 * Λ + n) ≤ a ^ 2 * (7 / 8 * W) :=
        mul_le_mul hdn hsum hSumNonneg (by positivity)
    _ = 7 / 8 * (J / 2 ^ β) := by rw [hW]; field_simp
    _ ≤ J / 2 ^ β := by have : 0 ≤ J / 2 ^ β := div_nonneg hIndexJ (by positivity); linarith

theorem scaled_level_bound_le {a β : ℕ} {T Q scale32 J : ℝ} (hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4 ≤ Q)
    (hQ : Q * scale32 ≤ J) (hl : 1 / 2 ≤ scale32) : (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * scale32) + a) * 4 ≤ J := by
  have h1 : 2 * (T * scale32) + a ≤ (2 * T + 2 * a) * scale32 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (by linarith : (0 : ℝ) ≤ 2 * scale32 - 1)]
  have hc : 0 ≤ (a : ℝ) ^ 2 * 2 ^ β * 4 := by positivity
  calc (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * scale32) + a) * 4 = (a ^ 2 * 2 ^ β * 4) * (2 * (T * scale32) + a) := by
        ring
    _ ≤ (a ^ 2 * 2 ^ β * 4) * ((2 * T + 2 * a) * scale32) := mul_le_mul_of_nonneg_left h1 hc
    _ = (a ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4) * scale32 := by ring
    _ ≤ Q * scale32 := mul_le_mul_of_nonneg_right hcast (by linarith)
    _ ≤ J := hQ

end ExceptionalDichotomyAssembly

open ExceptionalDichotomyAssembly in
theorem exceptional_or_place_sum_bound : ExceptionalDichotomyAssembly := by
  intro hB hR hM hRA hRoot hRootAux hRootSize hC hSB F σ _ _ _ _ a β X L r J R x V 𝒢 c hT hD hDDeg hc
  have hLPos : 0 < L := hD.2.2.1
  have hMBound := base_bound_le_transfer_bound hM a β
  have hWeightBound := add_two_pow_le_baseBudget a β
  have hBetaLt : β < 2 ^ β := Nat.lt_two_pow_self
  have hDL := level_sum_le_depth_mul (a := a) (β := β) hM hLPos
  set A := towerBudget a β with hADef
  set D := depth a β * L with hDDef
  have hsA : 𝒢.s ≤ A := hD.1
  have hALe : A ≤ L := hD.2.1
  have hX2 : 2 ≤ X := hD.2.2.2.1
  have hX1 : 1 ≤ X := by omega
  have hCardLe : card σ ≤ A := by have := hT.1; omega
  obtain ⟨hJLow, hJHigh⟩ := (hR ℚ 𝒢 A X L).2.2.2.2.2.2 D J hD
  obtain ⟨𝒢', ε, ξ, hsurj, hU, hEpsSpec, hXiSpec, halg⟩ :=
    hRoot F σ a β A X L r R x V 𝒢 c hT hMBound hsA hALe hX2 fun k => ⟨(hc k).1, (hc k).2.1⟩
  obtain ⟨E, hEControl, hE⟩ := hRootAux F σ a β X L r J 𝒢 𝒢' ε c ξ hT.1 hD hDDeg
    (fun k => ⟨(hc k).1, by rw [(hc k).2.1]; exact (hc k).2.2⟩) hsurj hU halg
  subst hEpsSpec
  have hR1 : 𝒢'.Admissible4 A X (L + endpointCutWeight A 1) 3 := by
    refine hRA F 𝒢 𝒢' ε A X _ 3 hsurj ((hJHigh A _ 0 hsA (by omega) (by omega)).2.1 3 ?_)
    have := endpointCutWeight_mono_right A (show 3 ≤ 4 by norm_num); omega
  obtain ⟨s, e, P, coeffMatrix, rankMatrix, hind, hrows, hrank, hRowSpec, hA1, hP⟩ :=
    hRootSize F σ (Fin r) 𝒢' A X (L + endpointCutWeight A 1) (off_lines_criterion R) ξ V hR1 hCardLe (fun l => (hU.2 l).1) hXiSpec
      hT.2.2.2.2
  have hbound : ∀ i, Bounded2 (size (L + endpointCutWeight A 1 + endpointCutWeight A 2)) (off_lines_criterion R i) := fun i =>
    (hB (σ ⊕ Fin r) σ (2 ^ β) _ (off_lines_criterion R i) 0).1
      (by have := le_size (L + endpointCutWeight A 1 + endpointCutWeight A 2); omega)
      ((hB (Option σ) (σ ⊕ Fin r) (2 ^ β) 0 (R i) 0).2.2.2.2.2.2.2.2.2.1 (hT.2.2.1 i) _)
  have hcard : card σ + r + finrank ℚ F ≤ A := by have := hT.1; have := hT.2.1; omega
  rcases hC F σ A X (L + endpointCutWeight A 1 + endpointCutWeight A 2) r s e (off_lines_criterion R) P (𝒢'.z.val ∘ ξ) V coeffMatrix hcard
      (by omega) hX2 hT.2.2.2.1 hbound hT.2.2.2.2 hRowSpec hA1 hP with
    hErrorBound3 | ⟨H, hHeightLe45, hHs, hCosetMem⟩ | hcomp
  · left
    obtain ⟨H, hHeightLe45, hHSpec, hCosetMem⟩ := hErrorBound3
    exact ⟨H, hHeightLe45, (hB σ σ _ _ H 0).1
      (Nat.pow_le_pow_right (by norm_num) (size_mono10 (by omega))) hHSpec, hCosetMem⟩
  ·
    exfalso
    set L₃ := L + endpointCutWeight A 1 + endpointCutWeight A 2 + endpointCutWeight A 4 with hLSpec4
    set xBound := X ^ 2 ^ size (L₃ + endpointCutWeight A 1) with hXB
    have hPowLeGlobal : X ^ 2 ^ size L₃ ≤ xBound :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (size_mono10 (by omega)))
    have hXPowPos : 1 ≤ X ^ 2 ^ size L₃ := Nat.one_le_pow _ _ (by omega)
    have hXLeGlobal : X ≤ xBound := (Nat.le_self_pow (by positivity) X).trans hPowLeGlobal
    have hy : ∀ i, 𝒢'.weightedSimplex xBound L₃ ((ξ ∘ Sum.inl ∘ e) i) := fun i =>
      𝒢'.weightedSimplex_mono2 hX1 hXLeGlobal (by omega) (hU.2 _).1
    have hsLeCard : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
    have hf := (hR F 𝒢' A xBound L₃).2.2.2.1 (Fin s) (ξ ∘ Sum.inl ∘ e) H hR1.1 (by omega) (by omega)
      (by rw [Fintype.card_fin]; exact le_two_pow_of_le2 (by omega)) hy (small_mono10 hXPowPos hPowLeGlobal le_rfl hHs)
    have hGoodAt : 𝒢'.Admissible4 A xBound (L₃ + endpointCutWeight A 1) 0 :=
      hRA F 𝒢 𝒢' ε A xBound _ 0 hsurj
        ((hJHigh A (L₃ + endpointCutWeight A 1) 0 hsA (by omega) (by omega)).2.2 0 (by rw [endpointCutWeight_zero]; omega))
    have hAevalZero : 𝒢'.z.val (aeval (ξ ∘ Sum.inl ∘ e) H) = 0 := by
      rw [(aeval_mem_and_val_aeval12 𝒢'.z _ (fun i => (hy i).1) H).2]; exact hCosetMem
    exact ((hR F 𝒢' A xBound (L₃ + endpointCutWeight A 1)).2.2.2.2.1 _ hGoodAt hf).1 (aeval_ne_zero_of_algebraic_independent hind hHeightLe45) hAevalZero
  ·
    right
    have hRankEq : (E * rankMatrix).rank = s := by
      rw [rank_mul_eq_right_of_isUnit_det E rankMatrix (isUnit_iff_ne_zero.mpr hEControl), hrank]
    obtain ⟨I, hI⟩ := exists_minor_det_ne_zero_of_rank_eq_cols (E * rankMatrix) hRankEq
    obtain ⟨N, hNSpec, hNRank, hNEq⟩ := hE s I
    have hCA : E.submatrix I id * 𝒢'.derivationEvalMatrix 𝒢'.D ξ = (E * rankMatrix).submatrix I id * coeffMatrix := by
      rw [hrows, ← Matrix.mul_assoc]
      congr 1
    rw [hCA] at hNEq
    have hLogXNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
    have hLogXHalf : 1 / 2 ≤ Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      have := Real.log_two_gt_d9
      linarith
    have hJNonneg : 0 ≤ J := le_trans (by positivity) hJLow
    have hLayerBound := size_bound_le_two_pow_size (a := a) (β := β) (L₃ := L + endpointCutWeight A 1 + endpointCutWeight A 2 + endpointCutWeight A 4) (D := D)
      (by omega) (by omega) (by omega)
    have hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * 2 ^ size (L + endpointCutWeight A 1 + endpointCutWeight A 2 + endpointCutWeight A 4) + 2 * a) * 4
        ≤ ((2 ^ size D : ℕ) : ℝ) := by exact_mod_cast hLayerBound
    have hLevelBound15 := scaled_level_bound_le (a := a) (β := β) hcast hJLow hLogXHalf
    unfold LogMinorDiscrBound
    intro a' b' ha' hb'
    refine (hSB F σ (Fin r) s N (2 ^ size (L + endpointCutWeight A 1 + endpointCutWeight A 2 + endpointCutWeight A 4) * Real.log X)
      (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) V coeffMatrix ((E * rankMatrix).submatrix I id) hNSpec
      (mul_nonneg (pow_nonneg zero_le_two _) hLogXNonneg)
      (div_nonneg hJNonneg (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _))) hRowSpec hI hcomp hNEq
      a' b' ha' hb').trans ?_
    gcongr
    exact mul_dim_error_le_div_two_pow (by have := hT.1; omega) hJNonneg (Real.log_natCast_nonneg N) hNRank rfl
      (mul_nonneg (pow_nonneg zero_le_two _) hLogXNonneg) hLevelBound15

end ArithmeticCore.V.AtlasAssembly
