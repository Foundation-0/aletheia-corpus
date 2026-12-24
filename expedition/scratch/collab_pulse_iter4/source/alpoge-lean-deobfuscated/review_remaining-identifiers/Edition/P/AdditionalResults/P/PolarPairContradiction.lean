/- Reading edition
Combines valuation counting, chordal distance, orbit closure and twisted block
nonvanishing estimates into a real inequality contradiction, ruling out the polar fixed
pair configuration.
-/

import P.AdditionalResults.T.TorsionProofIngredientAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open scoped Classical

private theorem false_of_incompatible_weight_bounds {n wt m M T D Q U B f : ℝ} (hn : 0 < n) (hwt : 0 < wt) (hm : 0 < m) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (h₁ : n ^ 2 * wt ≤ 64 * (3 * m ^ 2) * (n * (2 * M + 1) * B + D / M * (n ^ 2 * (10 * U))))
    (h₂ : T * B ≤ (2 * m ^ 2 * n + T * f) * wt) (hU : U ≤ Q * wt) (hM' : 5760 * m ^ 2 * Q * D ≤ M)
    (hT : 3456 * M * m ^ 4 ≤ T) (hf : 1728 * m ^ 2 * M * f < n) : False := by
  have M0 : 0 < M := by linarith
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have a : 192 * m ^ 2 * (D / M * (10 * U)) ≤ wt / 3 := by
    have : 192 * m ^ 2 * (D / M * (10 * U)) ≤ 192 * m ^ 2 * (D / M * (10 * (Q * wt))) := by gcongr
    refine this.trans ?_
    rw [show 192 * m ^ 2 * (D / M * (10 * (Q * wt))) = 5760 * m ^ 2 * Q * D / M * (wt / 3) by ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one M0).2 hM')
  have b : 576 * m ^ 2 * M * B < 2 / 3 * (n * wt) := by
    refine lt_of_mul_lt_mul_left ?_ hTPos.le
    have b₁ : 576 * m ^ 2 * M * (T * B) ≤ 576 * m ^ 2 * M * ((2 * m ^ 2 * n + T * f) * wt) := by gcongr
    have b₂ : 3456 * M * m ^ 4 * (n * wt) ≤ T * (n * wt) := by gcongr
    have b₃ : 1728 * m ^ 2 * M * f * (T * wt) < n * (T * wt) := mul_lt_mul_of_pos_right hf (by positivity)
    nlinarith
  have c : 192 * m ^ 2 * ((2 * M + 1) * B) ≤ 192 * m ^ 2 * (3 * M * B) := by gcongr; linarith
  have d : n * wt ≤ 192 * m ^ 2 * ((2 * M + 1) * B) + n * (192 * m ^ 2 * (D / M * (10 * U))) :=
    le_of_mul_le_mul_left (by nlinarith) hn
  nlinarith [mul_le_mul_of_nonneg_left a hn.le]

theorem hProduct4 : hMulBound6 → embeddingDist_pseudometric_facts → exists_rational_fiber_discrepancy → ExistsBalancedSubset → BalancedSubsetGivesNormalization → GenericFiberClosure → ClosedFiberDiscrepancySumZero → ExistsNonzeroFiberDiscrepancy → FinitePlaceLogSumHeightBound → RationalMapCloseValuesBound → NoOrderedComponentPair := by
  intro p1 localStep hStageGain s1 hThreeIterates hAlgProjection hCentralizerBounds hTwistedBlockNe finite_place_log_sum_le_height rational_map_close_values_holds K L _ _ _ _ S thetaChar O₁ O₂ ρ₁ ρ₂ hD
  obtain ⟨τ₁, A, hA⟩ := s1 K L S
  have hC := hThreeIterates K L S τ₁ A hA
  obtain ⟨-, ⟨c₁, -, hN⟩, ⟨c₂, -, -⟩, -, -, -, hDComponent, -⟩ := id hD
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := hStageGain L S.P.m O₁ O₂ c₁ c₂
  obtain ⟨F₁, hF₁, hProjF⟩ := hAlgProjection K L S thetaChar O₁ O₂ ρ₁ ρ₂ τ₁ τ₁ hD hC
  choose! IsRelativelyClose hProjF using hProjF
  have dist := localStep K L S.s S.s' S.P.p₀ S.P.D S.Λ
  have hl : ∀ w ∈ S.Λ.S, 0 < S.Λ.primeWeight w := (dist 0 0 0).1
  have hU : (1 : ℝ) ≤ S.U := le_trans (by exact_mod_cast finrank_pos) S.hU
  have hWtNonneg : 0 ≤ S.Λ.wt := sum_nonneg fun w hw => (hl w hw).le
  have hwt : 0 < S.Λ.wt := hWtNonneg.lt_of_ne fun h => by have := S.hwt; rw [← h] at this; linarith
  have hm := S.P.m_ge_three
  have hM' : 1 ≤ S.P.M' := le_trans (by have := S.P.hQ; have := S.P.hD; exact Nat.succ_le_of_lt (by positivity)) S.P.hM'
  have hNLtCard : S.P.N < S.X.card := hN.trans_le (card_le_card (filter_subset _ _))
  have hFailBound : 4096 * (S.P.m ^ 2 * S.P.M' * S.P.fail) ≤ S.P.N := by
    refine le_trans (le_of_eq ?_) S.P.hN
    unfold InterpolationParams.fail InterpolationParams.quarticErrorBound; ring
  have hf1 : 1 ≤ S.P.fail := Nat.succ_le_of_lt (by unfold InterpolationParams.fail InterpolationParams.quarticErrorBound; positivity)
  have hb₁ : S.P.fail ≤ S.P.m ^ 2 * S.P.M' * S.P.fail := Nat.le_mul_of_pos_left _ (by positivity)
  have hb₂ : S.P.m ^ 2 ≤ S.P.m ^ 2 * S.P.M' * S.P.fail := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hOneLeMSq : 1 ≤ S.P.m ^ 2 := Nat.succ_le_of_lt (by positivity)
  have self_mem_eliminationSpace : ∀ x ∈ S.X, x ∉ F₁ → S.s x ∈ IsRelativelyClose x := fun x hx hF => ((hProjF x hx hF).1 _).2 .refl
  have closed : ∀ x ∈ S.X, x ∉ F₁ → ∀ v ∈ IsRelativelyClose x, ∀ v', SharesFiber O₁ O₂ v v' → v' ∈ IsRelativelyClose x := fun x hx hF v hWitness v' h =>
    ((hProjF x hx hF).1 _).2 ((((hProjF x hx hF).1 _).1 hWitness).tail h)
  have quot : ∀ v, Full2 O₁ O₂ v → P.eval v / Q.eval v = fiberDiscrepancy O₁ O₂ v := fun v hWitness => by
    rw [(hPQ v hWitness).2, mul_div_cancel_left₀ _ (hPQ v hWitness).1]
  have hP0 : P ≠ 0 := by
    obtain ⟨x, hx, hF⟩ := exists_mem_notMem_of_card_lt_card (show F₁.card < S.X.card by omega)
    obtain ⟨v, hWitness, hNonzero⟩ := hTwistedBlockNe L O₁ O₂ (IsRelativelyClose x) ⟨_, self_mem_eliminationSpace x hx hF⟩ fun v hWitness =>
      ⟨((hProjF x hx hF).2.2 v hWitness).1, ((hProjF x hx hF).2.2 v hWitness).2.1, closed x hx hF v hWitness⟩
    rintro rfl
    exact hNonzero (by rw [← quot v ((hProjF x hx hF).2.2 v hWitness).1]; simp)
  set Y := (S.X \ F₁).filter fun x => P.eval (S.s x) ≠ 0 with hY
  have hYProps : ∀ x ∈ Y, x ∈ S.X ∧ x ∉ F₁ ∧ P.eval (S.s x) ≠ 0 := fun x hx =>
    ⟨(mem_sdiff.1 (mem_filter.1 hx).1).1, (mem_sdiff.1 (mem_filter.1 hx).1).2, (mem_filter.1 hx).2⟩
  have hCardXLe : S.X.card ≤ Y.card + S.P.fail + 3 * S.P.m ^ 2 := by
    have a := card_filter_add_card_filter_not (s := S.X \ F₁) fun x => P.eval (S.s x) ≠ 0
    have b : ((S.X \ F₁).filter fun x => ¬ P.eval (S.s x) ≠ 0).card ≤ P.natDegree := by
      rw [← card_image_of_injective _ S.s.injective]
      refine card_le_degree_of_subset_roots fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_def.2 hz)
      exact (mem_roots hP0).2 (not_not.1 (mem_filter.1 hx).2)
    have c := le_card_sdiff F₁ S.X
    rw [← hY] at a
    omega
  have hBlockLeDiff : ∀ w ∈ S.Λ.S, ∀ x ∈ Y, ∃ v ∈ IsRelativelyClose x, w (fiberDiscrepancy O₁ O₂ (S.s x)) ≤ w (fiberDiscrepancy O₁ O₂ v - fiberDiscrepancy O₁ O₂ (S.s x)) := by
    intro w hw x hx
    obtain ⟨hx, hF, hNonzero⟩ := hYProps x hx
    have full := ((hProjF x hx hF).2.2 _ (self_mem_eliminationSpace x hx hF)).1
    have h0 : fiberDiscrepancy O₁ O₂ (S.s x) ≠ 0 := fun h => hNonzero (by rw [(hPQ _ full).2, h, mul_zero])
    by_contra hn
    push Not at hn
    have hs := sum_induction (s := IsRelativelyClose x) (fun v => fiberDiscrepancy O₁ O₂ v - fiberDiscrepancy O₁ O₂ (S.s x)) (fun t => w t < w (fiberDiscrepancy O₁ O₂ (S.s x)))
      (fun a b ha hb => (w.add_le a b).trans_lt (max_lt ha hb)) (by simpa using FinitePlace.pos_iff.2 h0) hn
    rw [sum_sub_distrib, hCentralizerBounds L S.P.m O₁ O₂ (IsRelativelyClose x) c₁ c₂ hDComponent fun v hWitness =>
      ⟨((hProjF x hx hF).2.2 v hWitness).1, closed x hx hF v hWitness⟩, zero_sub, map_neg_eq_map, sum_const, nsmul_eq_mul, map_mul,
      (p1 L w _ (S.Λ.prime w hw) (S.Λ.small w hw)).1 _ (card_pos.2 ⟨_, self_mem_eliminationSpace x hx hF⟩) ?_, one_mul] at hs
    · exact lt_irrefl _ hs
    · have a := (hProjF x hx hF).2.1
      have b := S.Λ.hundred_le_lam w hw
      have c := S.P.hp
      have d : S.P.m ≤ 4 * S.P.m * S.P.s₁ ^ 2 := by
        have : 0 < S.P.s₁ := by have := S.P.hs₁; omega
        calc S.P.m = 1 * S.P.m * 1 := by ring
          _ ≤ _ := by gcongr; · norm_num
                      · exact Nat.succ_le_of_lt (by positivity)
      omega
  choose! f hf using hBlockLeDiff
  have hFinrankLe : finrank ℚ K ≤ S.P.D := (Nat.le_self_pow two_ne_zero _).trans S.hD
  have loc : ∀ w, ∃ a e : K, e ≠ 0 ∧ (w ∈ S.Λ.S → (Y.card : ℝ) ^ 2 * S.Λ.primeWeight w ≤ 64 * (3 * S.P.m ^ 2 : ℕ) *
      (Y.card * (2 * S.P.M' + 1) * (Y.filter fun x =>
        ¬ projectiveDistance w ![(S.s x - S.s a) / S.s e, 1] ![(f w x - S.s a) / S.s e, 1] < 1).card * S.Λ.primeWeight w +
        S.P.D / S.P.M' * ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (S.s x - S.s x'))|)) := by
    intro w
    by_cases hw : w ∈ S.Λ.S
    · obtain ⟨a, e, he, h⟩ := rational_map_close_values_holds K L S.s w (S.Λ.p w) S.P.D S.P.M' (3 * S.P.m ^ 2) Y P Q (f w) (S.Λ.prime w hw)
        (S.Λ.small w hw) hM' hFinrankLe (by omega) (by omega) hP hQ (by
          intro x hx
          obtain ⟨hx', hF, hNonzero⟩ := hYProps x hx
          have full := ((hProjF x hx' hF).2.2 _ (self_mem_eliminationSpace x hx' hF)).1
          refine ⟨hNonzero, (hPQ _ full).1, ?_⟩
          rw [quot _ full, quot _ ((hProjF x hx' hF).2.2 _ (hf w hw x hx).1).1]
          exact (hf w hw x hx).2)
      exact ⟨a, e, he, fun _ => h⟩
    · exact ⟨0, 1, one_ne_zero, fun h => absurd h hw⟩
  choose a e he hloc using loc
  let τ₂ : AffineShift K L := ⟨a, e, he⟩
  obtain ⟨F₂, hF₂, hProj6⟩ := hAlgProjection K L S thetaChar O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD hC
  let sep : FinitePlace L → L → L → Prop := fun w x v => ¬ projectiveDistance w ![τ₂.u S.s x w, 1] ![τ₂.u S.s v w, 1] < 1
  let g : K → ℝ := fun x => ∑ w ∈ S.Λ.S, if sep w (S.s x) (f w x) then S.Λ.primeWeight w else 0
  have hTNonneg : (0 : ℝ) ≤ S.P.T := Nat.cast_nonneg _
  have hGNonneg : ∀ x, 0 ≤ g x := fun x => sum_nonneg fun w hw => by split_ifs; exacts [(hl w hw).le, le_rfl]
  have g1 : ∀ x, g x ≤ S.Λ.wt := fun x => sum_le_sum fun w hw => by split_ifs; exacts [le_rfl, (hl w hw).le]
  have g2 : ∀ x ∈ Y, x ∉ F₂ → S.P.T * g x ≤ 2 * S.P.m ^ 2 * S.Λ.wt := by
    intro x hx hF
    obtain ⟨hx', hF', -⟩ := hYProps x hx
    obtain ⟨C₂, h₂⟩ := hProj6 x hx' hF
    have a : g x ≤ ∑ v ∈ C₂, S.shiftDist τ₂ (S.s x) v :=
      calc g x ≤ ∑ w ∈ S.Λ.S, ∑ v ∈ C₂, if sep w (S.s x) v then S.Λ.primeWeight w else 0 :=
            sum_le_sum fun w hw => single_le_sum (f := fun v => if sep w (S.s x) v then S.Λ.primeWeight w else 0)
              (fun v _ => by split_ifs; exacts [(hl w hw).le, le_rfl])
              ((h₂.1 _).2 (((hProjF x hx' hF').1 _).1 (hf w hw x hx).1))
        _ = ∑ v ∈ C₂, ∑ w ∈ S.Λ.S, if sep w (S.s x) v then S.Λ.primeWeight w else 0 := sum_comm
        _ ≤ _ := sum_le_sum fun v _ => by
            rw [← sum_filter]
            exact (dist (τ₂.u S.s (S.s x)) (τ₂.u S.s v) 0).2.2.2.2
    have b : (C₂.card : ℝ) ≤ S.P.m := by exact_mod_cast h₂.2.1
    calc S.P.T * g x ≤ ∑ v ∈ C₂, S.P.T * S.shiftDist τ₂ (S.s x) v := by rw [← mul_sum]; gcongr
      _ ≤ ∑ _v ∈ C₂, 2 * S.P.m * S.Λ.wt := sum_le_sum fun v hWitness => (h₂.2.2 v hWitness).2.2
      _ = C₂.card * (2 * S.P.m * S.Λ.wt) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ S.P.m * (2 * S.P.m * S.Λ.wt) := by gcongr
      _ = _ := by ring
  have hB : S.P.T * ∑ x ∈ Y, g x ≤ (2 * S.P.m ^ 2 * Y.card + S.P.T * S.P.fail) * S.Λ.wt := by
    have b : ((Y.filter fun x => x ∈ F₂).card : ℝ) ≤ S.P.fail := by
      exact_mod_cast (card_le_card fun x hx => (mem_filter.1 hx).2).trans hF₂
    calc S.P.T * ∑ x ∈ Y, g x = ∑ x ∈ Y, S.P.T * g x := mul_sum _ _ _
      _ ≤ ∑ x ∈ Y, (2 * S.P.m ^ 2 * S.Λ.wt + if x ∈ F₂ then S.P.T * S.Λ.wt else 0) := sum_le_sum fun x hx => by
          split_ifs with h
          · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left (g1 x) hTNonneg)
          · rw [add_zero]; exact g2 x hx h
      _ = Y.card * (2 * S.P.m ^ 2 * S.Λ.wt) + (Y.filter fun x => x ∈ F₂).card * (S.P.T * S.Λ.wt) := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ Y.card * (2 * S.P.m ^ 2 * S.Λ.wt) + S.P.fail * (S.P.T * S.Λ.wt) := by gcongr
      _ = _ := by ring
  have ht : ∀ x ∈ S.X, logHeight₁ (S.s x) ≤ 2 * S.U := by
    intro x hx
    have a := (S.fits2 x hx).2.2
    have b := (abs_le.1 (S.A.close (S.s x))).1
    have c : (1 : ℝ) ≤ S.P.E * S.P.s₀ := by
      have hs₀ : 0 < S.P.s₀ := Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
      have hM : 0 < S.P.M := by have := S.P.hM; omega
      have hs₁ : 0 < S.P.s₁ := by have := S.P.hs₁; omega
      have hE : 0 < S.P.E := lt_of_lt_of_le (by positivity) S.P.hE
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hE hs₀)
    nlinarith [S.A.nonneg (S.s x)]
  have hLogSumLe : ∑ w ∈ S.Λ.S, ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (S.s x - S.s x'))| ≤ (Y.card : ℝ) ^ 2 * (10 * S.U) := by
    rw [sum_comm]
    calc _ ≤ ∑ _x ∈ Y, ∑ point3 ∈ Y, 10 * S.U := sum_le_sum fun x hx => by
          rw [sum_comm]
          refine sum_le_sum fun x' hx' => (finite_place_log_sum_le_height L _ _).trans ?_
          have a := logHeight₁_sub_le (S.s x) (S.s x')
          rw [totalWeight_eq_finrank] at a
          have b : (finrank ℚ L : ℝ) * Real.log 2 ≤ S.U * 1 :=
            mul_le_mul S.hU (by have := Real.log_two_lt_d9; linarith) (Real.log_nonneg one_le_two) (by linarith)
          linarith [ht x (hYProps x hx).1, ht x' (hYProps x' hx').1]
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  have hsum : ∑ w ∈ S.Λ.S, ((Y.filter fun x => sep w (S.s x) (f w x)).card : ℝ) * S.Λ.primeWeight w = ∑ x ∈ Y, g x := by
    rw [sum_comm]
    exact sum_congr rfl fun w _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine false_of_incompatible_weight_bounds (n := Y.card) (wt := S.Λ.wt) (m := S.P.m) (M := S.P.M') (T := S.P.T) (D := S.P.D) (Q := S.P.Q)
    (U := S.U) (B := ∑ x ∈ Y, g x) (f := S.P.fail) (by exact_mod_cast (by omega : 0 < Y.card)) hwt
    (by exact_mod_cast (by omega : 0 < S.P.m)) (by exact_mod_cast hM') (Nat.cast_nonneg _)
    (sum_nonneg fun x _ => hGNonneg x) ?_ hB S.hwt (by exact_mod_cast S.P.hM') (by exact_mod_cast S.P.hT) ?_
  · calc (Y.card : ℝ) ^ 2 * S.Λ.wt = ∑ w ∈ S.Λ.S, (Y.card : ℝ) ^ 2 * S.Λ.primeWeight w := mul_sum _ _ _
      _ ≤ _ := sum_le_sum fun w hw => hloc w hw
      _ = 64 * (3 * S.P.m ^ 2) * (Y.card * (2 * S.P.M' + 1) * ∑ x ∈ Y, g x + S.P.D / S.P.M' *
          ∑ w ∈ S.Λ.S, ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (S.s x - S.s x'))|) := by
          rw [← hsum, mul_sum S.Λ.S, mul_sum S.Λ.S, ← sum_add_distrib, mul_sum S.Λ.S]
          refine sum_congr rfl fun w _ => ?_
          have e' : (Y.filter fun x => sep w (S.s x) (f w x)) = Y.filter fun x =>
              ¬ projectiveDistance w ![(S.s x - S.s (a w)) / S.s (e w), 1] ![(f w x - S.s (a w)) / S.s (e w), 1] < 1 := by
            ext x; simp only [mem_filter]; rfl
          rw [e']
          push_cast
          ring
      _ ≤ _ := by gcongr
  · have : 1728 * S.P.m ^ 2 * S.P.M' * S.P.fail < Y.card := by
      have : 1728 * S.P.m ^ 2 * S.P.M' * S.P.fail = 1728 * (S.P.m ^ 2 * S.P.M' * S.P.fail) := by ring
      omega
    exact_mod_cast this

end TwoEmbeddingInterpolation.Resultant3
