/- Reading edition
Combines rank descent and recursive estimates by induction, preserving volume excess and
row independence when adjoining functions and controlling the resulting numerical bounds.
-/

module
public import P.Vojta.V.VolumeExcessRankDescent

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria

namespace VolumeExcessInductionAssembly

lemma matrix_bound_antitone {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : G' ≤ G) (hg : DeterminantDecayBound x V U G) : DeterminantDecayBound x V U G' := by
  obtain ⟨o, hf, hG, ho⟩ := hg
  exact ⟨o, hf, h.trans hG, ho⟩

lemma endpoint_cut_weight_mono_left {a b : ℕ} (k : ℕ) (h : a ≤ b) : endpointCutWeight a k ≤ endpointCutWeight b k :=
  Nat.pow_le_pow_left (by omega) k

lemma nonneg_of_admissible_specialization {𝒢 : Germ ℚ} {a X L L' : ℕ} {J : ℝ} (h : 𝒢.StronglyAdmissible a X L L' J) : 0 ≤ J := by
  obtain ⟨-, -, -, hX, m, hm, -⟩ := h
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) hm

lemma admissible_specialization_transfer (hGerm7 : GermBasicProperties) {𝒢 : Germ ℚ} {a X L L' a₁ L₁ L₁' : ℕ} {J : ℝ}
    (h : 𝒢.StronglyAdmissible a X L L' J) (hs : 𝒢.s ≤ a₁) (ha : a₁ ≤ L₁) (hL : 0 < L₁) (hL' : L₁' ≤ L') :
    𝒢.StronglyAdmissible a₁ X L₁ L₁' J :=
  (((hGerm7 ℚ 𝒢 a X L).2.2.2.2.2.2 L' J h).2 a₁ L₁ L₁' hs ha hL).1 hL'

lemma rank_descent_hypotheses_mono (hGerm7 : GermBasicProperties) {𝒢 : Germ ℚ} {a a₂ X L L₂ : ℕ} {J : ℝ} {ι β : Type} [Fintype ι]
    [Fintype β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (ha : a ≤ a₂) (hL : L ≤ L₂) (hX : 1 ≤ X) (hIndexJ : 0 ≤ J) (h : 𝒢.RankDescentHypotheses a X L J f v u) :
    𝒢.RankDescentHypotheses a₂ X L₂ J f v u := by
  obtain ⟨⟨⟨hc, hf⟩, hsum⟩, hli, ⟨⟨hSpanEq, hSpanMem⟩, hcard⟩, hinv⟩ := h
  have mono : ∀ g, 𝒢.weightedSimplex X L g → 𝒢.weightedSimplex X L₂ g := fun g hg => (hGerm7 ℚ 𝒢 a X L).1 X L₂ g hX le_rfl hL hg
  refine ⟨⟨⟨hc.trans ha, fun l => ⟨mono _ (hf l).1, (hf l).2⟩⟩, hsum.trans ?_⟩, hli,
    ⟨⟨hSpanEq, fun b i => mono _ (hSpanMem b i)⟩, hcard⟩, hinv⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hIndexJ

lemma volume_excess_append (hAux60 : RelativeTangentHeightTransfer) {𝒢 : Germ ℚ} {ι β : Type} [Fintype β] [DecidableEq β] {r m : ℕ}
    (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) {G : ℝ}
    (h : 𝒢.HasVolumeExcess f v u G) : 𝒢.HasVolumeExcess (Sum.elim f f') v u G :=
  hAux60.1 ι (ι ⊕ Fin m) (Fin r) (Fin r) β β (𝒢.z.val ∘ Sum.elim f f') Sum.inl (𝒢.derivationEvalMatrix v f) (𝒢.derivationEvalMatrix u f)
    (𝒢.derivationEvalMatrix v (Sum.elim f f')) (𝒢.derivationEvalMatrix u (Sum.elim f f')) 1 0 1 (Equiv.refl β) G G le_rfl
    (by rw [Matrix.one_mul]; rfl) (by rw [Matrix.zero_mul, zero_add, Matrix.one_mul]; rfl) (by simp) h

lemma derivative_row_indep_append {𝒢 : Germ ℚ} {ι : Type} {m : ℕ} (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K)
    (h : LinearIndependent ℚ (𝒢.derivationEvalMatrix 𝒢.D f).row) : LinearIndependent ℚ (𝒢.derivationEvalMatrix 𝒢.D (Sum.elim f f')).row :=
  LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ Sum.inl) h

lemma sq_mul_div_le_succ_sq_with_min {n r k : ℕ} {J : ℝ} (hr : r ≤ n) (hIndexJ : 0 ≤ J) :
    ((n : ℝ) + 2) ^ 2 * J / k ≤
      (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k + min (-(J / k)) (r * -(J / k)) - 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg hIndexJ (Nat.cast_nonneg k)
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hExpBound : -((r : ℝ) + 1) * (J / k) ≤ min (-(J / k)) (r * -(J / k)) :=
    le_min (by nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) ht]) (by nlinarith)
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hr') ht, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ht]

lemma two_mul_div_le_sq_mul_div (n k : ℕ) {J : ℝ} (hIndexJ : 0 ≤ J) : 2 * J / k ≤ ((n : ℝ) + 2) ^ 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg hIndexJ (Nat.cast_nonneg k)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ht

end VolumeExcessInductionAssembly

open VolumeExcessInductionAssembly in
theorem assemble_volume_excess_induction : VolumeExcessInductionAssembly := by
  intro hAux60 hGerm7 hUpBounds hStepAux hLocalHyp2 hIndHyp n
  induction n with
  | zero => intro 𝒢 a k X L r J ι β _ _ _ f v u hr; exact absurd hr (Nat.not_lt_zero r)
  | succ n ih =>
  intro 𝒢 a k X L r J ι β _ _ _ f v u hr hk hka hReduction hReductionAux hQ
  have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
  have hIndexJ : 0 ≤ J := nonneg_of_admissible_specialization hReduction
  have hs : 𝒢.s ≤ a := hReduction.1
  have hLPos : 0 < L := hReduction.2.2.1
  have hX : 1 ≤ X := by have := hReduction.2.2.2.1; omega
  set a' := up n a
  set b := up n a'
  set S := elimSizeBound n b ^ 4
  have haLe : a ≤ a' := (hUpBounds.1 n n a a le_rfl le_rfl).1
  have haPrimeLeB : a' ≤ b := (hUpBounds.1 n n a' a' le_rfl le_rfl).1
  have hUpLe : up r a ≤ a' := (hUpBounds.1 r n a a hrn le_rfl).2.1
  have hUpLeB : up r a' ≤ b := (hUpBounds.1 r n a' a' hrn le_rfl).2.1
  have hbLeS : b ≤ S := (hUpBounds.1 n n b b le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)
  have hsym : elimSizeBound r a' ^ 4 ≤ S :=
    Nat.pow_le_pow_left (hUpBounds.1 r n a' b hrn haPrimeLeB).2.2.2.1 4
  have hConvPos : 0 < convolveMatrix n b := (hUpBounds.1 n n b b le_rfl le_rfl).2.2.2.2.1
  have haLeS : a' ≤ S := haPrimeLeB.trans hbLeS
  set L₁ := S * L with hL₁
  set L₂ := L₁ + endpointCutWeight a' 7 with hL₂
  have hSLeLOne : S ≤ L₁ := Nat.le_mul_of_pos_right S hLPos
  have hSLeLTwo : S ≤ L₂ := hSLeLOne.trans (Nat.le_add_right _ _)
  have hL1Pos : 0 < L₁ := by omega
  have hL2Pos : 0 < L₂ := by omega
  set c := 1000 * (S + 1) with hc
  set Y := endpointCutWeight S 13 * convolveMatrix n b with hY
  set A := endpointCutWeight b 10 * convolveMatrix n b with hA
  have hConvSucc : convolveMatrix (n + 1) a = Y ^ (2 * n + 6) := rfl
  have hCutWeight : ∀ j, endpointCutWeight S j = c ^ j := fun j => rfl
  have hSc : S ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hCutBLe : endpointCutWeight b 10 ≤ c ^ 10 := (endpoint_cut_weight_mono_left 10 hbLeS).trans (hCutWeight 10).le
  have hCutApexLe : endpointCutWeight a' 7 ≤ c ^ 7 := (endpoint_cut_weight_mono_left 7 haLeS).trans (hCutWeight 7).le
  have hConvLeA : convolveMatrix n b ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hY' : Y = c ^ 13 * convolveMatrix n b := by rw [hY, hCutWeight]
  clear_value a' b S c Y A L₁ L₂
  subst hY' hA
  clear hY
  have hOneLeProd : 1 ≤ c ^ 13 * convolveMatrix n b := Nat.mul_pos (Nat.pow_pos hc1) hConvPos
  have hPowEightLe2 : c ^ 8 ≤ c ^ 13 * convolveMatrix n b :=
    (Nat.pow_le_pow_right hc1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ hConvPos)
  have hCutLe : endpointCutWeight b 10 * convolveMatrix n b ≤ c ^ 13 * convolveMatrix n b :=
    Nat.mul_le_mul_right _ (hCutBLe.trans (Nat.pow_le_pow_right hc1 (by norm_num)))
  have hLTwoLe : L₂ ≤ c ^ 8 * L := by
    have h1 : S * L ≤ c ^ 7 * L := Nat.mul_le_mul_right _ (hSc.trans (Nat.le_self_pow (by norm_num) c))
    have h2 : endpointCutWeight a' 7 ≤ c ^ 7 * L := hCutApexLe.trans (Nat.le_mul_of_pos_right _ hLPos)
    have h3 : 2 * (c ^ 7 * L) ≤ c ^ 8 * L := by
      calc 2 * (c ^ 7 * L) ≤ c * (c ^ 7 * L) := Nat.mul_le_mul_right _ (by omega)
        _ = c ^ 8 * L := by rw [pow_succ' c 7, mul_assoc]
    omega
  have hPowLe : ∀ j, j ≤ 2 * n + 6 → (c ^ 13 * convolveMatrix n b) ^ j * L ≤ convolveMatrix (n + 1) a * L := fun j hj => by
    rw [hConvSucc]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hOneLeProd hj)
  have hAdmissibleAPrime : 𝒢.StronglyAdmissible a' X L₁ (L₁ + endpointCutWeight a' 7) J := by
    refine admissible_specialization_transfer hGerm7 hReduction (hs.trans haLe) (haLeS.trans hSLeLOne) hL1Pos ?_
    rw [← hL₂]
    calc L₂ ≤ c ^ 8 * L := hLTwoLe
      _ ≤ (c ^ 13 * convolveMatrix n b) ^ 1 * L := Nat.mul_le_mul_right _ (by rw [pow_one]; exact hPowEightLe2)
      _ ≤ _ := hPowLe 1 (by omega)
  have hDataA : 𝒢.RankDescentHypotheses a X L₁ J f v u :=
    rank_descent_hypotheses_mono hGerm7 le_rfl (hL₁ ▸ Nat.le_mul_of_pos_left L (by omega)) hX hIndexJ hReductionAux
  rcases hStepAux 𝒢 a a' k X L₁ r J ι β f v u hk hka hUpLe hAdmissibleAPrime hDataA with hSA | hAlg
  ·
    rw [← hL₂] at hSA
    obtain ⟨m, f', hfSpec, hfBound⟩ := hSA
    have hDataAPrime : 𝒢.RankDescentHypotheses a' X L₂ J (Sum.elim f f') v u := by
      obtain ⟨-, hli, hbasis, hinv⟩ := rank_descent_hypotheses_mono (L₂ := L₂) hGerm7 haLe (by omega) hX hIndexJ hDataA
      exact ⟨hfSpec, derivative_row_indep_append f f' hli, hbasis, hinv⟩
    have hAdmissibleB : 𝒢.StronglyAdmissible b X L₂ ((endpointCutWeight b 10 * convolveMatrix n b) ^ (2 * r + 3) * L₂) J := by
      refine admissible_specialization_transfer hGerm7 hReduction (hs.trans (haLe.trans haPrimeLeB)) (hbLeS.trans hSLeLTwo) hL2Pos ?_
      calc (endpointCutWeight b 10 * convolveMatrix n b) ^ (2 * r + 3) * L₂ ≤
            (c ^ 13 * convolveMatrix n b) ^ (2 * r + 3) * ((c ^ 13 * convolveMatrix n b) * L) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hCutLe _) (hLTwoLe.trans (Nat.mul_le_mul_right _ hPowEightLe2))
        _ = (c ^ 13 * convolveMatrix n b) ^ (2 * r + 3 + 1) * L := by rw [← mul_assoc, ← pow_succ]
        _ ≤ _ := hPowLe _ (by omega)
    have hRatioNonneg : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k :=
      div_nonneg (mul_nonneg (sq_nonneg _) hIndexJ) (Nat.cast_nonneg k)
    have hΛ : -J ≤ -(J / k) := neg_le_neg (div_le_self hIndexJ (by exact_mod_cast hk))
    obtain ⟨𝒢', X', L', m', r', b', f'', v', u', hr', hStepBounds, hStepAux2, hQ'⟩ :=
      hIndHyp 𝒢 a' b k (endpointCutWeight b 10 * convolveMatrix n b) X L₂ r J _ (-(J / k)) (ι ⊕ Fin m) β (Sum.elim f f') v u hk
        (hka.trans haLe) hUpLeB (Nat.le_mul_of_pos_right _ hConvPos) hAdmissibleB hDataAPrime hRatioNonneg
        (volume_excess_append hAux60 f f' v u hQ) hΛ (by rwa [neg_neg])
    have hStageWeight : 𝒢'.StronglyAdmissible b X' L' (convolveMatrix n b * L') J :=
      admissible_specialization_transfer hGerm7 hStepBounds hStepBounds.1 hStepBounds.2.1 hStepBounds.2.2.1 (Nat.mul_le_mul_right _ hConvLeA)
    exact ih 𝒢' b k X' L' r' J (Fin m') (Fin b') f'' v' u' (by omega) hk (hka.trans (haLe.trans haPrimeLeB))
      hStageWeight hStepAux2 (matrix_bound_antitone (sq_mul_div_le_succ_sq_with_min hrn hIndexJ) hQ')
  ·
    rw [← hL₂] at hAlg
    have hAdmissibleS : 𝒢.StronglyAdmissible S X L₂ (endpointCutWeight S 11 * L₂) J := by
      refine admissible_specialization_transfer hGerm7 hReduction (hs.trans (haLe.trans haLeS)) hSLeLTwo hL2Pos ?_
      calc endpointCutWeight S 11 * L₂ ≤ c ^ 11 * (c ^ 8 * L) := Nat.mul_le_mul (le_of_eq (hCutWeight 11)) hLTwoLe
        _ = c ^ 19 * L := by rw [← mul_assoc, ← pow_add]
        _ ≤ (c ^ 13) ^ 2 * L := by
          rw [← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc1 (by norm_num))
        _ ≤ (c ^ 13 * convolveMatrix n b) ^ 2 * L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.le_mul_of_pos_right _ hConvPos) 2)
        _ ≤ _ := hPowLe 2 (by omega)
    exact hLocalHyp2 𝒢 a' S k X L₂ r J ι β f v u hk (hka.trans haLe) hsym hAdmissibleS
      (rank_descent_hypotheses_mono (L₂ := L₂) hGerm7 haLe (by omega) hX hIndexJ hDataA) hAlg
      (matrix_bound_antitone (two_mul_div_le_sq_mul_div (n + 1) k hIndexJ) hQ)

end ArithmeticCore.V.AtlasAssembly
