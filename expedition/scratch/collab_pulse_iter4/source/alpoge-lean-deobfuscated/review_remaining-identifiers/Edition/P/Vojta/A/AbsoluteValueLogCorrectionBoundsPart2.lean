/- Reading edition
Combines valuation bounds, derivation lifts and an adapted logarithmic Jacobian to obtain
absolute value bounds for corrections associated with a controlled test family.
-/

module
public import P.Vojta.L.LogDerivativeCorrectionStatements
import P.Vojta.E.EndpointWeightAndGermBasicsPart2
import P.Vojta.L.LogDerivativeIntegralityAndTowerSizesPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly.LogDerivativeIntegrality
open Fintype (card)

theorem log_correction_of_valuation_bounds : LogCorrectionFromValuationBounds := by
  intro hCMul hEquivExt hWeight hHoms hDual hIB hPBound F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ hLevelSet f hτ
    hfU hfind hRelated3 w C A B
  classical
  obtain ⟨hb2, hsa, hStageBound, hMemPreimage, hbasis, -, -, -, -, hJac, -, -⟩ := hLevelSet
  have hSLeA : 𝒢.s ≤ a' := hStageBound.1
  have hALeL : a' ≤ L := hStageBound.2.1
  have hX : 2 ≤ X := hStageBound.2.2.1
  have hX1 : 1 ≤ X := by omega
  have haPos : 0 < a' := one_le_of_towerSize_sq_le hb2
  have hScaleLeAPrime : elimSizeBound r a ≤ a' := towerSize_le_of_sq_le hb2
  have hElimLe : a ≤ elimSizeBound r a := le_elim_size_bound r a
  have hcard := hbasis.2
  simp only [Fintype.card_fin] at hcard
  have hrLe : r ≤ a' := by omega
  have hCardBetaLe : card β ≤ a' := by omega
  have hCardLe : card ι ≤ a' := by have := hMemPreimage.1; omega
  have hBoundary : 𝒢.GridBoundary X L v :=
    ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun b i => hbasis.1.2 (Sum.inl b) i⟩
  have huF : 𝒢.GridBoundary X L u :=
    ⟨hbasis.1.1.comp Sum.inr Sum.inr_injective, fun b i => hbasis.1.2 (Sum.inr b) i⟩
  have hEndpoint := cut_weight_sum_le a' L r hrLe
  obtain ⟨c1, hc1⟩ : ∃ c, c = endpointCutWeight a' 1 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = endpointCutWeight a' 2 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c, c = endpointCutWeight a' 3 := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c, c = endpointCutWeight a' 4 := ⟨_, rfl⟩
  obtain ⟨c6, hc6⟩ : ∃ c, c = endpointCutWeight a' 6 := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R, R = (r + 1) * endpointCutWeight a' 1 := ⟨_, rfl⟩
  have hR6 : (r + 6) * endpointCutWeight a' 1 = R1 + 5 * c1 := by rw [hR1, hc1]; ring
  rw [hR6] at hEndpoint
  have h21 : c1 ≤ c2 := by rw [hc1, hc2]; exact endpointCutWeight_mono_right a' (by norm_num)
  have h32 : c2 ≤ c3 := by rw [hc2, hc3]; exact endpointCutWeight_mono_right a' (by norm_num)
  have hBranchLe : c3 ≤ c4 := by rw [hc3, hc4]; exact endpointCutWeight_mono_right a' (by norm_num)
  have hOneLeC1 : 1 ≤ c1 := by rw [hc1]; exact endpointCutWeight_pos a' 1
  rw [← hc1, ← hc2, ← hc3, ← hc4, ← hc6] at hEndpoint
  obtain ⟨L0, hL0⟩ : ∃ L', L' = L + c1 + c3 := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L', L' = L0 + c2 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L', L' = L1 + c1 := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ L', L' = L2 + c1 := ⟨_, rfl⟩
  obtain ⟨LTop, hLTop⟩ : ∃ L', L' = L + c1 + c3 + c2 + (R1 + 5 * c1) := ⟨_, rfl⟩
  have hAdmissible : ∀ L' k, L ≤ L' → L' + endpointCutWeight a' k ≤ L + c6 → 𝒢.Admissible4 a' X L' k := fun L' k h1 h2 =>
    ⟨hSLeA, hALeL.trans h1, hX, fun H hH hs => hStageBound.2.2.2 H hH
      (small_mono10 hX1 le_rfl (size_mono10 (hc6 ▸ h2)) hs)⟩
  have hSimplexMono : ∀ {L' L'' : ℕ} {g : 𝒢.K}, L' ≤ L'' → 𝒢.weightedSimplex X L' g → 𝒢.weightedSimplex X L'' g :=
    fun h hg => 𝒢.weightedSimplex_mono2 hX1 le_rfl h hg
  have hD : ∀ (L' : ℕ) (d : Derivation ℚ 𝒢.K 𝒢.K) (g : 𝒢.K), L ≤ L' → L' + c2 ≤ L + c6 →
      𝒢.weightedSimplex X L' g → (∀ i, 𝒢.weightedSimplex X L' (d (𝒢.T i))) → 𝒢.weightedSimplex X (L' + c2) (d g) :=
    fun L' d g h1 h2 hg hd =>
      hc2 ▸ (hWeight F 𝒢 a' X L').2.2.2.2.2.1 g d (hAdmissible L' 2 h1 (hc2 ▸ h2)) hg hd
  have hInv : ∀ (L' : ℕ) (g : 𝒢.K), L ≤ L' → L' + 1 ≤ L + c6 → 𝒢.weightedSimplex X L' g →
      𝒢.weightedSimplex X (L' + 1) g⁻¹ :=
    fun L' g h1 h2 hg => ((hWeight F 𝒢 a' X L').2.2.2.2.1 g (hAdmissible L' 0 h1 (by simpa [endpointCutWeight] using h2))
      hg).2
  have hMul : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.weightedSimplex X L' g → 𝒢.weightedSimplex X L' g' →
      𝒢.weightedSimplex X (L' + c1) (g * g') :=
    fun L' _ _ h hg hg' => hc1 ▸ weightedSimplex_mul 𝒢 (hWeight F 𝒢 a' X L').2.2.2.1 hSLeA haPos h hX hg hg'
  have hSub : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.weightedSimplex X L' g → 𝒢.weightedSimplex X L' g' →
      𝒢.weightedSimplex X (L' + c1) (g - g') :=
    fun L' _ _ h hg hg' => hc1 ▸ weighted_sub 𝒢 (hWeight F 𝒢 a' X L').2.2.2.1 hSLeA haPos h hX hg hg'
  have hfA : ∀ m, f m ∈ 𝒢.z.A ∧ 𝒢.z.val (f m) ≠ 0 := fun m => ⟨(hfU.2 m).1.1, (hfU.2 m).2⟩
  have hXiMem : ∀ l, ξ l ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l) ≠ 0 := fun l => ⟨(hMemPreimage.2 l).1.1, (hMemPreimage.2 l).2⟩
  have hXiNe : ∀ l, ξ l ≠ 0 := fun l h => (hXiMem l).2 (by rw [h]; exact val_zero2 _)
  have hfR : ∀ m, 𝒢.weightedSimplex X L0 (f m) := fun m => hSimplexMono (by omega) ((hfU.2 m).1)
  have hXiSimplex : ∀ l, 𝒢.weightedSimplex X L0 (ξ l) := fun l => hSimplexMono (by omega) (hMemPreimage.2 l).1
  have hUfSimplex : ∀ b m, 𝒢.weightedSimplex X L1 (u b (f m)) := fun b m =>
    hL1 ▸ hD L0 _ _ (by omega) (by omega) (hfR m) fun i => hSimplexMono (by omega) (huF.2 b i)
  have hVXiSimplex : ∀ i l, 𝒢.weightedSimplex X L1 (v i (ξ l)) := fun i l =>
    hL1 ▸ hD L0 _ _ (by omega) (by omega) (hXiSimplex l) fun k => hSimplexMono (by omega) (hBoundary.2 i k)
  obtain ⟨If, hIf, hIfSpec⟩ := hEquivExt F (Fin N) β w (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix u f) (fun m => (hfA m).2)
    hfind
  have hSimplexBound2 := linear_independent_rows_of_log_det_ne_zero 𝒢 hHoms (hAdmissible L1 2 (by omega) (by rw [← hc2]; omega))
    hCardLe v ξ I hVXiSimplex hJac
  obtain ⟨xiIndices, hIXiInj, hIXiSpec⟩ := hEquivExt F ι (Fin r) w (𝒢.z.val ∘ ξ) (𝒢.derivationEvalMatrix v ξ) (fun l => (hXiMem l).2)
    hSimplexBound2
  have hWronskU := wronskian_ne_zero_of_specialized_det 𝒢 u f If hfA (fun b m => (hUfSimplex b m).1) hIf
  have hWronskXi := wronskian_ne_zero_of_specialized_det 𝒢 v ξ xiIndices hXiMem (fun i l => (hVXiSimplex i l).1) hIXiInj
  obtain ⟨dualMatU, hDualU⟩ := hDual F 𝒢 a' X (L + endpointCutWeight a' 1) β (f ∘ If) u
    (hAdmissible _ 3 (by omega) (by rw [← hc1, ← hc3]; omega)) ⟨hCardBetaLe, fun b => hfU.2 (If b)⟩
    (𝒢.boundary_mono hX1 le_rfl (by omega) huF) hWronskU
  obtain ⟨rowInvLift, hRowInvMap, -, hDualSpec, -, -⟩ := hDualU
  obtain ⟨dualMatXi, hDualXi⟩ := hDual F 𝒢 a' X L (Fin r) (ξ ∘ xiIndices) v (hAdmissible L 3 le_rfl (by rw [← hc3]; omega))
    ⟨by simpa using hrLe, fun k => hMemPreimage.2 (xiIndices k)⟩ hBoundary hWronskXi
  obtain ⟨xiInvLift, hXiInvMap, -, hXiFixed, hXiInvSpec, -⟩ := hDualXi
  rw [← hc1, ← hc3] at rowInvLift hDualSpec
  rw [← hc3] at xiInvLift hXiFixed
  set logDerivU := ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix u f) If with hMAux3
  set logDerivXi := ratioMinorMatrix (𝒢.z.val ∘ ξ) (𝒢.derivationEvalMatrix v ξ) xiIndices with hMove
  have hMapRowInv : dualMatU.map 𝒢.z.val = logDerivU⁻¹ := hRowInvMap
  have hMapXiInv : dualMatXi.map 𝒢.z.val = logDerivXi⁻¹ := hXiInvMap
  set u' : β → Derivation ℚ 𝒢.K 𝒢.K := fun b => ∑ b', dualMatU b b' • u b' with hu'
  set dualDerivs : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun k => ∑ i, dualMatXi k i • v i with hVecMulZero
  set W : Fin r → ι → 𝒢.K := fun k l => dualDerivs k (ξ l) / ξ l with hCast2
  set h : β → ι → 𝒢.K := fun b l =>
    u' b (ξ l) / ξ l - ∑ k, u' b (ξ (xiIndices k)) / ξ (xiIndices k) * W k l with hDef2
  have hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (xiIndices k)) / ξ (xiIndices k) * W k l :=
    fun i l => logDeriv_expand_in_dual_basis v dualMatXi ξ xiIndices hXiNe hXiInvSpec i l
  have hUPrimeFSimplex : ∀ b m, 𝒢.weightedSimplex X L1 (u' b (f m)) := fun b m =>
    hL1 ▸ hD L0 _ _ (by omega) (by omega) (hfR m) fun i => hL0 ▸ hDualSpec.2 b i
  have hUPrimeXiSimplex : ∀ b l, 𝒢.weightedSimplex X L1 (u' b (ξ l)) := fun b l =>
    hL1 ▸ hD L0 _ _ (by omega) (by omega) (hXiSimplex l) fun i => hL0 ▸ hDualSpec.2 b i
  have hWXiSimplex : ∀ k l, 𝒢.weightedSimplex X L1 (dualDerivs k (ξ l)) := fun k l =>
    hL1 ▸ hD L0 _ _ (by omega) (by omega) (hXiSimplex l) fun i => hSimplexMono (by omega) (hXiFixed.2 k i)
  have hfI : ∀ m, 𝒢.weightedSimplex X L1 (f m)⁻¹ := fun m =>
    hSimplexMono (by omega) (hInv L0 _ (by omega) (by omega) (hfR m))
  have hXiInvSimplex : ∀ l, 𝒢.weightedSimplex X L1 (ξ l)⁻¹ := fun l =>
    hSimplexMono (by omega) (hInv L0 _ (by omega) (by omega) (hXiSimplex l))
  have hQuotU : ∀ b m, 𝒢.weightedSimplex X L2 (u' b (f m) / f m) := fun b m => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hUPrimeFSimplex b m) (hfI m)
  have hQuotXi : ∀ b l, 𝒢.weightedSimplex X L2 (u' b (ξ l) / ξ l) := fun b l => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hUPrimeXiSimplex b l) (hXiInvSimplex l)
  have hWSimplex : ∀ k l, 𝒢.weightedSimplex X L2 (W k l) := fun k l => by
    simp only [hCast2]; rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hWXiSimplex k l) (hXiInvSimplex l)
  have hHSimplex : ∀ b l, 𝒢.weightedSimplex X LTop (h b l) := fun b l => by
    have h1 : ∀ k, 𝒢.weightedSimplex X L3 (u' b (ξ (xiIndices k)) / ξ (xiIndices k) * W k l) := fun k => by
      rw [hL3]; exact hMul L2 (by omega) (hQuotXi b (xiIndices k)) (hWSimplex k l)
    have h2 := weighted_simplex_sum_of_aeval_bound 𝒢 (fun L' => (hWeight F 𝒢 a' X L').2.2.2.1) hSLeA haPos hX
      (fun k => u' b (ξ (xiIndices k)) / ξ (xiIndices k) * W k l) Finset.univ L3 (by omega)
      fun k _ => h1 k
    rw [Finset.card_univ, Fintype.card_fin, ← hR1] at h2
    have h3 := hSub (L3 + R1) (by omega) (hSimplexMono (by omega) (hQuotXi b l)) h2
    exact hSimplexMono (by omega) h3
  have huMem : ∀ b m, u b (f m) ∈ 𝒢.z.A := fun b m => (hUfSimplex b m).1
  have huXiMem : ∀ b l, u b (ξ l) ∈ 𝒢.z.A := fun b l =>
    (hL1 ▸ hD L0 _ _ (by omega) (by omega) (hXiSimplex l) fun i => hSimplexMono (by omega) (huF.2 b i)).1
  have hvXiMem : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l => (hVXiSimplex i l).1
  have hrf : 𝒢.derivationEvalMatrix u' f = logDerivU⁻¹ * 𝒢.derivationEvalMatrix u f := by
    rw [← hMapRowInv]; exact 𝒢.derivMatrix_smul_sum dualMatU u f (fun b b' => (rowInvLift b b').1) huMem
  have hUPrimeXiEq : 𝒢.derivationEvalMatrix u' ξ = logDerivU⁻¹ * 𝒢.derivationEvalMatrix u ξ := by
    rw [← hMapRowInv]; exact 𝒢.derivMatrix_smul_sum dualMatU u ξ (fun b b' => (rowInvLift b b').1) huXiMem
  have hrv : 𝒢.derivationEvalMatrix dualDerivs ξ = logDerivXi⁻¹ * 𝒢.derivationEvalMatrix v ξ := by
    rw [← hMapXiInv]; exact 𝒢.derivMatrix_smul_sum dualMatXi v ξ (fun k i => (xiInvLift k i).1) hvXiMem
  have hValQuotU : ∀ b m, 𝒢.z.val (u' b (f m) / f m) = (logDerivU⁻¹ * 𝒢.derivationEvalMatrix u f) b m / (𝒢.z.val ∘ f) m :=
    fun b m => by
      rw [(div_mem_and_val_div3 𝒢.z 𝒢.isLocal (hUPrimeFSimplex b m).1 (hfA m).1 (hfA m).2).2, ← hrf]; rfl
  have hqv : ∀ b l, 𝒢.z.val (u' b (ξ l) / ξ l) = (logDerivU⁻¹ * 𝒢.derivationEvalMatrix u ξ) b l / 𝒢.z.val (ξ l) :=
    fun b l => by
      rw [(div_mem_and_val_div3 𝒢.z 𝒢.isLocal (hUPrimeXiSimplex b l).1 (hXiMem l).1 (hXiMem l).2).2, ← hUPrimeXiEq]; rfl
  have hValW : ∀ k l, 𝒢.z.val (W k l) = (logDerivXi⁻¹ * 𝒢.derivationEvalMatrix v ξ) k l / (𝒢.z.val ∘ ξ) l := fun k l => by
    simp only [hCast2]
    rw [(div_mem_and_val_div3 𝒢.z 𝒢.isLocal (hWXiSimplex k l).1 (hXiMem l).1 (hXiMem l).2).2, ← hrv]; rfl
  have hValH : ∀ b l, 𝒢.z.val (h b l) = (logDerivU⁻¹ * 𝒢.derivationEvalMatrix u ξ) b l / 𝒢.z.val (ξ l) -
      ∑ k, (logDerivU⁻¹ * 𝒢.derivationEvalMatrix u ξ) b (xiIndices k) / 𝒢.z.val (ξ (xiIndices k)) *
        ((logDerivXi⁻¹ * 𝒢.derivationEvalMatrix v ξ) k l / 𝒢.z.val (ξ l)) := fun b l => by
    have hm : ∀ k, u' b (ξ (xiIndices k)) / ξ (xiIndices k) * W k l ∈ 𝒢.z.A := fun k =>
      𝒢.z.A.mul_mem (hQuotXi b (xiIndices k)).1 (hWSimplex k l).1
    simp only [hDef2]
    rw [val_sub12 𝒢.z (hQuotXi b l).1 (sum_mem_and_val_sum5 𝒢.z _ _ fun k _ => hm k).1,
      (sum_mem_and_val_sum5 𝒢.z _ _ fun k _ => hm k).2, hqv]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mem_and_val_mul 𝒢.z (hQuotXi b (xiIndices k)).1 (hWSimplex k l).1, hqv, hValW]
    rfl
  set C' : Fin r → F := -((fun k => ((Rat.cast ∘ C) ᵥ* 𝒢.derivationEvalMatrix u ξ) (xiIndices k) / 𝒢.z.val (ξ (xiIndices k))) ᵥ*
    logDerivXi⁻¹) with hC'
  have hBSum : ∀ l, B C' l = ∑ b, A (If b) * 𝒢.z.val (h b l) := fun l => by
    have e := logDeriv_elimination_identity (𝒢.z.val ∘ f) (𝒢.z.val ∘ ξ) (𝒢.derivationEvalMatrix u f) (𝒢.derivationEvalMatrix u ξ) (𝒢.derivationEvalMatrix v ξ) If
      xiIndices hIf (Rat.cast ∘ C) l
    simp only [Function.comp_apply] at e
    simp only [B, A, hValH]
    rw [← hMove] at e
    rw [← hMAux3] at e
    exact e
  have hgb : ∀ b m, w (𝒢.z.val (u' b (f m) / f m)) ≤ 1 := fun b m => by rw [hValQuotU]; exact hIfSpec b m
  have hWValLe : ∀ k l, w (𝒢.z.val (W k l)) ≤ 1 := fun k l => by rw [hValW]; exact hIXiSpec k l
  have hValuationSubrings : ∀ O : ValuationSubring (AlgebraicClosure 𝒢.K),
      (∀ q : ℚ, (q : AlgebraicClosure 𝒢.K) ∈ O) →
      ∀ j : ℕ, 0 < j → j ≤ elimSizeBound r a → O.valuation (j : AlgebraicClosure 𝒢.K) = 1 :=
    fun O hQ j hj _ => by
      have h1 : (j : AlgebraicClosure 𝒢.K) ∈ O := by simp
      have h2 : (j : AlgebraicClosure 𝒢.K)⁻¹ ∈ O := by simpa using hQ (j : ℚ)⁻¹
      have hj0 : (j : AlgebraicClosure 𝒢.K) ≠ 0 := by exact_mod_cast hj.ne'
      have hv1 := (O.valuation_le_one_iff _).mpr h1
      have h2' := (O.valuation_le_one_iff _).mpr h2
      refine le_antisymm hv1 (not_lt.mp fun hlt => ?_)
      have := mul_lt_one_of_lt_of_le hlt h2'
      rw [← map_mul, mul_inv_cancel₀ hj0, map_one] at this
      exact lt_irrefl _ this
  refine ⟨fun d hd hA => ⟨C', fun l => ?_⟩, fun q hq hnq hna hwq hA => ⟨C', fun l => ?_⟩⟩
  ·
    have hbound : ∀ b, w (𝒢.z.val (h b l)) ≤ (X : ℝ) ^ ((d + 1) * size (LTop + endpointCutWeight a' 4)) := by
      intro b
      set y' : Fin N ⊕ (Fin r × ι) → 𝒢.K :=
        Sum.elim (fun m => u' b (f m) / f m) (fun p => W p.1 p.2) with hy'
      have hint : IsIntegral (Algebra.adjoin ℚ (Set.range y')) (h b l) :=
        isIntegral_of_mem_all_valuationSubrings y' (h b l) fun O hQ hO =>
          logDeriv_residual_mem_valuationSubring 𝒢 hRelated3 hXiNe hCMul (u' b) xiIndices W hW O (hValuationSubrings O hQ)
            (fun m => hO (Sum.inl m)) (fun k l' => hO (Sum.inr (k, l'))) l
      have hμ : card (Fin N ⊕ (Fin r × ι)) ≤ a' := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact add_mul_le_of_towerSize_sq_le (by simpa using hfU.1) hMemPreimage.1 (by omega) hb2
      refine hIB F 𝒢 a' X LTop d _ y' (h b l) w hSLeA (by omega) hX hμ ?_ (hHSimplex b l) hint hd ?_
      · rintro (m | ⟨k, l'⟩)
        · exact hSimplexMono (by omega) (hQuotU b m)
        · exact hSimplexMono (by omega) (hWSimplex k l')
      · rintro (m | ⟨k, l'⟩)
        · exact hgb b m
        · exact hWValLe k l'
    have hS : card β * X ^ ((d + 1) * size (LTop + endpointCutWeight a' 4)) ≤
        (X ^ size (L + endpointCutWeight a' 6)) ^ (d + 1) := by
      set S := size (LTop + endpointCutWeight a' 4)
      have h1 : card β ≤ X ^ S := le_pow_size_of_le hX (by rw [← hc4]; omega)
      have h2 : 2 * S ≤ size (L + endpointCutWeight a' 6) :=
        (two_mul_size_le_size_succ _).trans (size_mono10 (by rw [← hc4, ← hc6]; omega))
      calc card β * X ^ ((d + 1) * S) ≤ X ^ S * X ^ ((d + 1) * S) := Nat.mul_le_mul_right _ h1
        _ = X ^ (S + (d + 1) * S) := (pow_add _ _ _).symm
        _ ≤ X ^ ((d + 1) * size (L + endpointCutWeight a' 6)) := Nat.pow_le_pow_right (by omega) (by
          have e0 : S ≤ (d + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos d)
          have e1 : (d + 1) * (2 * S) = (d + 1) * S + (d + 1) * S := by ring
          have e2 : (d + 1) * (2 * S) ≤ (d + 1) * size (L + endpointCutWeight a' 6) := Nat.mul_le_mul_left _ h2
          omega)
        _ = (X ^ size (L + endpointCutWeight a' 6)) ^ (d + 1) := by rw [← pow_mul, mul_comm]
    rw [hBSum]
    calc w (∑ b, A (If b) * 𝒢.z.val (h b l)) ≤ ∑ b, w (A (If b) * 𝒢.z.val (h b l)) :=
          AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _b : β, (X : ℝ) ^ ((d + 1) * size (LTop + endpointCutWeight a' 4)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [map_mul]
          exact (mul_le_of_le_one_left (w.nonneg _) (hA (If b))).trans (hbound b)
      _ = (card β : ℝ) * (X : ℝ) ^ ((d + 1) * size (LTop + endpointCutWeight a' 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast hS
  ·
    obtain ⟨O, 𝒲, -, hO⟩ := hPBound 𝒢.K F 𝒢.z (elimSizeBound r a) q 0 w 𝒢.isLocal hq (by omega) hna hwq
      (by simp)
    have hValIff : ∀ g ∈ 𝒢.z.A, (w (𝒢.z.val g) ≤ 1 ↔ algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g ∈ O) :=
      fun g hg => (hO g hg).1
    have hHValLe : ∀ b, w (𝒢.z.val (h b l)) ≤ 1 := fun b =>
      (hValIff _ (hHSimplex b l).1).mpr (logDeriv_residual_mem_valuationSubring 𝒢 hRelated3 hXiNe hCMul (u' b) xiIndices W hW O 𝒲.nat
        (fun m => (hValIff _ (hQuotU b m).1).mp (hgb b m)) (fun k l' => (hValIff _ (hWSimplex k l').1).mp (hWValLe k l'))
        l)
    rw [hBSum]
    refine nonarch_sum_le_one2 w hna _ _ fun b _ => ?_
    rw [map_mul]
    exact (mul_le_mul (hA (If b)) (hHValLe b) (w.nonneg _) zero_le_one).trans (one_mul 1).le

end ArithmeticCore.V.AtlasAssembly
