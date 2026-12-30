module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Balancing.WindowAssignment

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem balance {𝓛 : CellLayout} {P : SplittingParameters} {k nR nT G q₀ u x : ℕ} {cap : Bool → ℕ} {E : (𝓛.WindowVariable → F) → WeightRing}
    {f : (Bits 𝓛.T → 𝓛.CopyInputBit → F) → WeightRing} (h : Splits P k P.σ nR nT G q₀ u cap E
      fun w : 𝓛.CopyInputBit × Bits 𝓛.T' → BitWord (𝓛.l + 1) => f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : cap false ≤ card 𝓛.WindowIndex₃) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T) (h3 : nT ≤ G * (𝓛.Rt * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.Sl ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.Rt + 𝓛.qa + (𝓛.H + 1) * (𝓛.π + card 𝓛.Wc * (u + card 𝓛.Ls + card 𝓛.Sl) + 1)) *
      (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (h8 : x ≤ 2 ^ 𝓛.T) :
    ∃ Pr : Prog 𝓛 x, ∀ L : (Bits 𝓛.T → 𝓛.CopyInputBit → F) → WeightRing, (∀ y, VariablesInRange 0 P.i₀ (L y)) → ∑ y, nrm P.Fr.D (L y) ≤ 2 ^ P.c →
      Cong (2 * k / 2 ^ P.Fr.s) (kept P.Fr.H P.i₀ (∑ y, L y * f y))
        (kept P.Fr.H (P.i₀ + k) (∑ y, L y * ∑ κ, ind (Pr.good κ) * (Pr.plan κ).val E (𝓛.gatheredWords y))) := by
  obtain ⟨R, Tg, _, _, lab, V, hRef, hR, hTg, hS⟩ := h
  generalize hA : 𝓛.k₀ + k + 𝓛.Rt + 𝓛.qa +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.Wc * (u + card 𝓛.Ls + card 𝓛.Sl) + 1) = A at h7
  generalize hq : q₀ + 10 * 𝓛.T = q at h7
  obtain ⟨hA1, hV, hu⟩ := WindowBalancing.volume hA
  obtain ⟨hNq, hN, hq2, hk⟩ := WindowBalancing.addresses hA1 (by omega) (h7.trans h8)
  have hx : A * 2 ^ 𝓛.T * q ^ 1030 ≤ x * 2 ^ 𝓛.T := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ h7
  clear h7 hA
  obtain ⟨cw, c0, c1⟩ := WindowBalancing.tagCode (Tg := Tg) (Tw := Fin (2 * 𝓛.T)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨ls, tg, hF, hc, hw⟩ := hS false 𝓛.WindowIndex₃ _ _ (WindowBalancing.wordCode (WindowBalancing.gatherEquiv 𝓛)) cw (A * 2 ^ 𝓛.T) q (2 * 𝓛.T + 1)
    (WindowBalancing.wordCode_none _) c0 h1 hu (by simp; omega) (by rw [pow_succ]; omega) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ Bits 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hR.trans h2)
  let Gd := fun κ : Bits 𝓛.T × Fin 𝓛.k₀ → F =>
    (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ Splitting.Good P.σ lab fun r => κ (e r)
  obtain ⟨plan, p1, p2⟩ := WindowBalancing.exists_admissible_plans_of_good_indices (Gd := Gd) (v := fun κ => V fun r => κ (e r)) (q := q) c0 c1 (hF.computedFunction_rename e)
    (fun κ g => hw _ (.inr g.2)) (fun κ g => Nat.le_of_mul_le_mul_left ((hc _ g.2).trans h3) hG) hV hNq
    (by rw [Fintype.card_fin]; omega) h4
  have cK : card (Bits 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  have p3 := p2.gate (Fn.good e (w := 2 * 𝓛.T + 1) P.σ hRef.1 (by rw [cK, pow_succ]; omega))
  refine ⟨⟨fun κ => Gd fun p => κ p.1 p.2, fun κ => plan fun p => κ p.1 p.2, fun κ g => (p1 _ g).1,
    p3.le ?_ fun _ => rfl⟩, fun L l1 l2 => ?_⟩
  · refine (WindowBalancing.final_size (by omega) (by omega) ?_ (hV.outputs (by omega))).trans hx
    rw [cK, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show _ ≤ 3 * (A * 2 ^ 𝓛.T) by omega)
      (show _ ≤ q by omega))).trans_eq (by ring)
  · convert WindowBalancing.refinement_one_cover hRef hQ e L l1 l2 using 4 with y
    refine (Fintype.sum_equiv (Equiv.curry _ _ F) _ _ fun κ => ?_).symm
    change _ = ind (Gd κ) * (plan κ).val E _
    by_cases g : Gd κ
    · rw [(p1 κ g).2]
    · rw [ind_neg g, zero_mul, zero_mul]

end
end AbcFoundations.Diagonal
