module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.NamedTerms

@[expose] public section

namespace AbcFoundations.Diagonal.InstanceStep
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J Kt T T' : Type} [Fintype J] [Fintype Kt] [Fintype T] [Fintype T']
  {A : RemovalHostPair x w} (Lc : Trs J Kt T x w) (et : Kt ↪ T) (em : MaskIndex x ↪ Fin w) (e : (Option (AuxiliarySlotIndex x) ⊕ TransferKind₂ x) ⊕ T ↪ T')

def TrFlag : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ Kt) → F), IsValidPairControl (fun j k => c (j, k)) →
  ∀ z y, Lc κ (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * trN y b

lemma wt_half {c : J → Bool ⊕ Kt → F} {π : J → J} (h : Inv c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  have k' : ∀ a b : F, a ≠ b → a ≠ 1 → b = 1 := by decide
  have := card_filter_add_card_filter_not (s := univ.filter (b · = 1)) (c · (.inl false) = 1)
  have : #{j | b j = 1 ∧ ¬ c j (.inl false) = 1} ≤ #{j | b j = 1 ∧ c j (.inl false) = 1} := by
    refine card_le_card_of_injOn π (fun j o => ?_) fun i _ j _ o => by rw [← (h i).1, o, (h j).1]
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at o ⊢
    exact ⟨e j ▸ o.1, k' _ _ ((h j).2.2 (not_not.1 fun n => ne_one.2 (z j n) o.1)).1 o.2⟩
  simp only [wt, k, filter_filter] at *
  omega

variable {Lc} {c : J → Bool ⊕ Kt → F} {m : J → MaskIndex x → F} {Y : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F} {f₁ f₂ : Bool × InstanceFlagPlace J x → F}
lemma IsSurvivingTerm.remainder_count_le_card_add_weight (h : IsSurvivingTerm Lc c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  have a : ∑ j, hv (fun r => m j (.inl r)) ≤ 2 * ∑ b, wt fun j => f₁ (b, j) := by
    simp only [hv, h.one, weight_firstFlags, mul_sum]
    rw [wt_comm fun j b => m j (.inl (.inl b))]
    exact sum_le_sum fun b _ => wt_half (mate_inv c h.vd) (fun j o => congrFun ((h.ok j).1 o) _)
      fun j => congrFun (h.eq j) _
  rw [← wt_comm fun j r => m j (.inl r)]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (by simp) (Nat.mul_le_mul_left _ a)

lemma IsSurvivingTerm.flag_le (h5 : TrFlag Lc) (h : IsSurvivingTerm Lc c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤ 2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, h₀⟩ := h.tr
  simp only [h.two, weight_secondFlags, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun κ _ => le_trans (le_of_eq ?_) (sum_le_sum fun b _ =>
    h5 κ.2 _ (ck_mate_iff_of_mask (L := Unit) (mate_inv c h.vd) h.ok h.eq κ).1 _ _ (h₀ κ) b)
  simp only [wt_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  omega

lemma weight_active_newPairCheck (z : InstanceBitIndex J Kt T x w → F) : wt (fun j => rr et em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [wt_sum, wt_prod, wt_prod, Fintype.sum_option]
  rfl

lemma name_bound (h1 : Supp A) (h5 : TrFlag Lc) {N : ℕ} (hN : card J ≤ N) {z : InstanceBitIndex J Kt T x w → F}
    (h : LL A Lc z * PairCheckIndicator (rr et em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, gain x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => rr et em e z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
      ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) + wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := surviving_of_ne_zero Lc et em e h1 h
  have b1 := L.remainder_count_le_card_add_weight
  have b2 := L.flag_le h5
  have b3 := wt_le fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have b4 : ((x + 2) * (N * w / (2 * (x + 2))) : ℝ) = N * w / 2 := by field_simp
  rw [weight_active_newPairCheck, sum_add_distrib, ← Fintype.sum_prod_type' fun h κ =>
    gain x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true)))), b4, sum_add_distrib (M := ℕ)]
  simp only [gain, sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul, ← Nat.cast_sum, sum_const, card_univ,
    Fintype.card_bool, nsmul_eq_mul, Prod.mk.eta]
  generalize ∑ b, wt (fun j => z (.inl (.inr (.inr (b, j))))) = n₁ at *
  generalize ∑ b, wt (fun j => z (.inr (.inr (b, j)))) = n₂ at *
  rify at b1 b2 b3 hN
  push_cast
  have w0 : (0 : ℝ) ≤ w := w.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_right b1 w0, mul_le_mul_of_nonneg_right b3 w0, mul_le_mul_of_nonneg_right hN w0,
    mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ (x + 2) * w by positivity),
    (by positivity : (0 : ℝ) ≤ x * w * n₁), (by positivity : (0 : ℝ) ≤ w * n₁), (by positivity : (0 : ℝ) ≤ N * w)]

end
end AbcFoundations.Diagonal.InstanceStep
