module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer.Involutions

@[expose] public section

namespace AbcFoundations.Diagonal.Transfer
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace Cy
variable (C : Cy π)
def mate (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev Rep := {p : J × Bool // ¬ C.ro p.2 p.1}
lemma mate_eq (p : J × Bool) : C.mate p = p ↔ C.σ p.2 p.1 = p.1 := by simp [mate, Prod.ext_iff]
lemma mate_mate (p : J × Bool) : C.mate (C.mate p) = p := by simp [mate, C.inv]
lemma pairing (p : J × Bool) : C.mate (C.mate p) = p ∧ (C.mate p = p → ¬ C.ro p.2 p.1) ∧
    (C.mate p ≠ p → (¬ C.ro (C.mate p).2 (C.mate p).1 ↔ ¬ ¬ C.ro p.2 p.1)) :=
  ⟨C.mate_mate p, fun h t => C.involution_ne_of_ro t ((C.mate_eq p).1 h), fun h => not_congr (C.ro_involution_iff_not_ro (mt (C.mate_eq p).2 h))⟩
def rep (p : J × Bool) : C.Rep :=
  if h : C.ro p.2 p.1 then ⟨C.mate p, fun t => (C.ro_involution_iff_not_ro (C.involution_ne_of_ro h)).1 t h⟩ else ⟨p, h⟩
lemma rep_val (r : C.Rep) : C.rep r.1 = r := dif_neg r.2
lemma rep_mate (p : J × Bool) : C.rep (C.mate p) = C.rep p := by
  have := C.pairing p
  unfold rep
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind
lemma rep_cases (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.mate p := by
  unfold rep; split_ifs <;> simp

lemma sum_sym {V : Type} [Fintype V] (G : (J × Bool → V) → WeightRing) :
    ∑ m : J × Bool → V, ind (∀ p, m p = m (C.mate p)) * G m = ∑ μ : C.Rep → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun (μ : C.Rep → V) p => μ (C.rep p)) (fun μ μ' e => funext fun r => ?_) _ _
    (fun m n => ?_) fun μ => ?_).symm
  · simpa [C.rep_val] using congrFun e r
  · refine mul_eq_zero_of_left (ind_neg fun e => n ⟨fun r => m r, funext fun p => ?_⟩) _
    rcases C.rep_cases p with t | t <;> simp only [t, ← e]
  · rw [ind_pos fun p => by simp only [C.rep_mate], one_mul]
end Cy

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (SwapAuxiliaryIndex R w ⊕ Bool × L → F) → WeightRing) (c : J → Option (Bool × Fin τ) → F)

def net (x : J × Bool × L → F) (y : (J × NodeSlot R) × SlotBitIndex R τ w → F) : WeightRing :=
  ∏ j, TransferNode e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def io (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def Cy.sl (C : Cy π) (m : J × Bool → SwapAuxiliaryIndex R w → F) : (J × NodeSlot R) × SlotBitIndex R τ w → F :=
  slots e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def Cy.pt (C : Cy π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : SwapAuxiliaryIndex R w → F) : WeightRing :=
  if C.mate r = r then ind (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.mate r) r)))

def OnMask : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma mask_eq_zero_of_stage_ne_zero (h2 : OnMask A) {g g' m x} (h : swapStageWeight A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  rw [swapStageWeight, ← Sum.elim_comp_inl_inr m] at h
  have t : m (.inl j) = 0 := (f01 _).resolve_right t
  split_ifs at h
  exacts [h2 _ _ _ _ h j i t, h2 _ _ _ _ h j i t, congrFun (ind_ne h).1 (.inr (j, i))]

lemma isValidTransferNode_iff (hk : card J ≤ 2 ^ k) (h : EncodesPermutation c π) (C : Cy π) (y : (J × NodeSlot R) × SlotBitIndex R τ w → F)
    (m : J → Bool × SwapAuxiliaryIndex R w → F) : (∀ j, IsValidTransferNode e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = slots e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun n => funext fun p => (n p.1.1).1 (p.1.2, p.2), fun e j => ⟨fun p => congrFun e _, ?_, fun t p => ?_⟩⟩
  · simpa [funext (C.lb_u hk _ _)] using (C.lab C.a).2 rfl (π⁻¹ j)
  · simp [Cy.u, (Equiv.symm_apply_eq π).2 (h.idle j t).symm]

theorem key (hk : card J ≤ 2 ^ k) (h2 : OnMask A) (h : EncodesPermutation c π) (C : Cy π) (x y) :
    net e₁ e₂ e₃ A c x y * PairCheckIndicator y = ∑ v, ∑ m : J × Bool → SwapAuxiliaryIndex R w → F, ind (∀ p, m p = m (C.mate p)) *
      (ind (y = C.sl e₁ e₂ e₃ c m) *
        ∏ p, swapStageWeight A (ind (C.ro p.2 p.1)) (ind (C.ro p.2 (C.σ p.2 p.1))) (m p) (io x v p)) := by
  simp only [net, TransferNode, ← sum_pi_prod, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_curry]
  swap
  · intro u hu
    refine sum_eq_zero fun v _ => sum_eq_zero fun m _ => by_contra fun n => hu ?_
    simp only [mul_eq_zero, not_or, node, prod_mul_distrib, prod_ind] at n
    have ok := ind_ne n.1.1
    obtain rfl : y = slots e₁ e₂ e₃ c u m := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact labels_forced e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2) n.2
  refine sum_congr rfl fun v _ => (sum_cells _).trans (sum_congr rfl fun m _ => ?_)
  simp only [node, prod_mul_distrib, prod_ind, Sum.elim_inl, Sum.elim_inr, isValidTransferNode_iff e₁ e₂ e₃ hk h C, C.cb_u_eq_ind_ro hk,
    Fintype.prod_prod_type, Bool.cond_true, Bool.cond_false]
  rw [mul_comm]
  change PairCheckIndicator y * (ind (y = C.sl e₁ e₂ e₃ c m) * ∏ j, ∏ s, swapStageWeight A _ _ (m (j, s)) (io x v (j, s))) = _
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain rfl := ind_ne (left_ne_zero_of_mul z)
  refine (pairCheckIndicator_slots e₁ e₂ e₃ hk h C _ fun s y j i t => mask_eq_zero_of_stage_ne_zero h2 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1
    (right_ne_zero_of_mul z) y (mem_univ _)) s (mem_univ _)) j i t).trans (ind_congr ?_)
  exact ⟨fun H p => funext (H p.2 p.1), fun H s y => congrFun (H (y, s))⟩

lemma prod_stage_eq_prod_pairs (C : Cy π) (μ : C.Rep → SwapAuxiliaryIndex R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, swapStageWeight A (ind (C.ro p.2 p.1)) (ind (C.ro p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.Rep, C.pt A X r (μ r) := by
  rw [prod_pair C.pairing]
  refine prod_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_mate, C.rep_val, Cy.pt]
  by_cases n : C.mate r = r
  · simp [swapStageWeight, n, (C.mate_eq _).1 n, r.2, funext_iff (α := L)]
  · have := (C.ro_involution_iff_not_ro (mt (C.mate_eq _).2 n)).2 r.2
    simp only [n, ite_false, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
    simp [swapStageWeight, Cy.mate, r.2, this, mul_comm]

theorem key_sum (hk : card J ≤ 2 ^ k) (h2 : OnMask A) (h : EncodesPermutation c π) (C : Cy π) (x)
    (G : ((J × NodeSlot R) × SlotBitIndex R τ w → F) → WeightRing) : ∑ y, G y * (net e₁ e₂ e₃ A c x y * PairCheckIndicator y) =
      ∑ v, ∑ μ : C.Rep → SwapAuxiliaryIndex R w → F, G (C.sl e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.Rep, C.pt A (io x v) r (μ r) := by
  simp only [key e₁ e₂ e₃ hk h2 h C, C.sum_sym, prod_stage_eq_prod_pairs, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun μ _ => ?_))
  simp only [mul_left_comm (G _), sum_ind']

lemma key_supp (hk : card J ≤ 2 ^ k) (h2 : OnMask A) (h : EncodesPermutation c π) (C : Cy π) {x y}
    (n : net e₁ e₂ e₃ A c x y * PairCheckIndicator y ≠ 0) :
    ∃ m : J × Bool → SwapAuxiliaryIndex R w → F, (∀ p, m p = m (C.mate p)) ∧ y = C.sl e₁ e₂ e₃ c m := by
  rw [key e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, ind_ne (left_ne_zero_of_mul n), ind_ne (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma two_rounds (C : Cy π) (x : J × Bool × L → F) :
    (ind (∀ y i, x (y, false, i) = x (π y, true, i)) : WeightRing) =
      ∑ v, ind (∀ p i, io x v p (false, i) = io x v (C.mate p) (true, i)) := by
  simp only [Prod.forall, Bool.forall_bool, forall_and, io, Cy.mate, ← C.comp, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false]
  exact (sum_ind_uniq (fun v h y i => (h.1 y i).trans (h.2 _ i)) fun h => ⟨fun p => x (C.σ false p.1, false, p.2),
    ⟨fun y i => by simp [C.inv], fun y i => by simpa [C.inv] using h (C.σ false y) i⟩, fun v h =>
    funext fun p => by simpa [C.inv] using (h.1 (C.σ false p.1) p.2).symm⟩).symm

end
end AbcFoundations.Diagonal.Transfer
