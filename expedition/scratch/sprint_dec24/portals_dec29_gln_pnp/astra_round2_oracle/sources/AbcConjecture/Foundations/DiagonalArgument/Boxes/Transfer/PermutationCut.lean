module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer.PermutationExpansion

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
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : UseSizes}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (SwapAuxiliaryIndex (Bool ⊕ R) w ⊕ Bool × L → F) → WeightRing} {c : J → Option (Bool × Fin τ) → F}

def Cy.ActiveBitsMatch (C : Cy π) (α : J × NodeSlot (Bool ⊕ R) → F) (r : J × Bool) (μ : SwapAuxiliaryIndex (Bool ⊕ R) w → F) : Prop :=
  ∀ o : Option (Bool ⊕ R), ind (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def Cy.ptA (C : Cy π) (A : Bool → (SwapAuxiliaryIndex (Bool ⊕ R) w ⊕ Bool × L → F) → WeightRing) (α : J × NodeSlot (Bool ⊕ R) → F)
    (X : J × Bool → Bool × L → F) (r : J × Bool) : WeightRing :=
  ∑ μ, (ind (C.ActiveBitsMatch α r μ) * if C.mate r = r then 1 else ind (C.ActiveBitsMatch α (C.mate r) μ)) * C.pt A X r μ
def cost (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × NodeSlot (Bool ⊕ R) → F) (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) - wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma key_act (hk : card J ≤ 2 ^ k) (h2 : OnMask A) (h : EncodesPermutation c π) (C : Cy π) (α : J × NodeSlot (Bool ⊕ R) → F) (x) :
    ∑ y, ind (∀ j, y (j, .inl (.inl true)) = α j) * (net e₁ e₂ e₃ A c x y * PairCheckIndicator y) =
      ind (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.Rep, C.ptA A α (io x v) r := by
  rw [key_sum e₁ e₂ e₃ hk h2 h C, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [Cy.ptA, ← sum_pi_prod, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [prod_mul_distrib, ← mul_assoc]
  congr 1
  have split : (∀ j, C.sl e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) ↔
      (∀ j b, c j none = α (j, .inl b)) ∧ ∀ p, C.ActiveBitsMatch α p (μ (C.rep p)) := by
    simp only [Prod.forall, Sum.forall, forall_and, Cy.sl, slots_label_apply, slots_act e₁ e₂ e₃ hk, Cy.ActiveBitsMatch]
  rw [ind_congr split, ind_and, ← prod_ind fun p => C.ActiveBitsMatch α p (μ (C.rep p)), prod_pair C.pairing]
  exact congrArg _ (prod_congr (by ext; simp) fun r _ => by rw [C.rep_mate, C.rep_val]; congr)

lemma act_of_ne (h : EncodesPermutation c π) (C : Cy π) {r : J × Bool} (n : C.mate r ≠ r) (b : Bool) :
    c (cond b (C.mate r) r).1 none = 1 := by
  refine by_contra fun t => n ((C.mate_eq r).2 ?_)
  cases b
  exacts [C.fix _ _ (h.idle _ t), (C.fix r.2 _ (h.idle _ t)).symm.trans (C.inv ..)]

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × NodeSlot (Bool ⊕ R) → F} {r : J × Bool}

lemma cut_local (C : Cy π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t) (h1 : ∀ q, sd (vr (C.mate r) q) = t) :
    Cut sd 0 fun z => C.ptA A α (fun p q => z (vr p q)) r := by
  refine .loc t fun z z' e => ?_
  have : ∀ b q, z (vr (cond b (C.mate r) r) q) = z' (vr (cond b (C.mate r) r) q) := by
    rintro (_ | _) q; exacts [e _ (h0 q), e _ (h1 q)]
  simp only [Cy.ptA, Cy.pt, this, fun q => e _ (h0 q)]

lemma cut_fixed_stage_wires (γ0 : 0 ≤ γ) (C : Cy π) (n : C.mate r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    Cut sd (cost c (card L) w γ α r) fun z => C.ptA A α (fun p q => z (vr p q)) r := by
  have n' := (C.mate_eq r).1 n
  by_cases t : ∀ o, 0 = α (r.1, .inr (r.2, o))
  swap
  · exact Cut.zero.congr fun z => by simp [Cy.ptA, Cy.ActiveBitsMatch, n', t]
  refine ((Cut.prod fun i => Cut.wire_cut_indicator_eq (vr r (false, i)) (vr r (true, i))).mono ?_).congr fun z => ?_
  · by_cases u : c r.1 none = 1 <;> simp [cost, h0, ← t, wt, u]
  · simp [Cy.ptA, Cy.ActiveBitsMatch, Cy.pt, n, n', ← t, ind_and, prod_ind]

lemma cut_swap (h : Host D i p γ A) (hc : EncodesPermutation c π) (C : Cy π) (n : C.mate r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.mate r) r) q) = q.1) :
    Cut sd (cost c (card L) w γ α r + cost c (card L) w γ α (C.mate r))
      fun z => C.ptA A α (fun p q => z (vr p q)) r := by
  have n0 : C.σ r.2 r.1 ≠ r.1 := mt (C.mate_eq r).2 n
  have n1 : C.σ (C.mate r).2 (C.mate r).1 ≠ (C.mate r).1 := mt (C.mate_eq _).2 (by rw [C.mate_mate]; exact n.symm)
  let a : Bool ⊕ R → F := fun j => α (r.1, .inr (r.2, some j))
  by_cases t : (∀ o : Option _, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
    ∀ o : Option _, α ((C.mate r).1, .inr ((C.mate r).2, o)) = o.elim 1 a
  swap
  · refine Cut.zero.congr fun z => sum_eq_zero fun μ _ => mul_eq_zero_of_left (by_contra fun e => t ?_) _
    rw [if_neg n, ind_mul] at e
    obtain ⟨a0, a1⟩ := ind_ne e
    simp only [Cy.ActiveBitsMatch, ind_pos n0, ind_pos n1, one_mul] at a0 a1
    simp only [a, ← a0, ← a1, Option.elim_some, implies_true, and_self]
  have am : ∀ μ : SwapAuxiliaryIndex (Bool ⊕ R) w → F, C.ActiveBitsMatch α r μ ∧ C.ActiveBitsMatch α (C.mate r) μ ↔ (fun j => μ (.inl j)) = a := fun μ => by
    simp only [Cy.ActiveBitsMatch, ind_pos n0, ind_pos n1, one_mul, t.1, t.2, and_self, Option.forall, Option.elim, true_and,
      funext_iff]
  refine (((h.cut a).cut_reindex (fun q => vr (cond q.1 (C.mate r) r) q.2) fun q => h0 _ _).mono (le_of_eq ?_)).congr
    fun z => ?_
  · have u0 := act_of_ne hc C n false
    have u1 := act_of_ne hc C n true
    have wo : wt (fun o : Option _ => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]; rfl
    simp only [Bool.cond_true, Bool.cond_false] at u0 u1
    simp only [cost, u0, u1, t.1, t.2, wo, ite_true, Option.elim_some, hv]
    push_cast; ring
  · simp only [Cy.ptA, Cy.pt, if_neg n, ind_mul, am, sum_sum_pi (U := Bool ⊕ R), Sum.elim_inl, ← mul_sum, sum_ind']
end

lemma cut_round (hk : card J ≤ 2 ^ k) (γ0 : 0 ≤ γ) (h : Host D i p γ A) (hc : EncodesPermutation c π) (C : Cy π)
    (α : J × NodeSlot (Bool ⊕ R) → F) (s : Bool) :
    Cut (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1) (∑ j, cost c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.Rep, C.ptA A α (io x v) r := by
  let sd := Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
    fun q : J × L => decide (c q.1 none = 1) && !s
  let vr := fun (p : J × Bool) (q : Bool × L) =>
    (if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) : J × Bool × L ⊕ J × L)
  let cs := fun p : J × Bool => if p.2 = s then cost c (card L) w γ α p else 0
  have side : ∀ p q, sd (vr p q) = (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, _ | _⟩ ⟨_ | _, i⟩ <;> cases s <;> simp [sd, vr]
  have each : ∀ r : C.Rep, Cut sd (cs r + if C.mate r = r then 0 else cs (C.mate r))
      fun z => C.ptA A α (fun p q => z (vr p q)) r := fun ⟨r, _⟩ => by
    have m2 : (C.mate r).2 = r.2 := rfl
    by_cases e : r.2 = s <;> by_cases n : C.mate r = r <;> simp only [cs, m2, e, n, ite_true, ite_false, add_zero]
    · exact cut_fixed_stage_wires γ0 C n fun q => by simp [side, e]
    · refine cut_swap h hc C n fun b q => ?_
      rw [side, act_of_ne hc C n b]; cases b <;> simp [m2, e]
    · exact cut_local C (t := decide (c r.1 none = 1) && r.2) (fun q => by simp [side, e]) fun q => by simp [side, e, n]
    · have u0 := act_of_ne hc C n false
      have u1 := act_of_ne hc C n true
      simp only [Bool.cond_true, Bool.cond_false] at u0 u1
      exact cut_local C (t := r.2) (fun q => by simp [side, e, u0]) fun q => by simp [side, e, u1, m2]
  refine ((Cut.sum _ (Cut.prod each)).mono (le_of_eq ?_)).congr fun x => ?_
  · have : ∑ p, cs p = ∑ j, cost c (card L) w γ α (j, s) := by simp [cs, Fintype.sum_prod_type]
    rw [← this, sum_pair C.pairing cs]
    exact sum_congr (by ext; simp) fun _ _ => by congr
  · simp only [vr, apply_ite (Sum.elim x _), Sum.elim_inl, Sum.elim_inr]
    rfl

theorem perm_cut (hk : card J ≤ 2 ^ k) (γ0 : 0 ≤ γ) (h : Host D i p γ A) (hc : EncodesPermutation c π)
    (α : J × NodeSlot (Bool ⊕ R) → F) :
    Cut (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, ind (∀ j, y (j, .inl (.inl true)) = α j) * (net e₁ e₂ e₃ A c x y * PairCheckIndicator y) := by
  obtain ⟨C⟩ := nonempty_cycleInvolutionData π
  by_cases q : ∀ j b, c j none = α (j, .inl b)
  swap
  · exact Cut.zero.congr fun x => by rw [key_act e₁ e₂ e₃ hk h.mask hc C, ind_neg q, zero_mul]
  have total : ∑ j, cost c (card L) w γ α (j, false) + ∑ j, cost c (card L) w γ α (j, true) =
      2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    simp only [cost, wt, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, ← q, Nat.cast_sum,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_bool, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, ← sum_div]
    ring
  have pos : 0 ≤ γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, ∑ j, cost c (card L) w γ α (j, s) ≤ wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
      γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    by_contra! H
    linarith [H false, H true]
  exact ((cut_round hk γ0 h hc C α s).mono hs).congr fun x => by
    rw [key_act e₁ e₂ e₃ hk h.mask hc C, ind_pos q, one_mul]

end
end AbcFoundations.Diagonal.Transfer
