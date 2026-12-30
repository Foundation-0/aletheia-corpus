module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Arithmetic

@[expose] public section

namespace AbcFoundations.Diagonal.SurvivingTermBatches
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

def thr (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def Cls (a κ n : ℕ) : Prop := thr a κ ≤ n ∧ n < thr a (κ + 1)

variable {a j k n κ w : ℕ}

lemma Cls.le (h : Cls a κ n) : n ≤ 2 ^ κ * a := Nat.le_of_lt_succ h.2

lemma cls_exists (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), Cls a κ n := by
  have ex : ∃ κ, n < thr a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec ex⟩
  show thr a (Nat.find ex) ≤ n
  rcases e : Nat.find ex with _ | κ
  · exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (by omega))

lemma threshold_lt_two_pow (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : thr a κ < 2 ^ (j + k + 1 + 1) := by
  rcases κ with _ | κ
  · exact Nat.two_pow_pos _
  · have h1 : 2 ^ κ * a ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) ha
    have h2 : 0 < 2 ^ j * 2 ^ k := by positivity
    show 2 ^ κ * a + 1 < _
    rw [pow_succ, pow_succ, pow_add]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma wt_eq_sum (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma markov {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (ind (Cls a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  rcases κ with _ | κ
  · have : wt (fun p : G × Q => (ind (Cls a 0 (wt fun i => S (p.1, p.2, i))) : F)) ≤ card G * card Q :=
      (card_le_univ _).trans (by simp)
    omega
  have key : wt (fun p : G × Q => (ind (Cls a (κ + 1) (wt fun i => S (p.1, p.2, i))) : F)) * (2 ^ κ * a) ≤ wt S := by
    rw [wt_eq_sum S, wt, card_filter, sum_mul]
    refine sum_le_sum fun p _ => ?_
    split_ifs with c
    · rw [one_mul]; exact Nat.le_of_succ_le (ind_eq_one.1 c).1
    · simp
  refine Nat.le_of_mul_le_mul_left ?_ a0
  rw [pow_succ]; nlinarith

lemma pc_ind_weight_lt {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, Lit (act · i)) (ho : Lit o)
    (hJ : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    IsPlainNet (20 * (card J + 1) * (w + 1)) fun x => ind (o x = ind (wt (act x) < n)) := by
  have v : ∀ t, Lit fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => Lit.var _
  have hc : ∀ (p : J → Prop) t, nv (vn (w + 1) (ct p t)) = ct p t := fun p t =>
    nv_vn_of_lt_two_pow ((card_le_univ _).trans_lt hJ)
  have hw : ∀ x, wt (act x) = ct (act x · = 1) (card J) := fun x => by rw [ct_card_eq_card_filter, wt]; congr
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_running_counts (fun j => (ha j).ren Sum.inl) fun t k => v (t, k))
    (Diagonal.NetAux.cmp_aux (w + 1) (fun k => v (.last _, k)) (fun k => Lit.const (vn (w + 1) n k))
      (Lit.const 0) (ho.ren Sum.inl))) (fun x p => vn (w + 1) (ct (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, nv_vn_of_lt_two_pow hn, eq_ind, hw]
  refine ⟨fun h => ⟨funext fun p => congrFun (binaryValue_injective ((h.1 p.1).trans (hc _ _).symm)) p.2, ?_⟩, ?_⟩
  · have := h.2
    rwa [h.1 (.last _)] at this
  · rintro ⟨rfl, h⟩
    refine ⟨fun t => hc (act x · = 1) t, ?_⟩
    exact h.trans (by rw [← hc (act x · = 1) (card J)]; rfl)

lemma pc_ind_class_flag {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, Lit (act · i)) (ho : Lit o)
    (hJ : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    IsPlainNet (50 * (card J + 1) * (j + k + 2)) fun x => ind (o x = ind (Cls a κ (wt (act x)))) := by
  have v : ∀ t, Lit fun x : ι ⊕ Bool → F => x (.inr t) := fun t => Lit.var _
  have hJ' : card J < 2 ^ (j + k + 1 + 1) :=
    lt_trans (Nat.lt_succ_of_le hJ) (threshold_lt_two_pow (κ := j + 1) le_rfl hk)
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_and
    (pc_ind_weight_lt (fun i => (ha i).ren Sum.inl) (v false) hJ' (threshold_lt_two_pow (κ := κ) (by omega) hk))
    (pc_ind_weight_lt (fun i => (ha i).ren Sum.inl) (v true) hJ' (threshold_lt_two_pow (κ := κ + 1) (by omega) hk)))
    (isPlainNet_one_ind (ho.ren Sum.inl) (v false) (v true) fun o p q => o = 1 ↔ p ≠ 1 ∧ q = 1))
    (fun x b => ind (wt (act x) < thr a (cond b (κ + 1) κ))) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * (j + k))])
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Bool.forall_bool, cond]
  refine and_congr_right fun h => ?_
  rw [h.1, h.2, eq_ind, ne_eq, ind_eq_one, ind_eq_one, not_lt, Cls]

end

end
end AbcFoundations.Diagonal.SurvivingTermBatches
