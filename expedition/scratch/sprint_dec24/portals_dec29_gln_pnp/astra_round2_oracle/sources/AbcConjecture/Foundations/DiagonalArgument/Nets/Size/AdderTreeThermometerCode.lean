module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Arithmetic

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
variable [V : Val]
namespace Size

lemma plainNet_nv_eq_nv {ι : Type} [Nonempty ι] {m n : ℕ} {a : (ι → F) → Fin m → F} {b : (ι → F) → Fin n → F}
    (ha : ∀ i, Lit (a · i)) (hb : ∀ i, Lit (b · i)) : IsPlainNet (m + n) fun x => ind (nv (a x) = nv (b x)) := by
  refine (isPlainNet_eq (literal_pad₂ (w := m + n) ha) (literal_pad₂ (w := m + n) hb)).mono (by simp) fun x => ind_congr ?_
  rw [← binaryValue_injective.eq_iff, nv_pad_eq (Nat.le_add_right m n), nv_pad_eq (Nat.le_add_left n m)]

omit V in
lemma sum_binaryValue_lt_two_pow {J : Type} {v n : ℕ} {S : Finset J} (h : #S ≤ 2 ^ n) (a : J → Fin v → F) :
    ∑ j ∈ S, nv (a j) < 2 ^ (v + n) := by
  have h1 : ∑ j ∈ S, nv (a j) ≤ #S * (2 ^ v - 1) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (nv_lt_two_pow _)
  have h2 : 2 ^ n * (2 ^ v - 1) < 2 ^ n * 2 ^ v :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (by positivity)) (by positivity)
  have h3 := Nat.mul_le_mul_right (2 ^ v - 1) h
  rw [pow_add, mul_comm]; omega

omit V in
lemma exists_halves {J : Type} {m : ℕ} {S : Finset J} (h : #S ≤ 2 * m) :
    ∃ H : Bool → Finset J, (∀ b, #(H b) ≤ m) ∧ ∀ f : J → ℕ, ∑ j ∈ S, f j = ∑ j ∈ H true, f j + ∑ j ∈ H false, f j := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S) (n := min m #S) (min_le_right _ _)
  refine ⟨fun b => cond b (S \ A) A, ?_, fun f => (sum_sdiff hA).symm⟩
  rintro (_ | _)
  · simp [hc]
  · simp only [Bool.cond_true, card_sdiff_of_subset hA, hc]; omega

lemma tree {J : Type} {v : ℕ} (n : ℕ) : ∃ s, s + 8 * (v + n) + 15 ≤ 2 ^ n * (15 * (v + 1)) ∧
    ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin v → F) (o : (ι → F) → Fin (v + n) → F),
      #S ≤ 2 ^ n → (∀ j i, Lit (a · j i)) → (∀ i, Lit (o · i)) →
      IsPlainNet s fun x => ind (nv (o x) = ∑ j ∈ S, nv (a x j)) := by
  induction n with
  | zero =>
    refine ⟨2 * v, by omega, fun S ι _ a o hS ha ho => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact (plainNet_nv_eq_nv (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [binaryValue_eq_sum]
    · obtain rfl : S = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => card_le_one.1 hS i hi j hj⟩
      exact (plainNet_nv_eq_nv ho (ha j)).mono (by omega) fun x => by simp
  | succ n ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨2 * (v + n) + (2 * s + (6 * (v + (n + 1)) + 1)), by rw [pow_succ, mul_right_comm]; omega,
      fun S ι _ a o hS ha ho => ?_⟩
    obtain ⟨H, hH, e⟩ := exists_halves (m := 2 ^ n) (hS.trans_eq (pow_succ' 2 n))
    have hw : v + n ≤ v + (n + 1) := by omega
    refine (plainNet_forced_numbers (w := v + n) (v := fun x b => ∑ j ∈ H b, nv (a x j))
      (p := fun x c => nv (o x) = c true + c false) (fun x b => sum_binaryValue_lt_two_pow (hH b) _)
      (isPlainNet_forall fun b => ih (H b) (ι ⊕ Bool × Fin (v + n)) (fun x => a fun i => x (.inl i))
        (fun x i => x (.inr (b, i))) (hH b) (fun j i => (ha j i).ren Sum.inl) fun i => Lit.var _)
      (plainNet_congr (isPlainNet_add (v + (n + 1)) (a := fun x => pad _ fun i => x (.inr (true, i)))
        (b := fun x => pad _ fun i => x (.inr (false, i))) (literal_pad₂ fun _ => Lit.var _) (literal_pad₂ fun _ => Lit.var _)
        (fun i => (ho i).ren Sum.inl) (Lit.const 0)) fun x => ?_)).mono (by simp) fun x => by rw [e]
    simp only [nv_pad_eq hw, ZMod.val_zero, add_zero]

omit V in
lemma exists_depth (m : ℕ) : ∃ n, m ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * m + 1 := by
  refine ⟨Nat.clog 2 m, Nat.le_pow_clog one_lt_two _, ?_⟩
  rcases le_or_gt m 1 with h | h
  · simp [Nat.clog_of_right_le_one h]
  · have := Nat.pow_pred_clog_lt_self one_lt_two h
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h), pow_succ]; omega

variable {ι J : Type} [Nonempty ι] [Fintype J]

lemma sum_tree {v w : ℕ} {a : (ι → F) → J → Fin v → F} {o : (ι → F) → Fin w → F} (ha : ∀ j i, Lit (a · j i))
    (ho : ∀ i, Lit (o · i)) :
    IsPlainNet (45 * (card J * (v + 1)) + w) fun x => ind (nv (o x) = ∑ j, nv (a x j)) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact (plainNet_nv_eq_nv (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [binaryValue_eq_sum]
  obtain ⟨n, h1, h2⟩ := exists_depth (card J)
  obtain ⟨s, hs, ht⟩ := tree (J := J) (v := v) n
  refine (plainNet_forced_numbers (G := Unit) (w := v + n) (v := fun x _ => ∑ j, nv (a x j))
    (p := fun x c => nv (o x) = c ()) (fun x _ => sum_binaryValue_lt_two_pow h1 _)
    (isPlainNet_forall fun b => ht univ (ι ⊕ Unit × Fin (v + n)) (fun x => a fun i => x (.inl i))
      (fun x i => x (.inr (b, i))) h1 (fun j i => (ha j i).ren Sum.inl) fun i => Lit.var _)
    (plainNet_nv_eq_nv (fun i => (ho i).ren Sum.inl) fun i => Lit.var (Sum.inr ((), i)))).mono ?_ fun x => rfl
  have h3 : 2 ^ n ≤ 3 * card J := by have : 0 < card J := Fintype.card_pos; omega
  have h4 := Nat.mul_le_mul_right (15 * (v + 1)) h3
  have h5 : 3 * card J * (15 * (v + 1)) = 45 * (card J * (v + 1)) := by ring
  simp only [Fintype.card_unit]; omega

omit [Nonempty ι] in
lemma wt_eq_sum (a : J → F) : wt a = ∑ j, nv fun _ : Fin 1 => a j := by
  rw [wt, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases f01 (a j) with e | e <;> simp [e, binaryValue_eq_sum, ZMod.val_one]

omit V [Nonempty ι] in
lemma wt_le (a : J → F) : wt a ≤ card J := card_le_univ _

lemma count {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F} (ha : ∀ j, Lit (a · j))
    (ho : ∀ i, Lit (o · i)) : IsPlainNet (90 * card J + w) fun x => ind (nv (o x) = wt (a x)) :=
  (sum_tree (a := fun x j (_ : Fin 1) => a x j) (fun j _ => ha j) ho).mono (by omega) fun x => by rw [wt_eq_sum]

def prev {n : ℕ} (j : Fin n) : Fin n := ⟨j - 1, (Nat.sub_le _ _).trans_lt j.2⟩

lemma thermometer_code_iff {n N : ℕ} (o : Fin n → F) : (∀ j, o j = ind (j.1 < N)) ↔
    (∀ j, o j = 1 → o (prev j) = 1) ∧ wt o ≤ N ∧ (wt o < N → ∀ j, o j = 1) := by
  simp only [eq_ind]
  have key : (∀ j, o j = 1 → o (prev j) = 1) → ∀ j : Fin n, j.1 < wt o ↔ o j = 1 := fun h j => by
    refine Fin.lt_card_filter_univ_iff_apply_of_imp (o · = 1) fun i k hk hi => ?_
    obtain ⟨i, hi'⟩ := i
    induction i with
    | zero => rwa [show k = ⟨0, hi'⟩ from Fin.ext (Nat.le_zero.1 hk)]
    | succ i ih =>
      rcases hk.eq_or_lt with e | l
      exacts [e ▸ hi, ih (by omega) (Nat.le_of_lt_succ l) (h _ hi)]
  have hn : wt o ≤ n := (wt_le o).trans_eq (Fintype.card_fin n)
  constructor
  · intro h
    have mono : ∀ j, o j = 1 → o (prev j) = 1 := fun j hj => (h _).2 ((Nat.sub_le _ _).trans_lt ((h j).1 hj))
    refine ⟨mono, not_lt.1 fun l => ?_, fun l j => ?_⟩
    · exact lt_irrefl N ((h ⟨N, l.trans_le hn⟩).1 ((key mono _).1 l))
    · rcases hn.eq_or_lt with e | l'
      · exact (key mono j).1 (j.2.trans_eq e.symm)
      · exact absurd ((key mono ⟨_, l'⟩).2 ((h _).2 l)) (lt_irrefl _)
  · rintro ⟨mono, h1, h2⟩ j
    rcases h1.eq_or_lt with e | l
    · rw [← key mono, e]
    · exact iff_of_true (h2 l j) (((key mono j).2 (h2 l j)).trans l)

omit [Nonempty ι] in
lemma thermometerCode_net {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, Lit (a · i))
    (ho : ∀ i, Lit (o · i)) : IsPlainNet (200 * (n + w + 1)) fun x => ind (∀ j, o x j = ind (j.1 < nv (a x))) := by
  have c : ∀ t, Lit fun x : ι ⊕ Option (Fin (n + w)) → F => x (.inr t) := fun t => Lit.var _
  have ho' := fun j => (ho j).ren (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  have ha' := literal_pad₂ (w := n + w) fun j => (ha j).ren (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_and (count ho' fun i => c (some i))
    (NetAux.cmp_aux (n + w) (fun i => c (some i)) ha' (Lit.const 0) (c none)))
    (plainNet_and (isPlainNet_forall fun j => isPlainNet_one_ind (ho' j) (ho' (prev j)) (ho' j) fun p q _ => p = 1 → q = 1)
    (plainNet_and (NetAux.cmp_aux (n + w) (fun i => c (some i)) ha' (Lit.const 1) (Lit.const 1))
      (isPlainNet_forall fun j => isPlainNet_one_ind (c none) (ho' j) (ho' j) fun p q _ => p = 1 → q = 1))))
    (fun x t => t.elim (ind (wt (o x) < nv (a x))) (vn (n + w) (wt (o x)))) fun x u => ?_) (by simp; omega)
  have hlt : wt (o x) < 2 ^ (n + w) :=
    ((wt_le _).trans (by simp)).trans_lt (Nat.lt_two_pow_self (n := n + w))
  simp only [Sum.elim_inl, Sum.elim_inr, nv_pad_eq (Nat.le_add_left w n), zero_ne_one, and_false, or_false, and_true,
    true_iff, ← le_iff_lt_or_eq, thermometer_code_iff]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (_ | i)
    exacts [eq_ind.2 (h.1 ▸ h.2), congrFun (eq_vn_of_nv_eq h.1) i]
  · rintro rfl
    simp only [Option.elim, nv_vn_of_lt_two_pow hlt, ind_eq_one, and_self]
  · rintro rfl
    simp only [Option.elim, nv_vn_of_lt_two_pow hlt, ind_eq_one, imp_forall_iff]

end Size
end
end AbcFoundations.Diagonal
