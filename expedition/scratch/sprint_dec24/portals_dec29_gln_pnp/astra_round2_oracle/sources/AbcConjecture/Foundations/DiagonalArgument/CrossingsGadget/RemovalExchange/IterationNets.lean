module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

@[expose] public section

namespace AbcFoundations.Diagonal.RemovalExchange
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → WeightRing}

omit [Val] in
lemma sum_bit (f : (Unit → F) → WeightRing) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma plainNet_not {p : (ι → F) → Prop} (h : IsPlainNet s fun x => ind (p x)) : IsPlainNet (10 * s + 11) fun x => ind (¬ p x) := by
  have v : Lit fun x : ι ⊕ Unit → F => x (.inr ()) := .var _
  refine (isPlainNet_sum (plainNet_ite v (plainNet_one (s := 0)) ((IsPlainNet.val v v v fun _ _ _ => -1).mul (plainNet_rename h .inl)))).mono
    (by simp; omega) fun x => ?_
  rw [sum_bit]
  by_cases q : p x <;> simp [q]

lemma sum_eq_sum_single_one_words [Fintype J] (f : J → WeightRing) :
    ∑ e : J → F, ind (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * ind (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  have one : ∀ p : Prop, (ind p : F) = 1 ↔ p := fun p => by by_cases q : p <;> simp [q]
  refine (Fintype.sum_of_injective (fun j k => (ind (k = j) : F)) (fun j j' h => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · exact (one _).1 ((congrFun h j).symm.trans (ind_pos rfl))
  · by_contra hne
    have h1 := ind_ne (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    obtain ⟨j, hj⟩ := not_forall.1 (ind_ne (right_ne_zero_of_mul (left_ne_zero_of_mul hne)))
    have hj := (f01 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    beta_reduce
    by_cases q : k = j
    · rw [ind_pos q, q, hj]
    · rw [ind_neg q, h1 (j, k) (Ne.symm q) hj]
  · rw [ind_pos, ind_pos, one_mul, one_mul]
    · simp only [one, prod_ite_eq', mem_univ, ite_true]
    · exact fun h => one_ne_zero ((ind_pos rfl).symm.trans (h j))
    · exact fun q h1 h2 => ind_neg fun h3 => h1 (((one _).1 h2).trans h3.symm)

lemma plainNet_sum [Fintype J] {Φ : J → (ι → F) → WeightRing} (h : ∀ j, IsPlainNet s (Φ j)) :
    IsPlainNet (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have v : ∀ j, Lit fun x : ι ⊕ J → F => x (.inr j) := fun j => .var _
  refine (isPlainNet_sum (((isPlainNet_forall fun q : J × J => isPlainNet_one_ind (v q.1) (v q.2) (v q.2) fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0).mul
    (plainNet_not (isPlainNet_forall fun j => isPlainNet_one_ind (v j) (v j) (v j) fun a _ _ => a = 0))).mul
    (isPlainNet_prod fun j => ite_plainNet _ _ _ _ (v j) (plainNet_rename (h j) .inl)))).mono (le_of_eq (by simp; ring)) fun x => ?_
  exact sum_eq_sum_single_one_words fun j => Φ j x

def IsNormBoundedNet (D i s : ℕ) (Φ : (ι → F) → WeightRing) : Prop :=
  IsPlainNet s Φ ∧ ∀ y, VariablesInRange i (i + 1) (Φ y) ∧ nrm D (Φ y) ≤ 2 ^ (2 * s)

namespace IsNormBoundedNet
lemma mono (h : IsNormBoundedNet D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : IsNormBoundedNet D i s' Ψ :=
  ⟨h.1.mono hs e, fun y => e y ▸ ⟨(h.2 y).1, (h.2 y).2.trans (by gcongr; norm_num)⟩⟩
lemma test {p : (ι → F) → Prop} (h : IsPlainNet s fun x => ind (p x)) : IsNormBoundedNet D i s fun x => ind (p x) :=
  ⟨h, fun _ => ⟨(IsSignOrZero.ind _).ep, (nrm_ind_le _).trans (one_le_pow₀ one_le_two)⟩⟩
lemma comp {κ : Type} (h : IsNormBoundedNet D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, Lit fun x => g x j) :
    IsNormBoundedNet D i s fun x => Φ (g x) := ⟨h.1.comp hg, fun _ => h.2 _⟩
lemma mul (h : IsNormBoundedNet D i s Φ) (h' : IsNormBoundedNet D i s' Ψ) : IsNormBoundedNet D i (s + s') fun x => Φ x * Ψ x :=
  ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, nrm_mul_le.trans (by
    rw [mul_add, pow_add]
    exact mul_le_mul (h.2 y).2 (h'.2 y).2 (nrm_nonneg ..) (by positivity))⟩⟩
omit [Val] in
private lemma nrm_sum_pow [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {f : J → WeightRing} (h : ∀ j, nrm D (f j) ≤ 2 ^ s)
    (hs : n + s ≤ s') : nrm D (∑ j, f j) ≤ 2 ^ s' :=
  calc nrm D (∑ j, f j) ≤ card J * 2 ^ s := (nrm_sum_le ..).trans
        ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp))
    _ ≤ 2 ^ n * 2 ^ s := by gcongr; exact_mod_cast hn
    _ ≤ 2 ^ s' := by rw [← pow_add]; gcongr; norm_num
lemma sum [Fintype B] {Φ : (ι ⊕ B → F) → WeightRing} (h : IsNormBoundedNet D i s Φ) :
    IsNormBoundedNet D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) :=
  ⟨h.1.sum, fun _ => ⟨VariablesInRange.sum fun _ _ => (h.2 _).1,
    nrm_sum_pow (n := card B) (by simp) (fun _ => (h.2 _).2) (by omega)⟩⟩
lemma plus [Fintype J] {Φ : J → (ι → F) → WeightRing} (h : ∀ j, IsNormBoundedNet D i s (Φ j)) :
    IsNormBoundedNet D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨plainNet_sum fun j => (h j).1, fun _ => ⟨VariablesInRange.sum fun j _ => ((h j).2 _).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with q | q
  · simp
  · exact nrm_sum_pow (n := card J) Nat.lt_two_pow_self.le (fun j => ((h j).2 _).2)
      (by nlinarith [Fintype.card_pos (α := J)])
end IsNormBoundedNet

end
end AbcFoundations.Diagonal.RemovalExchange
