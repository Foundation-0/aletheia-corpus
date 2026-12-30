module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

@[expose] public section

namespace AbcFoundations.Diagonal.ExponentCounting₂
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma plainNet_lt_const [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, Lit (a · i)) (c : ℕ) :
    IsPlainNet (5 * w + 1) fun x => ind (nv (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · refine plainNet_congr (Diagonal.NetAux.cmp_aux w ha (fun i => Lit.const (vn w c i)) (Lit.const 0) (Lit.const 1)) fun x => ?_
    simp [nv_vn_of_lt_two_pow hc]
  · exact plainNet_congr plainNet_one fun x => ind_pos ((nv_lt_two_pow _).trans_le (not_lt.1 hc))

lemma plainNet_const_le [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, Lit (a · i)) (c : ℕ) :
    IsPlainNet (5 * w + 1) fun x => ind (c ≤ nv (a x)) := by
  by_cases hc : c < 2 ^ w
  · refine plainNet_congr (Diagonal.NetAux.cmp_aux w ha (fun i => Lit.const (vn w c i)) (Lit.const 0) (Lit.const 0)) fun x => ?_
    simp [nv_vn_of_lt_two_pow hc]
  · refine plainNet_congr (isPlainNet_mono (isPlainNet_one_ind (Lit.const 0) (Lit.const 0) (Lit.const 0) fun _ _ _ => False) (by omega))
      fun x => ind_congr (iff_false_intro fun h => hc (h.trans_lt (nv_lt_two_pow _)))

lemma plainNet_mem_window [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, Lit (a · i)) (h off H : ℕ) :
    IsPlainNet (10 * w + 2) fun x => ind (off < h + nv (a x) ∧ h + nv (a x) ≤ H + off) :=
  (plainNet_and (plainNet_const_le ha (off + 1 - h)) (plainNet_lt_const ha (H + off + 1 - h))).mono (by omega)
    fun x => ind_congr (by omega)

omit [Val] in
lemma sum_mask (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (ind (ind (k.1 < m) = (0 : F) → z k = 0) : WeightRing) =
    2 ^ min n m := by
  have one : ∀ k : ℕ, ∑ y : F, (ind (ind (k < m) = (0 : F) → y = 0) : WeightRing) = if k < m then 2 else 1 := fun k => by
    rw [show (univ : Finset F) = {0, 1} from rfl]
    by_cases h : k < m <;> simp [h, one_add_one_eq_two]
  rw [sum_pi_prod fun (k : Fin n) (y : F) => (ind (ind (k.1 < m) = (0 : F) → y = 0) : WeightRing)]
  simp only [one]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (2 : WeightRing) else 1), prod_ite, prod_const_one, mul_one,
    prod_const]
  congr 1
  rw [← card_range (min n m)]
  congr 1
  ext k; simp

lemma isPlainNet_two_pow [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, Lit (a · i)) (n : ℕ) :
    IsPlainNet (1003 * (n + w + 1)) fun x => 2 ^ min n (nv (a x)) := by
  have thermometerCode_net := plainNet_thermometer_code (ι := ι ⊕ Fin n) (o := fun x k => x (.inr k)) (fun i => (ha i).ren Sum.inl)
    fun _ => Lit.var _
  have free := isPlainNet_sum (ι := ι ⊕ Fin n) (B := Fin n) (isPlainNet_prod fun k : Fin n =>
    isPlainNet_one_ind (Lit.var (.inl (.inr k))) (Lit.var (.inr k)) (Lit.var (.inr k)) fun m z _ => m = 0 → z = 0)
  refine (isPlainNet_sum (thermometerCode_net.mul free)).mono (by simp; omega) fun x => ?_
  rw [← sum_mask, ← sum_ind' (fun k : Fin n => (ind (k.1 < nv (a x)) : F))
    fun o => ∑ z : Fin n → F, ∏ k, (ind (o k = 0 → z k = 0) : WeightRing)]
  exact sum_congr rfl fun o _ => congrArg (· * _) (ind_congr funext_iff.symm)

omit [Val] in
lemma nv_natAdd_eq_div_two_pow (z : Fin (T + w) → F) : nv (fun k => z (Fin.natAdd T k)) = nv z / 2 ^ T := by
  have e : nv z = nv (fun k => z (Fin.castAdd w k)) + 2 ^ T * nv fun k => z (Fin.natAdd T k) := by
    simp only [binaryValue_eq_sum, Fin.sum_univ_add, mul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (nv_lt_two_pow _), zero_add]

lemma plainNet_free_bits_of_copy [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, Lit (a · i))
    (hd : ∀ i, Lit (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → WeightRing, IsPlainNet (1100 * (n + T + w + 1)) f ∧
      ∀ x, nv (a x) ≤ off → f x = 2 ^ min n ((off - nv (a x) + nv (ad x)) / 2 ^ T) := by
  let B := Bool × Fin (T + w)
  have v : ∀ t, Lit fun x : ι ⊕ B → F => x (.inr t) := fun t => Lit.var _
  have add1 := isPlainNet_add (T + w) (ι := ι ⊕ B) (a := fun _ => vn (T + w) off)
    (b := fun x => pad (T + w) (ad fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => Lit.const _) (literal_pad₂ fun i => (hd i).ren Sum.inl) (fun _ => v _) (Lit.const 0)
  have add2 := isPlainNet_add (T + w) (ι := ι ⊕ B) (a := fun x k => x (.inr (true, k)))
    (b := fun x => pad (T + w) (a fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => v _) (literal_pad₂ fun i => (ha i).ren Sum.inl) (fun _ => v _) (Lit.const 0)
  have pow := isPlainNet_two_pow (ι := ι ⊕ B) (a := fun x k => x (.inr (true, Fin.natAdd T k))) (fun _ => v _) n
  refine ⟨_, isPlainNet_mono (isPlainNet_sum ((plainNet_and add1 add2).mul pow)) (by simp [B]; omega), fun x hx => ?_⟩
  have big : off + nv (ad x) < 2 ^ (T + w) := by
    have := nv_lt_two_pow (ad x)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos T)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos w)
    rw [pow_add, hp, hq]; nlinarith [Nat.zero_le (p * q)]
  let b₀ : B → F := fun t => vn (T + w) (cond t.1 (off - nv (a x) + nv (ad x)) (off + nv (ad x))) t.2
  have h0 : nv (fun k => b₀ (false, k)) = off + nv (ad x) := nv_vn_of_lt_two_pow big
  have h1 : nv (fun k => b₀ (true, k)) = off - nv (a x) + nv (ad x) :=
    nv_vn_of_lt_two_pow (k := off - nv (a x) + nv (ad x)) (by omega)
  simp only [Sum.elim_inl, Sum.elim_inr, nv_pad_eq (Nat.le_add_right T w), nv_pad_eq (Nat.le_add_left w T),
    nv_vn_of_lt_two_pow (show off < 2 ^ (T + w) by omega), ZMod.val_zero, add_zero]
  rw [← h1, ← nv_natAdd_eq_div_two_pow, ← sum_ind' b₀ fun b => (2 : WeightRing) ^ min n (nv fun k => b (true, Fin.natAdd T k))]
  refine sum_congr rfl fun b _ => congrArg (· * _) (ind_congr ?_)
  change nv (fun k => b (false, k)) = off + nv (ad x) ∧
    nv (fun k => b (false, k)) = nv (fun k => b (true, k)) + nv (a x) ↔ _
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro ⟨_ | _, k⟩
    · exact congrFun (eq_vn_of_nv_eq h.1) k
    · exact congrFun (eq_vn_of_nv_eq (show nv (fun k => b (true, k)) = off - nv (a x) + nv (ad x) by omega)) k
  · rintro rfl
    omega

omit [Val] in
lemma sum_range_div {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  induction q with
  | zero => exact sum_eq_zero fun g hg => by simpa using Or.inr (mem_range.1 hg)
  | succ q ih =>
    have h1 := sum_range_succ (fun g => (q + g) / N) N
    have h2 := sum_range_succ' (fun g => (q + g) / N) N
    simp only [Nat.add_div_right _ hN, add_zero, ih] at h1 h2
    have : ∀ g, q + 1 + g = q + (g + 1) := fun g => by omega
    simp only [this]; omega

omit [Val] in
lemma sum_share {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : Bits T, min n ((q + nv g) / 2 ^ T) = q := by
  have h : ∀ g : Bits T, min n ((q + nv g) / 2 ^ T) = (q + nv g) / 2 ^ T := fun g => by
    refine min_eq_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
    have := nv_lt_two_pow g
    rw [Nat.succ_mul]; omega
  simp only [h]
  refine Eq.trans ?_ (sum_range_div (Nat.two_pow_pos T) q)
  rw [← Fin.sum_univ_eq_sum_range fun g => (q + g) / 2 ^ T]
  exact Fintype.sum_equiv (finFunctionFinEquiv (m := 2)) _ _ fun _ => rfl

lemma rc_weight [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, Lit (a · i))
    (hd : ∀ i, Lit (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (Bits T → ι → F) → WeightRing, HasCoverNet (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, nv (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, e⟩ := plainNet_free_bits_of_copy ha hd n hoff
  refine ⟨_, rc.loc hf, fun x S h1 h2 h3 h4 => ?_⟩
  rw [prod_congr rfl fun g _ => e (x g) (h2 g ▸ h3), prod_pow_eq_pow_sum]
  simp only [h1, h2]
  rw [sum_share (by omega)]

end
end AbcFoundations.Diagonal.ExponentCounting₂
