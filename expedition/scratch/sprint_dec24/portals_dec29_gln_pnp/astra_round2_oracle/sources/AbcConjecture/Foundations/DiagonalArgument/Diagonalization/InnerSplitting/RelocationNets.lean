module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.InnerSplitting.RelocationIdentity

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

namespace CoverRelocation
open Splitting
variable [Val] {ι J J' R Kt P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma plainNet_forall_sum_sizes {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, IsPlainNet (s j) fun x => ind (p j x)) :
    IsPlainNet (∑ j, s j) fun x => ind (∀ j, p j x) := plainNet_congr (IsPlainNet.prod' h) fun _ => (prod_ind _).symm

lemma rc_prod' {s : J → ℕ} {Θ : J → (Bits T → ι → F) → WeightRing} (h : ∀ j, HasCoverNet (s j) (Θ j)) :
    HasCoverNet (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, HasCoverNet (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact rc_congr (rc.loc (plainNet_one (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih => exact rc_congr (rc.mul (h j) ih) (by simp [hj]) fun _ => prod_insert hj
  exact key univ

lemma isPlainNet_or [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, Lit (a · j)) (ho : Lit o) :
    IsPlainNet (5 * card J + 1) fun x => ind (o x = 1 ↔ ∃ j, a x j = 1) := by
  let e := (Fintype.equivFin J).symm
  refine plainNet_congr (Diagonal.NetAux.cmp_aux (card J) (a := fun _ => 0) (fun _ => Lit.const _) (fun i => ha (e i)) (Lit.const 0) ho)
    fun x => ind_congr (iff_congr Iff.rfl ?_)
  have z : nv (0 : Fin (card J) → F) = 0 := by simp [binaryValue_eq_sum]
  simp only [zero_ne_one, and_false, or_false, z, pos_iff_ne_zero]
  rw [← z, binaryValue_injective.ne_iff, Function.ne_iff, e.surjective.exists]
  exact exists_congr fun i => by rcases f01 (a x (e i)) with h | h <;> simp [h]

lemma plainNet_lt_wt [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, Lit (a · j)) (ho : Lit o)
    (hJ : card J < 2 ^ w) : IsPlainNet (1006 * (card J + w + 1)) fun x => ind (o x = 1 ↔ σ < wt (a x)) := by
  have le : ∀ x, wt (a x) ≤ card J := fun x => card_le_univ _
  refine isPlainNet_mono (plainNet_elim_forced (B := Fin w) (plainNet_and (plainNet_nv_eq_wt (fun j => (ha j).ren Sum.inl) fun i => Lit.var (.inr i))
    (Diagonal.NetAux.cmp_aux w (fun i => Lit.const (vn w (min σ (card J)) i)) (fun i => Lit.var (.inr i)) (Lit.const 0)
      (ho.ren Sum.inl))) (fun x => vn w (wt (a x))) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false,
    nv_vn_of_lt_two_pow ((min_le_right σ _).trans_lt hJ)]
  have e : nv u = wt (a x) ↔ u = vn w (wt (a x)) := ⟨eq_vn_of_nv_eq, fun h => h ▸ nv_vn_of_lt_two_pow ((le x).trans_lt hJ)⟩
  rw [← e]
  refine and_congr_right fun h => iff_congr Iff.rfl ?_
  have h' : nv u = wt (a x) := h
  have := le x
  change min σ (card J) < nv u ↔ σ < wt (a x)
  omega

def lb (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev Fib (lab : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // lab r = some j}

variable {lab : R → Option (ℕ × Bool)}
lemma cnt_eq (κ : R → F) (j) : cnt lab κ j = wt fun r : Fib lab j => κ r := by
  rw [cnt, wt]
  exact (card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext)
    fun r h => by simpa [and_comm] using h).symm
lemma sum_fib : ∑ j : Fin k × Bool, card (Fib lab (lb i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ (rfl : r = r')
  have e := Option.some.inj (h.symm.trans h')
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : j = j' := Prod.ext (Fin.ext (Nat.add_left_cancel e1)) e2
  rfl
lemma cnt_or (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, cnt lab κ j = 0) ∨ ∃ i : Fin k × Bool, lb i₀ i = j := by
  by_cases h : ∃ r, lab r = some j
  · obtain ⟨r, h⟩ := h
    have := hl r j h
    exact .inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (by simp only [lb]; omega) rfl⟩
  · exact .inl fun κ => card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ q => h ⟨r, q.1⟩)
lemma not_good (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ Good σ lab κ ↔ ∃ i : Fin k × Bool, σ < cnt lab κ (lb i₀ i) := by
  simp only [Good, not_forall, not_le]
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨i, h⟩ => ⟨_, h⟩⟩
  obtain e | ⟨i, rfl⟩ := cnt_or hl j
  exacts [absurd h (by simp [e]), ⟨i, h⟩]
lemma budget_forall_sum_cnt_le_iff (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, cnt lab (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, cnt lab (κ q) (lb i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  obtain e | ⟨i, rfl⟩ := cnt_or hl j
  exacts [by simp [e], h i]

lemma cn_not_good_le {σ₁ N : ℕ} (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, cnt lab (κ q) j ≤ σ) : cn (fun q => ¬ Good σ₁ lab (κ q)) ≤ N := by
  refine Nat.le_of_mul_le_mul_left (c := σ₁ + 1) ?_ σ₁.succ_pos
  calc (σ₁ + 1) * cn (fun q => ¬ Good σ₁ lab (κ q))
      ≤ ∑ q, ∑ i : Fin k × Bool, cnt lab (κ q) (lb i₀ i) := by
        rw [cn, card_filter, mul_sum]
        refine sum_le_sum fun q _ => ?_
        split_ifs with a
        · simp
        · obtain ⟨i, hi⟩ := (not_good hl _).1 a
          exact (mul_one _).le.trans (hi.succ_le.trans
            (single_le_sum (f := fun i => cnt lab (κ q) (lb i₀ i)) (fun _ _ => zero_le) (mem_univ i)))
    _ ≤ ∑ i : Fin k × Bool, σ := by rw [sum_comm]; exact sum_le_sum fun i _ => hκ _
    _ ≤ (σ₁ + 1) * N := by simp; nlinarith

lemma plainNet_not_good [Nonempty ι] (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, Lit (κ · r)) (ho : Lit o) :
    IsPlainNet (3000 * (card R + (k + 1) * (w + 1))) fun x => ind (o x = 1 ↔ ¬ Good σ lab (κ x)) := by
  refine isPlainNet_mono (plainNet_elim_forced (B := Fin k × Bool) (plainNet_and (plainNet_forall_sum_sizes fun i => plainNet_lt_wt (σ := σ)
    (fun r : Fib lab (lb i₀ i) => (hκ r).ren Sum.inl) (Lit.var (.inr i)) ((Fintype.card_subtype_le _).trans_lt hR))
    (isPlainNet_or (fun i => Lit.var (.inr i)) (ho.ren Sum.inl))) (fun x i => ind (σ < cnt lab (κ x) (lb i₀ i)))
    fun x u => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← cnt_eq, funext_iff, eq_ind, not_good hl]
    exact and_congr_right fun h => by simp only [h]
  · have := sum_fib (lab := lab) (k := k) (i₀ := i₀)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith [Nat.zero_le (k * w)]

lemma coverNet_sum_cnt_le {Q : Type} [Fintype Q] (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, Lit (κ · q r)) :
    HasCoverNet (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : Bits T → ι → F =>
      ind (∀ j, ∑ q : Bits T × Q, cnt lab (κ (x q.1) q.2) j ≤ σ) := by
  refine rc_congr (rc_prod' fun i : Fin k × Bool => budget_coverNet_sum_wt_le (J := Q × Fib lab (lb i₀ i))
    (fun p => hκ p.1 p.2) σ ?_) ?_ fun x => ?_
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans hQ
  · have := Nat.mul_le_mul_left (card Q) (sum_fib (lab := lab) (k := k) (i₀ := i₀))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith
  · rw [prod_ind, budget_forall_sum_cnt_le_iff hl]
    simp only [cnt_eq, wt, card_filter, Fintype.sum_prod_type]

def code (e : Kt ≃ Fin w) (n : ℕ) (t : Kt) : F := vn w n (e t)
lemma eq_code (e : Kt ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : Kt → F) :
    t = code e n ↔ nv (fun i => t (e.symm i)) = n := by
  refine ⟨fun q => by simpa [q, code] using nv_vn_of_lt_two_pow h, fun q => funext fun i => ?_⟩
  simpa [code] using congrFun (eq_vn_of_nv_eq q) (e i)
lemma code_inj (e : Kt ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, code e a = code e b → a = b :=
  fun a ha b hb q => ((eq_code e (ha.trans_le h) _).1 rfl).symm.trans ((eq_code e (hb.trans_le h) _).1 q)

lemma isPlainNet_controlsMatchActiveBits [Nonempty ι] [Fintype Kt] (e : Kt ≃ Fin w) (hJ : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ Kt → F} {c' : (ι → F) → J' → Bool ⊕ Kt → F} (hc : ∀ j t, Lit (c · j t))
    (hc' : ∀ j t, Lit (c' · j t)) :
    IsPlainNet (10 * (card J + card J' + 1) * (w + 1)) fun x => ind (ControlsMatchActiveBits (code e) (c x) (c' x)) := by
  have lt : ∀ (S : J → Prop) t, ct S t < 2 ^ w := fun S t => (card_le_univ _).trans_lt hJ
  have v : ∀ t, Lit fun x : ι ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => Lit.var _
  refine (plainNet_forced_numbers (G := Fin (card J + 1)) (v := fun x g => ct (c x · (.inl true) = 1) g) (fun x g => lt _ _)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        nv (fun i => c x j (.inr (e.symm i))) = n (Fintype.equivFin J j).castSucc) ∧
      ∀ j, (c' x j (.inl false) = 1 ∧ (fun t => c' x j (.inr t)) = code e (slotNo j)) ∧
        (c' x j (.inl true) = 1 ↔ slotNo j < n (.last _)))
    (plainNet_running_counts (fun j => (hc j _).ren Sum.inl) fun t i => v (t, i))
    (plainNet_congr (plainNet_and
      (isPlainNet_forall fun j => plainNet_and (isPlainNet_one_ind ((hc j (.inl false)).ren Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 0)
        (isPlainNet_eq (fun i => (hc j (.inr (e.symm i))).ren Sum.inl) fun i => v ((Fintype.equivFin J j).castSucc, i)))
      (isPlainNet_forall fun j => plainNet_and
        (plainNet_and (isPlainNet_one_ind ((hc' j (.inl false)).ren Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 1)
          (isPlainNet_eq (fun t => (hc' j (.inr t)).ren Sum.inl) fun t => .const (code e (slotNo j) t)))
        (Diagonal.NetAux.cmp_aux w (fun i => .const (vn w (slotNo j) i)) (fun i => v (.last _, i)) (.const 0)
          ((hc' j (.inl true)).ren Sum.inl)))) fun x => ?_)).mono ?_ fun x => ind_congr ?_
  · simp only [binaryValue_injective.eq_iff, zero_ne_one, and_false, or_false, nv_vn_of_lt_two_pow ((slotNo_lt _).trans_le hJ')]
  · simp only [Fintype.card_fin, Fintype.card_congr e]
    nlinarith [Nat.zero_le (card J * w), Nat.zero_le (card J' * w)]
  · have e1 : ∀ (S : J → Prop) j, ct S (Fintype.equivFin J j).castSucc = rk S j := fun _ _ => rfl
    have e2 : ∀ S : J → Prop, ct S (Fin.last (card J)) = cn S := ct_card_eq_card_filter
    have lt' : ∀ (S : J → Prop) j, rk S j < 2 ^ w := fun S j => lt S (Fintype.equivFin J j)
    simp only [e1, e2, ← fun S j => eq_code e (lt' S j) fun t => c x j (.inr t)]
    simp only [ControlsMatchActiveBits, funext_iff, normalItemControl, largeSlotControl, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond, ind_one,
      and_true, eq_ind]
    exact and_congr Iff.rfl (forall_congr' fun j => by tauto)

variable [Fintype P] [Fintype W₀] {Rn : (P ⊕ W₀ → F) → WeightRing} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma plainNet_nrmF [Nonempty ι] (h : IsTableFreeNet s Rn) (ha : Lit a) (hp : ∀ i, Lit (p · i)) (hy : ∀ i, Lit (y · i)) :
    IsPlainNet (10 * card W₀ + 10 * s) fun x => normalItemFactor Rn (a x) (p x) (y x) :=
  plainNet_ite ha (isPlainNet_eq hy fun _ => .const 0) ((IsPlainNet.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
lemma plainNet_bigF [Nonempty ι] (h : IsTableFreeNet s Rn) (ha : Lit a) (hp : ∀ i, Lit (p · i)) (hy : ∀ i, Lit (y · i)) :
    IsPlainNet (10 * s + 10 * (card P + card W₀)) fun x => bigF Rn (a x) (p x) (y x) :=
  plainNet_ite ha ((IsPlainNet.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
    (plainNet_and (isPlainNet_eq hp fun _ => .const 0) (isPlainNet_eq hy fun _ => .const 0))

end CoverRelocation
end
end AbcFoundations.Diagonal
