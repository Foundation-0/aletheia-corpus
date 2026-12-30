module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.UniversalNet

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
variable [Val]
variable {ι κ : Type} {s s' : ℕ}

lemma plainNet_function_of_literals {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, Lit (g · k)) (Φ : (K → F) → WeightRing)
    (hΦ : ∀ x, IsSignOrZero (Φ x) := by sg_tac) : IsPlainNet (8 * 2 ^ card K) fun x => Φ (g x) := (isPlainNet_of_isSignOrZero K Φ hΦ).comp hg
lemma isPlainNet_eq {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, Lit (f · k)) (hg : ∀ k, Lit (g · k)) :
    IsPlainNet (card K) fun x => ind (f x = g x) :=
  (isPlainNet_forall fun k => isPlainNet_one_ind (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp) fun x => by
    simp only [funext_iff]
lemma nv_eq_val_zero_add_two_mul {n} (c : Fin (n + 1) → F) : nv c = (c 0).val + 2 * nv fun i => c i.succ := by
  simp only [binaryValue_eq_sum, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
  congr 1; exact sum_congr rfl fun i _ => by ring
lemma eq_vn_of_nv_eq {n k} {a : Fin n → F} (h : nv a = k) : a = vn n k :=
  binaryValue_injective (by rw [nv_vn_of_lt_two_pow (h ▸ nv_lt_two_pow a), h])

lemma add_aux (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, Lit (a · i)) → (∀ i, Lit (b · i)) → (∀ i, Lit (c · i)) → Lit ci →
    IsPlainNet (257 * n + 1) fun x => ind (nv (c x) = nv (a x) + nv (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => plainNet_congr (isPlainNet_one_ind hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [binaryValue_eq_sum]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : Lit fun x : ι ⊕ Unit → F => x (.inr ()) := Lit.var _
    refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_function_of_literals (K := Fin 5) (g := fun x => ![a (fun j => x (.inl j)) 0,
      b (fun j => x (.inl j)) 0, c (fun j => x (.inl j)) 0, ci fun j => x (.inl j), x (.inr ())]) (fun k => by
        fin_cases k
        exacts [(ha 0).ren Sum.inl, (hb 0).ren Sum.inl, (hc 0).ren Sum.inl, hi.ren Sum.inl, v])
      fun w => ind ((w 2).val + 2 * (w 4).val = (w 0).val + (w 1).val + (w 3).val))
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (c := fun x i => c (fun j => x (.inl j)) i.succ) (fun i => (ha _).ren Sum.inl)
        (fun i => (hb _).ren Sum.inl) (fun i => (hc _).ren Sum.inl) v))
      (fun x _ => a x 0 * b x 0 + a x 0 * ci x + b x 0 * ci x) fun x u => ?_) (by simp; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, nv_eq_val_zero_add_two_mul (a x), nv_eq_val_zero_add_two_mul (b x), nv_eq_val_zero_add_two_mul (c x), funext_iff,
      Unique.forall_iff]
    simp
    generalize (nv fun i => a x i.succ) = A, (nv fun i => b x i.succ) = B, (nv fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, ci x = i, u () = y, c x 0 = z
    have k : ∀ p q i y : F, y = p * q + p * i + q * i ↔ y.val = (p.val + q.val + i.val) / 2 := by decide
    have := ZMod.val_lt z
    rw [k]; omega

lemma pc_total [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, Lit (a · j i)) (ho : ∀ i, Lit (o · i)) :
    IsPlainNet (300 * (card J + 1) * (w + 1)) fun x => ind (nv (o x) = ∑ j, nv (a x j)) := by
  have key : ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin w → F) (o : (ι → F) → Fin w → F),
      (∀ j i, Lit (a · j i)) → (∀ i, Lit (o · i)) →
      IsPlainNet (300 * (#S + 1) * (w + 1)) fun x => ind (nv (o x) = ∑ j ∈ S, nv (a x j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun ι _ a o ha ho => (add_aux w ho ho ho (Lit.const 0)).mono (by simp; omega) fun x =>
        ind_congr (by simp)
    | insert j S hj ih =>
      intro ι _ a o ha ho
      refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (ih (ι ⊕ Fin w) (fun x => a fun i => x (.inl i)) (fun x i => x (.inr i))
        (fun j i => (ha j i).ren Sum.inl) fun i => Lit.var _) (add_aux w (fun i => (ha j i).ren Sum.inl)
        (fun i => Lit.var (.inr i)) (fun i => (ho i).ren Sum.inl) (Lit.const 0)))
        (fun x => vn w (∑ j ∈ S, nv (a x j))) fun x u => ?_) (by simp [hj]; nlinarith)
      simp only [Sum.elim_inl, Sum.elim_inr, sum_insert hj, ZMod.val_zero, add_zero]
      refine ⟨fun h => ⟨eq_vn_of_nv_eq h.1, by rw [h.2, h.1]⟩, fun h => ?_⟩
      have := nv_lt_two_pow (o x)
      have e : nv u = _ := h.1 ▸ nv_vn_of_lt_two_pow (by omega)
      exact ⟨e, by rw [h.2, ← e]⟩
  exact key univ ι a o ha ho

def pad {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma nv_pad_eq {n w} (h : n ≤ w) (a : Fin n → F) : nv (pad w a) = nv a := by
  rw [binaryValue_eq_sum, binaryValue_eq_sum, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
    ← sum_subset (range_mono h) fun i _ hi => by simp at hi; simp [pad, hi.not_gt]]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp [pad, this, this.trans_le h]
lemma literal_pad₂ [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, Lit (a · i)) (i) :
    Lit fun x => pad w (a x) i := Lit.dite (fun _ => h _) fun _ => Lit.const _

lemma plainNet_forced_numbers {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (hv : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : IsPlainNet s fun x : ι ⊕ G × Fin w → F => ind (∀ g, nv (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : IsPlainNet s' fun x : ι ⊕ G × Fin w → F => ind (p (fun i => x (.inl i)) fun g => nv fun i => x (.inr (g, i)))) :
    IsPlainNet (card G * w + (s + s')) fun x => ind (p x (v x)) := by
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and h h') (fun x k => vn w (v x k.1) k.2) fun x u => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨funext fun k => congrFun (eq_vn_of_nv_eq (h.1 k.1)) k.2, by simpa only [h.1] using h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  simpa only [nv_vn_of_lt_two_pow (hv ..), implies_true, true_and] using h

lemma plainNet_table_lookup [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, Lit (a · j k)) (ho : ∀ j k, Lit (o · j k))
    (hg : ∀ j k, Lit (g · j k)) : IsPlainNet (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => ind (∀ j, o x j = g x (a x j)) := by
  refine (consistencyPlainNet_holds ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id) (fun x => Sum.elim (o x) (g x))
    (by simpa) (by rintro (j | j) k; exacts [ha _ _, Lit.const _])
    (by rintro (j | j) k; exacts [ho _ _, hg _ _])).mono (by simp) fun x => ind_congr
    ⟨fun H j => H (.inl j) (.inr _) rfl, fun H => ?_⟩
  rintro (j | j) (j' | j') e <;> simp at e ⊢ <;> simp [H, e]

lemma plainNet_count_le {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F} (ha : ∀ j, Lit (act · j))
    (hJ : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    IsPlainNet (20 * (card J + 1) * (w + 1)) fun x => ind (ct (act x · = 1) (card J) ≤ n) := by
  have v : ∀ t, Lit fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => Lit.var _
  have hc : ∀ (p : J → Prop) t, nv (vn (w + 1) (ct p t)) = ct p t := fun p t =>
    nv_vn_of_lt_two_pow ((card_le_univ _).trans_lt hJ)
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_running_counts (fun j => (ha j).ren Sum.inl) fun t k => v (t, k))
    (Diagonal.NetAux.cmp_aux (w + 1) (fun k => v (.last _, k)) (fun k => Lit.const (vn (w + 1) n k))
      (Lit.const 1) (Lit.const 1))) (fun x p => vn (w + 1) (ct (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, true_iff, nv_vn_of_lt_two_pow hn, ← le_iff_lt_or_eq]
  refine ⟨fun h => ⟨funext fun p => congrFun (binaryValue_injective ((h.1 p.1).trans (hc _ _).symm)) p.2,
    (h.1 (.last _)).ge.trans h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc (act x · = 1) t, (hc (act x · = 1) _).le.trans h⟩

lemma pc4 {ι : Type} {a b c e : (ι → F) → F} (ha : Lit a) (hb : Lit b) (hc : Lit c) (he : Lit e)
    (p : F → F → F → F → Prop) : IsPlainNet 128 fun x => ind (p (a x) (b x) (c x) (e x)) :=
  plainNet_function_of_literals (K := Bool × Bool) (g := fun x k => cond k.1 (cond k.2 (a x) (b x)) (cond k.2 (c x) (e x)))
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun u => ind (p (u (true, true)) (u (true, false)) (u (false, true))
      (u (false, false)))
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma pack_congr (h : ∀ j, S j → v j = v' j) : pack S v = pack S v' := funext fun i => by
  unfold pack; split_ifs with q
  exacts [h _ q.choose_spec.1, rfl]
lemma pack_app {K : Type} (v : J → K → F) (i k) : pack S v i k = pack S (v · k) i := by
  unfold pack; split_ifs <;> rfl
lemma ind_eq_one {p : Prop} : (ind p : F) = 1 ↔ p := by by_cases p <;> simp [*]
end
lemma ext_eq {α β : Type} (s : α ↪ β) (f g : α → F) : (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔
    ∀ a, f a = g a := by rw [← funext_iff, (Function.extend_injective s.injective 0).eq_iff, funext_iff]
lemma lit_extend₂ {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    Lit fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := Lit.dite (fun _ => .var _) fun _ => .const _

lemma plainNet_sumElim_const {D : Type} {Φ : (D ⊕ ι → F) → WeightRing} (h : IsPlainNet s Φ) (d : D → F) :
    IsPlainNet (s + 2) fun x => Φ (Sum.elim d x) := by
  have z : Lit fun x : ι ⊕ Unit → F => x (.inr ()) := Lit.var _
  refine plainNet_congr (isPlainNet_mono (isPlainNet_sum ((isPlainNet_one_ind z z z fun a _ _ => a = 0).mul (h.comp
    (g := fun x => Sum.elim d fun i => x (.inl i)) ?_))) (by simp; omega)) fun x => ?_
  · rintro (i | i); exacts [Lit.const _, Lit.var _]
  · simpa [funext_iff, Unique.forall_iff] using (sum_ind' (0 : Unit → F) fun _ => Φ (Sum.elim d x)).symm

lemma eventually_linear_pow_le_two_pow (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt (2 * a) (r := 2) one_lt_two).eventually_lt_const one_pos
  obtain ⟨b₀, h⟩ := Filter.eventually_atTop.1 this
  refine ⟨b₀ + κ + 2, fun b hb => ?_⟩
  have := (div_lt_one (by positivity)).1 (h b (by omega))
  refine le_trans ?_ (by exact_mod_cast this.le : b ^ (2 * a) ≤ 2 ^ b)
  rw [pow_mul]; gcongr; nlinarith [(by omega : κ + 2 ≤ b)]

lemma plainNet_ite {Φ Ψ : (ι → F) → WeightRing} {b : (ι → F) → F} (hb : Lit b) (h : IsPlainNet s Φ) (h' : IsPlainNet s' Ψ) :
    IsPlainNet (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x :=
  plainNet_congr ((ite_plainNet _ _ _ _ hb h).mul (ite_plainNet _ _ _ _ (hb.map fun a => ind (a ≠ 1)) h')) fun x => by
    by_cases q : b x = 1 <;> simp [q]

lemma ite_ind_eq_ind_and (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then ind p else ind q : WeightRing) = ind ((c → p) ∧ (¬ c → q)) := by by_cases c <;> simp [*]
lemma plainNet_of_dep {A : ℕ} {Φ : (ι → F) → WeightRing} (h : Dep A Φ) (hΦ : ∀ x, IsSignOrZero (Φ x) := by sg_tac) :
    IsPlainNet (8 * 2 ^ A) Φ := by
  obtain ⟨s, a, b⟩ := h
  exact isPlainNet_mono (plainNet_congr (plainNet_function_of_literals (K := s) (fun k => .var k.1)
    (fun u => Φ fun i => if h : i ∈ s then u ⟨i, h⟩ else 0) fun _ => hΦ _)
    fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr)
lemma pad_sum {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → WeightRing) :
    ∑ y, ind (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) :=
  (Fintype.sum_of_injective _ (Function.extend_injective e.injective 0) _ _ (fun y h => by
    rw [ind_neg fun z => h ⟨y ∘ e, funext fun p => ?_⟩, zero_mul]
    by_cases q : ∃ a, e a = p
    exacts [by obtain ⟨a, rfl⟩ := q; exact e.injective.extend_apply .., (Function.extend_apply' _ _ _ q).trans (z p q).symm])
    fun y => by rw [ind_eq, if_pos, one_mul]; exact fun p q => Function.extend_apply' _ _ _ q).symm

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def lg (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_sumElim₂ {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → WeightRing) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := sum_sum_pi f
lemma f01 (a : F) : a = 0 ∨ a = 1 := by revert a; decide

end
end AbcFoundations.Diagonal
