module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Defs

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace RoutingMove

section offsets
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def off (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma off_add_eq (w : I → ℕ) (i : I) :
    off w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [this, off, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · simp [e]
  · have : Fintype.equivFin I j ≠ Fintype.equivFin I i := fun h => e ((Fintype.equivFin I).injective h)
    simp [e, le_iff_lt_or_eq, this]

lemma off_add_le_off (h : Fintype.equivFin I i < Fintype.equivFin I i') : off w i + w i ≤ off w i' := by
  rw [off_add_eq, off]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h1.trans_lt h) h2, zero_le, le_rfl]

lemma off_add_le (w : I → ℕ) (i : I) : off w i + w i ≤ ∑ i, w i := by
  rw [off_add_eq]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  exacts [le_rfl, zero_le]

lemma off_inj (hk : k < w i) (hk' : k' < w i') (h : off w i + k = off w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with e | e | e
  · have := off_add_le_off (w := w) e; omega
  · exact (Fintype.equivFin I).injective e
  · have := off_add_le_off (w := w) e; omega

lemma off_surj (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ off w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨off w a.1 + a.2, (Nat.add_lt_add_left a.2.2 _).trans_le (off_add_le w a.1)⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : off w i + k = off w i' + k' := congrArg Fin.val h
    obtain rfl := off_inj k.2 k'.2 h
    rw [Fin.ext (Nat.add_left_cancel h)]
  obtain ⟨⟨i, k⟩, h⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val h⟩
end offsets

variable {𝓦 : WordAlphabet} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def spread (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma spread_apply {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : spread en sl θ v (p, sl a) = θ a p := by
  simp only [spread, ite_eq_left h, hi.extend_apply]

lemma sum_links {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → WeightRing) : ∑ θ : S → P → 𝓦.W, Φ (spread en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, ind (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        ind (NetworkCondition en (fun _ => M) y) := by
  refine Fintype.sum_of_injective (spread (𝓦 := 𝓦) en sl) (fun θ θ' h => funext₂ fun a p => ?_) _ _ (fun y hy => ?_)
    fun θ => ?_
  · rw [← spread_apply (en := en) hi θ ⟨true, rfl⟩, h, spread_apply hi θ' ⟨true, rfl⟩]
  · by_contra hne
    have b1 := ind_ne (right_ne_zero_of_mul hne)
    have b2 := ind_ne (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    refine hy ⟨fun a p => y (en p true) (p, sl a), funext₂ fun v ⟨p, s⟩ => ?_⟩
    by_cases hQ : (∃ b, en p b = v) ∧ s < M
    · obtain ⟨a, rfl⟩ := (hr s).2 hQ.2
      rw [spread_apply hi _ hQ.1]
      obtain ⟨_ | _, rfl⟩ := hQ.1
      exacts [(b1 p _ hQ.2).symm, rfl]
    · rw [b2 v (p, s) hQ, spread]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr s).1 e⟩
      · rfl
  · rw [ind_pos, ind_pos, one_mul, mul_one]
    · intro p s hs
      obtain ⟨a, rfl⟩ := (hr s).2 hs
      rw [spread_apply hi _ ⟨false, rfl⟩, spread_apply hi _ ⟨true, rfl⟩]
    · intro v s hQ
      rw [spread]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr _).1 e⟩
      · rfl

variable [hz : Fact (2 ≤ z)]
def slot (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma slot_val {n : ℕ} (h : n < z) : (slot z n : ℕ) = n := Nat.mod_eq_of_lt h

def packOp (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → WeightRing) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : WeightRing :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, slot z (o + q.2))) else 1

lemma packOp_at (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → WeightRing} (hA : ∀ v, 𝓦.At _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.At (Λ ⊕ P × Fin z) (packOp eg A on o v) := by
  unfold packOp
  by_cases h : on
  · simpa only [h, ite_true] using WordAlphabet.comp (hA v) _
  · simpa only [h, ite_false] using 𝓦.cst 1 (.inr rfl)

lemma go_pack (eg : V → E → P) (heg : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → WeightRing) (hA : ∀ i v, 𝓦.At _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (hMz : M ≤ z) :
    IsStaticGadget (card V * (card P * M + nb on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => packOp eg (A i) (on i) (off wd i) v := by
  refine ⟨fun v i => packOp_at eg (hA i) _ _ v,
    sum_le_card_nsmul _ _ _ fun v _ => add_le_add ?_ (predicateCount_mono fun i hi => ?_), fun x => ?_⟩
  · rw [predicateCount_prod]
    refine sum_le_card_nsmul _ _ _ fun p _ => (predicateCount_mono fun s h => h.2).trans ?_
    simp [predicateCount_eq_card_filter, Fin.card_filter_val_lt]
  · by_contra h
    exact hi (funext fun w => ite_eq_right h)
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => slot z (off wd a.1 + a.2)
  have lt : ∀ a : Σ i : {i // on i}, Fin (m i), a.2 < wd a.1 := fun a => by rw [hw, ite_eq_left a.1.2]; exact a.2.2
  have ltM : ∀ a : Σ i : {i // on i}, Fin (m i), off wd a.1 + a.2 < M := fun a =>
    (Nat.add_lt_add_left (lt a) _).trans_le (hM ▸ off_add_le wd a.1)
  have val : ∀ a, (sl a : ℕ) = off wd a.1 + a.2 := fun a => slot_val ((ltM a).trans_le hMz)
  have hi : sl.Injective := fun a a' h => by
    have h := congrArg Fin.val h
    rw [val, val] at h
    have e := Subtype.ext (off_inj (lt a) (lt a') h)
    obtain ⟨i, k⟩ := a
    obtain ⟨i', k'⟩ := a'
    obtain rfl : i = i' := e
    rw [show k = k' from Fin.ext (Nat.add_left_cancel h)]
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := fun s => by
    refine ⟨fun ⟨a, e⟩ => e ▸ val a ▸ ltM a, fun hs => ?_⟩
    obtain ⟨i, k, hk, e⟩ := off_surj (hM ▸ hs)
    have ho : on i := by
      by_contra ho
      simp [hw, ho] at hk
    rw [hw, ite_eq_left ho] at hk
    exact ⟨⟨⟨i, ho⟩, k, hk⟩, Fin.ext ((val _).trans e)⟩
  simp only [prod_mul_distrib, prod_ind, id]
  rw [← sum_links hi hr fun y => ∏ v, ∏ i, packOp eg (A i) (on i) (off wd i) v (Sum.elim (x v) (y v))]
  have sub : ∀ T : I → WeightRing, (∏ i, if on i then T i else 1) = ∏ i : {i // on i}, T i := fun T => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) T
  have comm : ∀ i, ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) =
      ∑ θ : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ q.2 (eg v q.1)) := fun i =>
    Fintype.sum_equiv (Equiv.piComm fun _ _ => 𝓦.W) _ _ fun _ => rfl
  simp only [sub, comm, packOp, ← sum_sigma_pi]
  refine sum_congr rfl fun θ _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => congrArg _ (funext ?_)
  rintro (l | ⟨e, k⟩)
  · rfl
  · exact (spread_apply hi θ (heg v e) ⟨i, k⟩).symm

lemma PackedStaticGadget.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → WeightRing} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → WeightRing} (h : IsStaticGadget N en n g cl lv op) (bad : I → Prop) :
    IsStaticGadget (N + card V * nb bad) en n (fun x => ind (∀ i, ¬ bad i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => ind (¬ bad i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x => ?_⟩
  · rintro v (c | i)
    · exact h1 v c
    · exact 𝓦.cst _ (by by_cases h : bad i; exacts [.inl (ind_neg (not_not.2 h)), .inr (ind_pos h)])
  · simp only [predicateCount_sumType, ← add_assoc, sum_add_distrib] at h2 ⊢
    refine add_le_add h2 (sum_le_card_nsmul _ _ _ fun v _ => predicateCount_mono fun i hi => ?_)
    by_contra h
    exact hi (funext fun _ => ind_pos h)
  · simp only [h3, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, prod_mul_distrib, prod_ind,
      mul_sum, forall_const]
    exact sum_congr rfl fun y _ => by ring

end RoutingMove

end
end AbcFoundations.Diagonal.Splitting
