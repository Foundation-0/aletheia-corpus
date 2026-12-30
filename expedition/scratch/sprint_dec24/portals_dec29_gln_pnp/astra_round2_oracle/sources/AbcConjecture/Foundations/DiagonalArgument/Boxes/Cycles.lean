module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.PairConditions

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
variable {J : Type} [Fintype J]
lemma avoid (A B : Finset J) : #{g : Equiv.Perm J | ∀ a ∈ A, g a ∉ B} * card J ^ #A ≤
    card (Equiv.Perm J) * (card J - #B) ^ #A := by
  have k : ∀ n b a : ℕ, (n - b).descFactorial a * n ^ a ≤ n.descFactorial a * (n - b) ^ a := fun n b a => by
    induction a with
    | zero => simp
    | succ a i =>
      have : (n - b - a) * n ≤ (n - a) * (n - b) := by
        rw [Nat.sub_mul, Nat.sub_mul n a, mul_comm n]; exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (by omega)) _
      simp only [Nat.descFactorial_succ, pow_succ]; linarith [Nat.mul_le_mul this i]
  have := Fintype.card_le_of_injective (β := Σ e : A ↪ ↥Bᶜ, ↥Aᶜ ↪ ↥(univ.map (e.trans (.subtype _)))ᶜ)
    (fun g : {g : Equiv.Perm J // ∀ a ∈ A, g a ∉ B} => ⟨⟨fun a => ⟨g.1 a, mem_compl.2 (g.2 _ a.2)⟩, fun a b h =>
      Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩, ⟨fun a => ⟨g.1 a, mem_compl.2 fun h => by
      obtain ⟨b, -, h⟩ := mem_map.1 h
      exact mem_compl.1 a.2 (g.1.injective h ▸ b.2)⟩,
      fun a b h => Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩⟩) fun g g' h => Subtype.ext (Equiv.ext fun x => by
      by_cases q : x ∈ A
      exacts [congrArg (fun s => (s.1 ⟨x, q⟩).1) h, congrArg (fun s => (s.2 ⟨x, mem_compl.2 q⟩).1) h])
  simp only [Fintype.card_subtype, Fintype.card_sigma, Fintype.card_embedding_eq, filter_univ_mem, card_compl, card_map,
    card_univ, sum_const, smul_eq_mul, Nat.descFactorial_self] at this
  rw [Fintype.card_perm, ← Nat.factorial_mul_descFactorial (card_le_univ A)]
  linarith [Nat.mul_le_mul_right (card J ^ #A) this, Nat.mul_le_mul_left (card J - #A).factorial (k (card J) #B #A)]
lemma mixing (Q : ℕ) : ∃ g : Fin (2 * Q * Q) → Equiv.Perm J, ∀ A B : Finset J, card J < Q * #A → card J < Q * #B →
    ∃ r, ∃ a ∈ A, g r a ∈ B := by
  by_contra h
  push Not at h
  obtain ⟨-, B, -, n0, -⟩ := h 1
  have n0 : 0 < card J := (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt n0)).trans_le (card_le_univ B)
  have n1 : (0:ℝ) < card J := by exact_mod_cast n0
  have p0 : (0:ℝ) < card (Equiv.Perm J) := by exact_mod_cast Fintype.card_pos
  have := (Nat.cast_le (α := ℝ)).2 ((card_le_card (s := univ) (t := ({p : Finset J × Finset J | card J < Q * #p.1 ∧
    card J < Q * #p.2} : Finset _).biUnion fun p => Fintype.piFinset fun _ => {g : Equiv.Perm J | ∀ a ∈ p.1, g a ∉ p.2})
    fun g _ => by obtain ⟨A, B, h⟩ := h g; exact mem_biUnion.2 ⟨(A, B), by simp [h], by simpa using h.2.2⟩).trans
    card_biUnion_le)
  rw [Nat.cast_sum] at this
  have := this.trans ((sum_le_card_nsmul _ _ (card (Equiv.Perm J) ^ (2 * Q * Q) * Real.exp (-1) ^ (2 * card J))
    fun p q => by
      obtain ⟨-, a, b⟩ := mem_filter.1 q
      have u := (Nat.cast_le (α := ℝ)).2 (avoid p.1 p.2)
      push_cast [Nat.cast_sub (card_le_univ p.2)] at u
      rw [← le_div_iff₀ (by positivity), mul_div_assoc, ← div_pow, sub_div, div_self n1.ne'] at u
      rw [Fintype.card_piFinset_const, Nat.cast_pow]
      refine (pow_le_pow_left₀ (by positivity) (u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        rw [sub_nonneg, div_le_one n1]; exact_mod_cast card_le_univ _) (Real.one_sub_le_exp_neg _) _) p0.le)) _).trans ?_
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; gcongr _ * Real.exp ?_
      have : (card J * card J : ℝ) ≤ Q * #p.1 * (Q * #p.2) := by exact_mod_cast Nat.mul_le_mul a.le b.le
      push_cast; rw [← neg_div, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ n1]; linarith).trans (nsmul_le_nsmul_left (by positivity) (card_le_univ _)))
  simp only [card_univ, Fintype.card_prod, Fintype.card_finset, nsmul_eq_mul, ← pow_add, ← two_mul] at this
  rw [show card (Fin (2 * Q * Q) → Equiv.Perm J) = card (Equiv.Perm J) ^ (2 * Q * Q) by simp, mul_left_comm] at this
  push_cast at this
  rw [← mul_pow, le_mul_iff_one_le_right (by positivity)] at this
  refine this.not_gt (pow_lt_one₀ (by positivity) ?_ (by omega))
  rw [Real.exp_neg, mul_inv_lt_iff₀ (by positivity)]; linarith [Real.add_one_lt_exp one_ne_zero]

def CycleLabelTest (e : ℕ) (b a : Fin 3 → ℕ) : Prop :=
  a 0 = b 0 ∧ a 0 ≤ e ∧ (a 0 = e → a 1 = 0 ∧ b 2 = 0) ∧ (a 0 ≠ e → a 1 = b 1 + 1 ∧ b 2 = a 2 + 1)
lemma cyc (τ : Equiv.Perm J) (e : J → ℕ) (he : e.Injective) (h1 : ∀ y, e y < card J) :
    ∃ (a : J → Fin 3 → ℕ) (σ : Bool → J → J), (∀ y i, a y i < card J) ∧
    (∀ b : J → Fin 3 → ℕ, (∀ y, CycleLabelTest (e (τ y)) (b y) (b (τ y))) ↔ b = a) ∧
    (∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z) ∧ (∀ s y, σ s (σ s y) = y ∧ a (σ s y) 0 = a y 0 ∧
      a (σ s y) 1 = a (cond s (τ⁻¹ y) y) 2 ∧ (τ y = y → σ s y = y)) ∧ ∀ y, σ true (σ false y) = τ y := by
  have uq : ∀ a b : J → Fin 3 → ℕ, (∀ y, CycleLabelTest (e (τ y)) (a y) (a (τ y))) → (∀ y, CycleLabelTest (e (τ y)) (b y) (b (τ y))) →
      a = b := fun a b ha hb => by
    have k : ∀ a b : J → Fin 3 → ℕ, (∀ y, CycleLabelTest (e (τ y)) (a y) (a (τ y))) → (∀ y, CycleLabelTest (e (τ y)) (b y) (b (τ y))) →
        ∀ n y, a y 2 = n → b y 0 ≤ a y 0 := fun a b ha hb n => by
      induction n with
      | zero => intro y q; have := ha y; have := hb y; unfold CycleLabelTest at *; omega
      | succ n i => intro y q; have := ha y; have := hb y; have := i (τ y); unfold CycleLabelTest at *; omega
    have k0 : ∀ y, a y 0 = b y 0 := fun y => le_antisymm (k b a hb ha _ y rfl) (k a b ha hb _ y rfl)
    have k1 : ∀ n y, a y 1 = n → b y 1 = n := fun n => by
      induction n with
      | zero => exact τ.surjective.forall.2 fun y q => by
                  have := ha y; have := hb y; have := k0 y; unfold CycleLabelTest at *; omega
      | succ n i => exact τ.surjective.forall.2 fun y q => by
                      have := ha y; have := hb y; have := k0 y; have := i y; unfold CycleLabelTest at *; omega
    have k2 : ∀ n y, a y 2 = n → b y 2 = n := fun n => by
      induction n with
      | zero => intro y q; have := ha y; have := hb y; have := k0 y; unfold CycleLabelTest at *; omega
      | succ n i => intro y q; have := ha y; have := hb y; have := k0 y; have := i (τ y); unfold CycleLabelTest at *; omega
    ext y i; fin_cases i
    exacts [k0 y, (k1 _ y rfl).symm, (k2 _ y rfl).symm]
  choose l l1 l2 using fun y => exists_min_image {z | τ.SameCycle z y} e ⟨y, by simp; rfl⟩
  simp only [mem_filter, mem_univ, true_and] at l1 l2
  have l3 : ∀ y z, τ.SameCycle y z → l y = l z := fun y z h =>
    he (le_antisymm (l2 _ _ ((l1 z).trans h.symm)) (l2 _ _ ((l1 y).trans h)))
  let n := fun y => Function.minimalPeriod τ (l y)
  have n0 : ∀ y, 0 < n y := fun y => Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts _)
  choose p p1 p2 using fun y => show ∃ i < n y, τ^[i] (l y) = y from by
    obtain ⟨i, -, h⟩ := (l1 y).exists_pow_eq'
    exact ⟨_, Nat.mod_lt i (n0 y), Function.iterate_mod_minimalPeriod_eq.trans h⟩
  have l4 : ∀ y i, l (τ^[i] (l y)) = l y := fun y i => l3 _ _ (Equiv.Perm.sameCycle_pow_left.2 (l1 y))
  have p3 : ∀ y i, i ≤ n y → p (τ^[i] (l y)) = if i = n y then 0 else i := fun y i h => by
    have a := p1 (τ^[i] (l y)); have b := p2 (τ^[i] (l y))
    simp only [n, l4] at a b
    split_ifs with q
    · exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod a (n0 y)).1 (b.trans (q ▸ Function.iterate_minimalPeriod))
    · exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod a (h.lt_of_ne q)).1 b
  have inj : ∀ y z, l y = l z → p y = p z → y = z := fun y z a b => by rw [← p2 y, a, b, p2]
  have l5 : ∀ y, l (τ y) = l y := fun y => l3 _ _ (by simp; rfl)
  have n5 : ∀ y, n (τ y) = n y := fun y => congrArg (Function.minimalPeriod τ) (l5 y)
  have n4 : ∀ y i, n (τ^[i] (l y)) = n y := fun y i => congrArg (Function.minimalPeriod τ) (l4 y i)
  have p4 : ∀ y, p (τ y) = if p y + 1 = n y then 0 else p y + 1 := fun y => by
    rw [← p3 y _ (p1 y), Function.iterate_succ_apply', p2]
  have p5 : ∀ y, l y = y ↔ p y = 0 := fun y => ⟨fun h => by simpa [h] using p3 y 0 zero_le, fun h => by
    simpa [h] using p2 y⟩
  have ok : ∀ y, CycleLabelTest (e (τ y)) ![e (l y), p y, n y - 1 - p y] ![e (l (τ y)), p (τ y), n (τ y) - 1 - p (τ y)] := fun y => by
    have := p1 y; have := p4 y
    simp only [CycleLabelTest, Matrix.cons_val, Ne, he.eq_iff, p5, n5]
    exact ⟨l5 y, l2 _ _ (.refl ..), by split_ifs at this <;> omega⟩
  refine ⟨_, fun s y => τ^[n y - p y - cond s 0 1] (l y), fun y i => ?_, fun b => ⟨fun h => uq _ _ h ok, by
    rintro rfl; exact ok⟩, fun y z a b => inj y z (he a) b, fun s y => ?_, fun y => ?_⟩
  · have : n y ≤ card J := Function.minimalPeriod_le_card
    have := p1 y; fin_cases i <;> simp [h1] <;> omega
  · have a := p1 y
    have b := p3 y (n y - p y - cond s 0 1) (by omega)
    have c := p4 (τ⁻¹ y); have c' := n5 (τ⁻¹ y); have := p1 (τ⁻¹ y)
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at c c' this ⊢
    refine ⟨inj _ _ (by simp only [l4]) ?_, congrArg e (l4 ..), ?_, fun q => ?_⟩
    · rw [p3 _ _ (by omega), n4, b]; cases s <;> simp only [cond] <;> split_ifs <;> omega
    · cases s <;> simp only [cond, Matrix.cons_val] at b ⊢ <;> rw [b] <;> split_ifs at c ⊢ <;> omega
    · rw [(l1 y).eq_of_right q]; exact Function.iterate_fixed q _
  · have a := p1 y
    refine inj _ _ (by simp only [l4, l5]) ?_
    rw [p3 _ _ (by omega), n4, p3 _ _ (by omega), p4]; simp only [cond]; split_ifs <;> omega

def PrP {J T V : Type} (ac : J → Prop) (ro : J → F) (tg : J → T) (vl : J → V) : Prop := ∀ i, ac i →
  ∃ j, ac j ∧ tg i = tg j ∧ ro i ≠ ro j ∧ vl i = vl j ∧ ∀ k, ac k → tg i = tg k → k = i ∨ k = j
lemma pairCheckIndicator_eq {J Kt Kv : Type} (y : J × ((Bool ⊕ Kt) ⊕ Kv) → F) : PairCheckIndicator y = ind (PrP (fun j => y (j, .inl (.inl true)) = 1)
    (fun j => y (j, .inl (.inl false))) (fun j k => y (j, .inl (.inr k))) fun j k => y (j, .inr k)) := by
  refine ind_congr ⟨fun h i a => ?_, fun h => ⟨fun i a => ?_, fun i j m => ?_⟩⟩
  · obtain ⟨j, m, r, u⟩ := h.1 i a
    exact ⟨j, m.2.1, funext m.2.2, r, funext (h.2 i j m), fun k b e => u k ⟨a, b, congrFun e⟩⟩
  · obtain ⟨j, b, e, r, -, u⟩ := h i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
  · obtain ⟨k, -, -, -, v, u⟩ := h i m.1
    rcases u j m.2.1 (funext m.2.2) with rfl | rfl
    exacts [fun _ => rfl, congrFun v]
section
variable {J J' T T' V V' : Type} {ac : J → Prop} {ro : J → F} {tg : J → T} {vl : J → V}
lemma pairCheck_iff_of_involution (σ : J → J) (h : ∀ i, ac i → ac (σ i) ∧ ro i ≠ ro (σ i) ∧ ∀ k, ac k → (tg i = tg k ↔ k = i ∨ k = σ i)) :
    PrP ac ro tg vl ↔ ∀ i, ac i → vl i = vl (σ i) := by
  refine forall₂_congr fun i a => ⟨fun ⟨j, b, e, r, v, _⟩ => ?_, fun v => ⟨_, (h i a).1, ((h i a).2.2 _ (h i a).1).2
    (.inr rfl), (h i a).2.1, v, fun k b => ((h i a).2.2 k b).1⟩⟩
  rcases ((h i a).2.2 j b).1 e with rfl | rfl
  exacts [absurd rfl r, v]
lemma pairCheck_iff_forall_cover {ι : Type} {I : ι → Type} (e : ∀ κ, I κ → J) (he : ∀ κ, (e κ).Injective)
    (h1 : ∀ j, ac j → ∃ κ i, e κ i = j) (h2 : ∀ κ i κ' i', tg (e κ i) = tg (e κ' i') → κ = κ') :
    PrP ac ro tg vl ↔ ∀ κ, PrP (ac ∘ e κ) (ro ∘ e κ) (tg ∘ e κ) (vl ∘ e κ) := by
  refine ⟨fun h κ i a => ?_, fun h i a => ?_⟩
  · obtain ⟨j, b, t, r, v, u⟩ := h _ a
    obtain ⟨κ', j, rfl⟩ := h1 j b
    obtain rfl := h2 _ _ _ _ t
    exact ⟨j, b, t, r, v, fun k c t => (u _ c t).imp (he _ ·) (he _ ·)⟩
  · obtain ⟨κ, i, rfl⟩ := h1 i a
    obtain ⟨j, b, t, r, v, u⟩ := h κ i a
    refine ⟨_, b, t, r, v, fun k c t => ?_⟩
    obtain ⟨κ', k, rfl⟩ := h1 k c
    obtain rfl := h2 _ _ _ _ t
    exact (u k c t).imp (congrArg _) (congrArg _)
end

end
end AbcFoundations.Diagonal
