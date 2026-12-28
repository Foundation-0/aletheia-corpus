import FiniteFieldsCyclotomy.Span

/-!
# The Frobenius map and the subfields of a finite field
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind Poly

universe u v

section Ring

variable {R : Type u} [CommRing R]

/-- The iterated freshman's dream: `(a + b)^(p^k) = a^(p^k) + b^(p^k)`. -/
theorem add_pow_char_iter {p : Nat} (hp : Prime p) (h0 : (p : R) = 0) (k : Nat) (a b : R) :
    (a + b) ^ p ^ k = a ^ p ^ k + b ^ p ^ k := by
  induction k with
  | zero => rw [Nat.pow_zero]; grind
  | succ k ih => rw [Nat.pow_succ, pow_mul_eq, ih, add_pow_char hp h0, ← pow_mul_eq, ← pow_mul_eq]

/-- The map `a ↦ a^(p^k)` is a ring homomorphism in characteristic `p`. -/
def frob {p : Nat} (hp : Prime p) (h0 : (p : R) = 0) (k : Nat) : Hom R R where
  toFun a := a ^ p ^ k
  map_add := add_pow_char_iter hp h0 k
  map_mul a b := CommSemiring.mul_pow a b _
  map_one := one_pow_eq _

/-- `Frob^(j + k)` is `Frob^k` after `Frob^j`. -/
theorem frob_add {p : Nat} (hp : Prime p) (h0 : (p : R) = 0) (j k : Nat) (a : R) :
    frob hp h0 (j + k) a = frob hp h0 k (frob hp h0 j a) := by
  show a ^ p ^ (j + k) = (a ^ p ^ j) ^ p ^ k
  rw [Nat.pow_add, pow_mul_eq]

theorem sub_pow_dvd (a b : R) (n : Nat) : ∃ w, a ^ n - b ^ n = (a - b) * w := by
  induction n with
  | zero => exact ⟨0, by grind⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w * a + b ^ n, ?_⟩
    have : a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + b ^ n * (a - b) := by grind
    rw [this, hw]; grind

/-- `x^Q - x` divides `x^(Q^j) - x`. -/
theorem pow_pow_sub_dvd (x : R) (Q j : Nat) : ∃ w, x ^ Q ^ j - x = (x ^ Q - x) * w := by
  induction j with
  | zero => exact ⟨0, by rw [Nat.pow_zero]; grind⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨v, hv⟩ := sub_pow_dvd (x ^ Q ^ j) x Q
    refine ⟨w * v + 1, ?_⟩
    rw [Nat.pow_succ, pow_mul_eq]
    rw [hw] at hv
    grind

end Ring

section Field

variable {F : Type u} [Fld F] [Fintype F]

/-- An injective map from a finite type to itself is surjective. -/
theorem surj_of_inj {α : Type u} [Fintype α] {f : α → α} (hf : ∀ a b, f a = f b → a = b) (b : α) :
    ∃ a, f a = b := by
  have h := subset_of_length_le (l := (Fintype.elems (α := α)).map f)
    (nodup_map_of_inj Fintype.nodup fun a b _ _ => hf a b) (fun x _ => Fintype.complete x)
    (by rw [List.length_map]; exact Nat.le_refl _) b (Fintype.complete b)
  obtain ⟨a, _, e⟩ := List.mem_map.1 h
  exact ⟨a, e⟩

/-- **Every power of the Frobenius map is an automorphism** of a finite field. -/
theorem frob_bijective {p : Nat} (hp : Prime p) (h0 : (p : F) = 0) (k : Nat) :
    (∀ a b, frob hp h0 k a = frob hp h0 k b → a = b) ∧ ∀ b, ∃ a, frob hp h0 k a = b :=
  have hi : ∀ a b, frob hp h0 k a = frob hp h0 k b → a = b :=
    fun _ _ => (frob hp h0 k).injective DivRing.one_ne_zero
  ⟨hi, surj_of_inj hi⟩

/-- On a field with `p^n` elements `Frob^n` is the identity. -/
theorem frob_n {p n : Nat} (hp : Prime p) (h0 : (p : F) = 0) (hn : size F = p ^ n) (a : F) :
    frob hp h0 n a = a := by
  show a ^ p ^ n = a
  rw [← hn, pow_size]

/-- The elements fixed by `Frob^k`: those with `a^(p^k) = a`. -/
def Fixed (F : Type u) [Fld F] (p k : Nat) : F → Prop := fun a => a ^ p ^ k = a

omit [Fintype F] in
/-- The elements fixed by `Frob^k` form a subfield. -/
theorem fixed_isSubfield {p : Nat} (hp : Prime p) (h0 : (p : F) = 0) (k : Nat) : IsSubfield (Fixed F p k) := by
  let φ := frob hp h0 k
  refine ⟨φ.map_one, fun a b ha hb => (φ.map_add a b).trans (by rw [show φ a = a from ha, show φ b = b from hb]),
    fun a ha => (φ.map_neg a).trans (by rw [show φ a = a from ha]),
    fun a b ha hb => (φ.map_mul a b).trans (by rw [show φ a = a from ha, show φ b = b from hb]),
    fun a ha h => ?_⟩
  refine eq_inv_of_mul (a := a) (b := φ a⁻¹) ?_
  have := φ.map_mul a a⁻¹
  rw [DivRing.mul_inv a h, φ.map_one, show φ a = a from ha] at this
  exact this.symm

omit [Fintype F] in
theorem fixed_mono {p m k : Nat} (h : m ∣ k) {a : F} (ha : Fixed F p m a) : Fixed F p k a := by
  obtain ⟨j, rfl⟩ := h
  obtain ⟨w, hw⟩ := pow_pow_sub_dvd a (p ^ m) j
  have ha : a ^ p ^ m = a := ha
  show a ^ p ^ (m * j) = a
  rw [ha] at hw
  rw [Nat.pow_mul]
  apply eq_of_sub_eq_zero
  rw [hw]; grind

omit [Fintype F] in
/-- `x^Q - x` is monic of degree `Q` for `Q ≥ 2`. -/
theorem monicOf_X_pow_sub_X {R : Type u} [CommRing R] {Q : Nat} (h : 2 ≤ Q) : MonicOf (X ^ Q - X : Poly R) Q :=
  monicOf_X_pow_sub (monicOf_X.2.mono h)

/-- At most `Q` elements satisfy `a^Q = a`. -/
theorem card_pow_eq_le {Q : Nat} (h : 2 ≤ Q) : card (fun a : F => a ^ Q = a) ≤ Q := by
  obtain ⟨l, hl, e, ml⟩ := exists_list fun a : F => a ^ Q = a
  have hm := monicOf_X_pow_sub_X (R := F) h
  rw [← e]
  refine roots_length_le (hm.ne_zero DivRing.one_ne_zero) hm.2 hl fun a ha => ?_
  rw [Hom.map_sub, Hom.map_pow, eval_X, (ml a).1 ha]; grind

theorem two_le_pow {p k : Nat} (hp : 2 ≤ p) (hk : 0 < k) : 2 ≤ p ^ k :=
  Nat.le_trans hp (Nat.le_trans (Nat.le_of_eq (Nat.pow_one p).symm) (Nat.pow_le_pow_right (by omega) hk))

/-- For `m ∣ n` the field with `p^n` elements has exactly `p^m` elements fixed by `Frob^m`. -/
theorem card_fixed_of_dvd {p n m : Nat} (hp : Prime p) (hn : size F = p ^ n) (hn0 : 0 < n) (h : m ∣ n) :
    card (Fixed F p m) = p ^ m := by
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos h hn0
  have h2 := two_le_pow hp.1 hm0
  refine Nat.le_antisymm (card_pow_eq_le h2) ?_
  obtain ⟨j, rfl⟩ := h
  obtain ⟨G, hG⟩ := pow_pow_sub_dvd (X : Poly F) (p ^ m) j
  rw [← Nat.pow_mul] at hG
  have m1 := monicOf_X_pow_sub_X (R := F) h2
  have m2 := monicOf_X_pow_sub_X (R := F) (two_le_pow hp.1 hn0)
  have h01 := m1.ne_zero DivRing.one_ne_zero
  have h02 := m2.ne_zero DivRing.one_ne_zero
  have hG0 : G ≠ 0 := by rintro rfl; exact h02 (hG.trans (Semiring.mul_zero _))
  have hd := deg_mul h01 hG0
  rw [← hG, m1.deg_eq, m2.deg_eq] at hd
  -- the elements that are not fixed are roots of the cofactor `G`
  obtain ⟨l, hl, e, ml⟩ := exists_list fun a : F => ¬ Fixed F p m a
  have h3 := roots_length_le hG0 (deg_spec hG0).2 hl fun a ha => by
    have h4 : eval a (X ^ p ^ (m * j) - X) = 0 := by
      rw [Hom.map_sub, Hom.map_pow, eval_X, ← hn, pow_size]; grind
    rw [hG, Hom.map_mul, Hom.map_sub, Hom.map_pow, eval_X] at h4
    exact (mul_eq_zero_or h4).resolve_left fun h5 => (ml a).1 ha (eq_of_sub_eq_zero h5)
  have h4 := card_compl (Fixed F p m)
  omega

/-- If a subfield with `p^m` elements lies in the elements fixed by `Frob^k`, then `m ∣ k`. -/
theorem dvd_of_fixed {p m k : Nat} (hp : Prime p) {S : F → Prop} (hm : 0 < m)
    (hc : card S = p ^ m) (hS : ∀ a, S a → Fixed F p m a) (hk : ∀ a, S a → Fixed F p k a) : m ∣ k := by
  apply Nat.dvd_of_mod_eq_zero
  apply Classical.byContradiction
  intro h0
  have h1 : ∀ a, S a → a ^ p ^ (k % m) = a := fun a ha => by
    have h2 : a ^ p ^ (m * (k / m)) = a := fixed_mono (Nat.dvd_mul_right m (k / m)) (hS a ha)
    have h3 : a ^ p ^ k = a := hk a ha
    rw [← Nat.div_add_mod k m, Nat.pow_add, pow_mul_eq, h2] at h3
    exact h3
  have h4 := card_mono (s := S) (t := fun a => a ^ p ^ (k % m) = a) h1
  have h5 := card_pow_eq_le (F := F) (two_le_pow hp.1 (Nat.pos_of_ne_zero h0))
  have h6 : p ^ (k % m) < p ^ m := Nat.pow_lt_pow_right hp.1 (Nat.mod_lt k hm)
  omega

/-- **Every subfield** of a field with `p^n` elements has `p^m` elements for a divisor `m` of `n`, and it
consists of the elements fixed by `Frob^m`. -/
theorem subfield_eq_fixed {p n : Nat} (hp : Prime p) (hn : size F = p ^ n) {S : F → Prop}
    (hS : IsSubfield S) : ∃ m, m ∣ n ∧ card S = p ^ m ∧ ∀ a, S a ↔ Fixed F p m a := by
  have h0 := char_of_size hp hn
  have hK := primeSubfield_isSubfield (D := F)
  obtain ⟨m, hm⟩ := card_subspace hK (V := S) ⟨hS.zero, hS.add, fun c a ⟨k, hc⟩ ha =>
    hc ▸ hS.mul _ _ (hS.natCast k) ha⟩
  rw [card_primeSubfield hp h0] at hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    have := hS.card_ge_two
    rw [hm, e, Nat.pow_zero] at this
    omega
  have hf : ∀ a, S a → Fixed F p m a := by
    intro a ha
    by_cases h : a = 0
    · subst h; exact zero_pow_eq (Nat.pow_pos hp.pos)
    · obtain ⟨l, hl, e, ml⟩ := exists_list fun a => S a ∧ a ≠ 0
      have h1 := pow_length_eq_one hl (fun a ha => ((ml a).1 ha).2)
        (fun a b ha hb => (ml _).2 ⟨hS.mul _ _ ((ml a).1 ha).1 ((ml b).1 hb).1,
          mul_ne_zero ((ml a).1 ha).2 ((ml b).1 hb).2⟩) ((ml a).2 ⟨ha, h⟩)
      have h2 : l.length + 1 = p ^ m := by rw [e, card_erase hS.zero, hm]
      show a ^ p ^ m = a
      rw [← h2, Semiring.pow_succ, h1, Semiring.one_mul]
  refine ⟨m, dvd_of_fixed hp hm0 hm hf fun a _ => frob_n hp h0 hn a, hm, fun a => ⟨hf a, ?_⟩⟩
  exact eq_of_card_le hf (hm ▸ card_pow_eq_le (two_le_pow hp.1 hm0)) a

/-- **The fixed field of `Frob^k`** in a field with `p^n` elements has `p^gcd(k, n)` elements. -/
theorem card_fixed {p n : Nat} (hp : Prime p) (hn : size F = p ^ n) (hn0 : 0 < n) (k : Nat) :
    card (Fixed F p k) = p ^ Nat.gcd k n := by
  have h0 := char_of_size hp hn
  obtain ⟨m, hmn, hc, hf⟩ := subfield_eq_fixed hp hn (fixed_isSubfield hp h0 k)
  have hm0 := Nat.pos_of_dvd_of_pos hmn hn0
  have hmk : m ∣ k := dvd_of_fixed hp hm0 hc (fun a => (hf a).1) fun a h => h
  have h1 := card_fixed_of_dvd hp hn hn0 (Nat.gcd_dvd_right k n)
  have h2 := card_mono (s := Fixed F p (Nat.gcd k n)) (t := Fixed F p k) fun a =>
    fixed_mono (Nat.gcd_dvd_left k n)
  rw [h1, hc] at h2
  have h3 := (Nat.pow_le_pow_iff_right hp.1).1 h2
  have h4 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right k hn0) (Nat.dvd_gcd hmk hmn)
  rw [hc, Nat.le_antisymm h4 h3]

/-- The fixed field of `Frob^k` has `p^k` elements exactly when `k ∣ n`. -/
theorem card_fixed_iff {p n : Nat} (hp : Prime p) (hn : size F = p ^ n) (hn0 : 0 < n) (k : Nat) :
    card (Fixed F p k) = p ^ k ↔ k ∣ n := by
  rw [card_fixed hp hn hn0]
  constructor
  · intro h; rw [← pow_inj_exp hp.1 h]; exact Nat.gcd_dvd_right k n
  · intro h; rw [Nat.gcd_eq_left h]

/-- For divisors `m`, `k` of `n`: inclusion of the fixed fields is divisibility. -/
theorem fixed_subset_iff {p n m k : Nat} (hp : Prime p) (hn : size F = p ^ n) (hn0 : 0 < n) (hm : m ∣ n) :
    (∀ a, Fixed F p m a → Fixed F p k a) ↔ m ∣ k :=
  ⟨fun h => dvd_of_fixed hp (Nat.pos_of_dvd_of_pos hm hn0) (card_fixed_of_dvd hp hn hn0 hm) (fun _ h => h) h,
    fun h _ => fixed_mono h⟩

/-- **The subfields of a field with `p^n` elements correspond to the divisors of `n`.** The divisor
`m` goes to the field fixed by `Frob^m`, which has `p^m` elements; every subfield arises from exactly
one divisor; and inclusion of subfields is divisibility. -/
theorem subfield_lattice {p n : Nat} (hp : Prime p) (hn : size F = p ^ n) (hn0 : 0 < n) :
    (∀ m, m ∣ n → IsSubfield (Fixed F p m) ∧ card (Fixed F p m) = p ^ m) ∧
    (∀ S : F → Prop, IsSubfield S → ∃ m, (m ∣ n ∧ ∀ a, S a ↔ Fixed F p m a) ∧
      ∀ k, k ∣ n → (∀ a, S a ↔ Fixed F p k a) → k = m) ∧
    (∀ m k, m ∣ n → k ∣ n → ((∀ a, Fixed F p m a → Fixed F p k a) ↔ m ∣ k)) := by
  refine ⟨fun m hm => ⟨fixed_isSubfield hp (char_of_size hp hn) m, card_fixed_of_dvd hp hn hn0 hm⟩,
    fun S hS => ?_, fun m k hm _ => fixed_subset_iff hp hn hn0 hm⟩
  obtain ⟨m, hm, _, hf⟩ := subfield_eq_fixed hp hn hS
  refine ⟨m, ⟨hm, hf⟩, fun k hk hf' => Nat.dvd_antisymm ?_ ?_⟩
  · exact (fixed_subset_iff hp hn hn0 hk).1 fun a h => (hf a).1 ((hf' a).2 h)
  · exact (fixed_subset_iff hp hn hn0 hm).1 fun a h => (hf' a).1 ((hf a).2 h)

/-- The intersection of the fixed fields of `Frob^m` and `Frob^k` is the fixed field of `Frob^gcd(m, k)`. -/
theorem fixed_inter {p n : Nat} (hp : Prime p) (hn : size F = p ^ n) (hn0 : 0 < n) (m k : Nat) (a : F) :
    Fixed F p m a ∧ Fixed F p k a ↔ Fixed F p (Nat.gcd m k) a := by
  constructor
  · intro h
    have h0 := char_of_size hp hn
    have h1 := fixed_isSubfield hp h0 m
    have h2 := fixed_isSubfield hp h0 k
    obtain ⟨j, hj, hc, hf⟩ := subfield_eq_fixed hp hn (S := fun a => Fixed F p m a ∧ Fixed F p k a)
      ⟨⟨h1.one, h2.one⟩, fun a b ha hb => ⟨h1.add a b ha.1 hb.1, h2.add a b ha.2 hb.2⟩,
        fun a ha => ⟨h1.neg a ha.1, h2.neg a ha.2⟩,
        fun a b ha hb => ⟨h1.mul a b ha.1 hb.1, h2.mul a b ha.2 hb.2⟩,
        fun a ha h => ⟨h1.inv a ha.1 h, h2.inv a ha.2 h⟩⟩
    have hj0 := Nat.pos_of_dvd_of_pos hj hn0
    have e1 : j ∣ m := dvd_of_fixed hp hj0 hc (fun a => (hf a).1) fun a h => h.1
    have e2 : j ∣ k := dvd_of_fixed hp hj0 hc (fun a => (hf a).1) fun a h => h.2
    exact fixed_mono (Nat.dvd_gcd e1 e2) ((hf a).1 h)
  · intro h
    exact ⟨fixed_mono (Nat.gcd_dvd_left m k) h, fixed_mono (Nat.gcd_dvd_right m k) h⟩

end Field

end FiniteFieldsCyclotomy
