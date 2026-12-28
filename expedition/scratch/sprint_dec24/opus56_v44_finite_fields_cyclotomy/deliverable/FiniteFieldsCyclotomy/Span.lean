import FiniteFieldsCyclotomy.Cyclic

/-!
# Subrings of a finite division ring: sizes are powers

If `K` is a division ring inside a finite division ring `D` and `V ⊆ D` is closed under sums and under
left multiplication by `K`, then `|V|` is a power of `|K|`. The exponent is the dimension of `V`
over `K`. This one lemma gives the sizes of finite fields, of their subfields, and of the
centralisers in a finite division ring.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind

universe u v

section DivRing

variable {D : Type u} [DivRing D]

/-- The subset `S` contains `1` and is closed under sums, negatives, products and inverses. -/
structure IsSubfield (S : D → Prop) : Prop where
  one : S 1
  add : ∀ a b, S a → S b → S (a + b)
  neg : ∀ a, S a → S (-a)
  mul : ∀ a b, S a → S b → S (a * b)
  inv : ∀ a, S a → a ≠ 0 → S a⁻¹

namespace IsSubfield

variable {S : D → Prop} (h : IsSubfield S)
include h

theorem zero : S 0 := by
  have := h.add 1 (-1) h.one (h.neg 1 h.one)
  have e : (1 : D) + -1 = 0 := by grind
  rwa [e] at this

theorem sub {a b : D} (ha : S a) (hb : S b) : S (a - b) := by
  rw [Ring.sub_eq_add_neg]; exact h.add _ _ ha (h.neg _ hb)

theorem pow {a : D} (ha : S a) (n : Nat) : S (a ^ n) := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact h.one
  | succ n ih => rw [Semiring.pow_succ]; exact h.mul _ _ ih ha

theorem natCast (n : Nat) : S (n : D) := by
  induction n with
  | zero => rw [Semiring.natCast_zero]; exact h.zero
  | succ n ih => rw [Semiring.natCast_succ]; exact h.add _ _ ih h.one

end IsSubfield

theorem IsSubfield.univ : IsSubfield fun _ : D => True :=
  ⟨trivial, fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩

/-- `V` is closed under sums and under left multiplication by `K`, and contains `0`. -/
structure IsSubspace (K V : D → Prop) : Prop where
  zero : V 0
  add : ∀ a b, V a → V b → V (a + b)
  smul : ∀ c a, K c → V a → V (c * a)

theorem IsSubspace.sub {K V : D → Prop} (hK : IsSubfield K) (hV : IsSubspace K V) {a b : D} (ha : V a)
    (hb : V b) : V (a - b) := by
  have : a - b = a + (-1) * b := by grind
  rw [this]; exact hV.add _ _ ha (hV.smul _ _ (hK.neg _ hK.one) hb)

variable [Fintype D]

/-- **The size of a subspace is a power of the size of the scalars.** -/
theorem card_subspace {K V : D → Prop} (hK : IsSubfield K) (hV : IsSubspace K V) :
    ∃ d, card V = card K ^ d := by
  have key : ∀ m (W : D → Prop) k, IsSubspace K W → (∀ x, W x → V x) → card W = card K ^ k →
      card V - card W = m → ∃ d, card V = card K ^ d := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro W k hW hWV hk hm
      by_cases h : ∀ x, V x → W x
      · exact ⟨k, by rw [← hk]; exact card_congr fun x => ⟨h x, hWV x⟩⟩
      · obtain ⟨v, hv, hvW⟩ : ∃ v, V v ∧ ¬ W v := by
          apply Classical.byContradiction
          intro hn
          exact h fun x hx => Classical.byContradiction fun hw => hn ⟨x, hx, hw⟩
        let W' : D → Prop := fun x => ∃ w c, W w ∧ K c ∧ x = w + c * v
        have hW' : IsSubspace K W' := by
          refine ⟨⟨0, 0, hW.zero, hK.zero, by grind⟩, ?_, ?_⟩
          · rintro _ _ ⟨w, c, hw, hc, rfl⟩ ⟨w', c', hw', hc', rfl⟩
            exact ⟨w + w', c + c', hW.add _ _ hw hw', hK.add _ _ hc hc', by grind⟩
          · rintro b _ hb ⟨w, c, hw, hc, rfl⟩
            exact ⟨b * w, b * c, hW.smul _ _ hb hw, hK.mul _ _ hb hc, by grind⟩
        have hW'V : ∀ x, W' x → V x := by
          rintro _ ⟨w, c, hw, hc, rfl⟩
          exact hV.add _ _ (hWV w hw) (hV.smul _ _ hc hv)
        have hWW' : ∀ x, W x → W' x := fun x hx => ⟨x, 0, hx, hK.zero, by grind⟩
        have hvW' : W' v := ⟨0, 1, hW.zero, hK.one, by grind⟩
        have hinj : ∀ w c w' c', W w → K c → W w' → K c' → w + c * v = w' + c' * v → w = w' ∧ c = c' := by
          intro w c w' c' hw hc hw' hc' e
          have hcc : c = c' := by
            apply Classical.byContradiction
            intro hne
            have hd : c - c' ≠ 0 := fun e => hne (eq_of_sub_eq_zero e)
            have e1 : (c - c') * v = w' - w := by
              have : (c - c') * v = (w + c * v) - w - c' * v := by grind
              rw [this, e]; grind
            have e2 : v = (c - c')⁻¹ * (w' - w) := by
              rw [← e1, ← Semiring.mul_assoc, inv_mul hd, Semiring.one_mul]
            exact hvW (e2 ▸ hW.smul _ _ (hK.inv _ (hK.sub hc hc') hd) (hW.sub hK hw' hw))
          subst hcc
          refine ⟨?_, rfl⟩
          have : w = (w + c * v) - c * v := by grind
          rw [this, e]; grind
        have hcard : card W' = card K ^ (k + 1) := by
          obtain ⟨l, hl, el, ml⟩ := exists_list W
          obtain ⟨m, hm, em, mm⟩ := exists_list K
          rw [Nat.pow_succ, ← hk, ← el, ← em]
          rw [card_eq_length (l := l.flatMap fun w => m.map fun c => w + c * v)]
          · clear hl el ml
            induction l with
            | nil => simp
            | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons,
                Nat.succ_mul, Nat.add_comm]
          · refine List.pairwise_flatMap.2 ⟨fun w hw => ?_, ?_⟩
            · exact nodup_map_of_inj hm fun c c' hc hc' e =>
                (hinj w c w c' ((ml w).1 hw) ((mm c).1 hc) ((ml w).1 hw) ((mm c').1 hc') e).2
            · refine hl.imp_of_mem fun {w w'} hw hw' hne x hx y hy e => ?_
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
              obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hy
              exact hne (hinj w c w' c' ((ml w).1 hw) ((mm c).1 hc) ((ml w').1 hw') ((mm c').1 hc') e).1
          · intro x
            rw [List.mem_flatMap]
            constructor
            · rintro ⟨w, hw, h⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
              exact ⟨w, c, (ml w).1 hw, (mm c).1 hc, rfl⟩
            · rintro ⟨w, c, hw, hc, rfl⟩
              exact ⟨w, (ml w).2 hw, List.mem_map.2 ⟨c, (mm c).2 hc, rfl⟩⟩
        have h1 := card_lt hWW' hvW' hvW
        have h2 := card_mono hW'V
        exact ih _ (by omega) W' (k + 1) hW' hW'V hcard rfl
  refine key _ (fun x => x = 0) 0 ⟨rfl, fun a b ha hb => by rw [ha, hb]; exact Semiring.add_zero 0,
    fun c a _ ha => by rw [ha]; exact Semiring.mul_zero c⟩ (fun x hx => hx ▸ hV.zero) ?_ rfl
  rw [card_eq_one, Nat.pow_zero]

/-- The size of a division ring is a power of the size of each division ring inside it. -/
theorem size_eq_pow {K : D → Prop} (hK : IsSubfield K) : ∃ d, size D = card K ^ d := by
  have := card_subspace hK (V := fun _ => True)
    ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  rwa [card_univ] at this

theorem IsSubfield.card_ge_two {K : D → Prop} (hK : IsSubfield K) : 2 ≤ card K :=
  length_le_card (l := [0, 1]) (by simp [DivRing.one_ne_zero.symm]) fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hK.zero
    · exact List.mem_singleton.1 hx ▸ hK.one

/-! ## The characteristic -/

/-- Every nonzero element of a finite division ring has a power equal to 1. -/
theorem exists_pow_eq_one {a : D} (ha : a ≠ 0) : ∃ k, 0 < k ∧ a ^ k = 1 := by
  apply Classical.byContradiction
  intro hn
  have hinj : ∀ {i j : Nat}, i < j → a ^ i ≠ a ^ j := by
    intro i j hij e
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
    rw [Semiring.pow_add] at e
    exact hn ⟨k, by omega, (mul_left_cancel (pow_ne_zero ha i) ((Semiring.mul_one _).trans e)).symm⟩
  have h := length_le_card (s := fun _ : D => True) (l := (List.range (size D + 1)).map fun i => a ^ i)
    (nodup_map_of_inj List.nodup_range fun i j _ _ e => by
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd e (hinj h)
      · exact h
      · exact absurd e.symm (hinj h)) fun _ _ => trivial
  rw [List.length_map, List.length_range, card_univ] at h
  omega

/-- **A finite division ring has prime characteristic.** -/
theorem exists_char (D : Type u) [DivRing D] [Fintype D] : ∃ p, Prime p ∧ ((p : Nat) : D) = 0 := by
  have h1 : ∃ m, 0 < m ∧ ((m : Nat) : D) = 0 := by
    apply Classical.byContradiction
    intro hn
    have hinj : ∀ {i j : Nat}, i < j → (i : D) ≠ (j : D) := by
      intro i j hij e
      obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      rw [Semiring.natCast_add] at e
      exact hn ⟨k, by omega, (add_right_inj_of ((Semiring.add_zero _).trans e)).symm⟩
    have h := length_le_card (s := fun _ : D => True) (l := (List.range (size D + 1)).map fun i : Nat => (i : D))
      (nodup_map_of_inj List.nodup_range fun i j _ _ e => by
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact absurd e (hinj h)
        · exact h
        · exact absurd e.symm (hinj h)) fun _ _ => trivial
    rw [List.length_map, List.length_range, card_univ] at h
    omega
  obtain ⟨m, hm⟩ := h1
  obtain ⟨p, ⟨h0, hp⟩, hmin⟩ := exists_least (p := fun m => 0 < m ∧ ((m : Nat) : D) = 0) hm
  have h1 : p ≠ 1 := by
    rintro rfl
    rw [Semiring.natCast_one] at hp
    exact DivRing.one_ne_zero hp
  refine ⟨p, ⟨by omega, fun d hd => ?_⟩, hp⟩
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right h0
  have he0 : 0 < e := Nat.pos_of_mul_pos_left h0
  rw [Semiring.natCast_mul] at hp
  rcases mul_eq_zero_or hp with h | h
  · have := hmin d ⟨hd0, h⟩
    have : d * e ≤ d * 1 := by omega
    have := Nat.le_of_mul_le_mul_left this hd0
    have : e = 1 := by omega
    subst this
    exact .inr (Nat.mul_one d).symm
  · have := hmin e ⟨he0, h⟩
    have : d * e ≤ 1 * e := by omega
    have := Nat.le_of_mul_le_mul_right this he0
    exact .inl (by omega)

/-- In characteristic `p` the cast of `n` depends only on `n` modulo `p`. -/
theorem natCast_mod {R : Type u} [Ring R] {p : Nat} (h : ((p : Nat) : R) = 0) (n : Nat) :
    ((n % p : Nat) : R) = (n : R) := by
  have : (n : R) = ((p * (n / p) + n % p : Nat) : R) := by rw [Nat.div_add_mod]
  rw [this, Semiring.natCast_add, Semiring.natCast_mul, h]; grind

omit [Fintype D] in
theorem natCast_eq_zero_iff {p : Nat} (hp : Prime p) (h : ((p : Nat) : D) = 0) (n : Nat) :
    ((n : Nat) : D) = 0 ↔ p ∣ n := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hd
    have hc : Nat.gcd p n = 1 := hp.gcd_eq_one hd
    -- `1` is a combination of `p` and `n`
    have key : ∀ a b : Nat, ((a : Nat) : D) = 0 → ((b : Nat) : D) = 0 → ((Nat.gcd a b : Nat) : D) = 0 := by
      intro a b
      induction a, b using Nat.gcd.induction with
      | H0 b => intro _ hb; rw [Nat.gcd_zero_left]; exact hb
      | H1 a b _ ih =>
        intro ha hb
        rw [Nat.gcd_rec]
        exact ih (by rw [natCast_mod ha]; exact hb) ha
    have := key p n h hn
    rw [hc, Semiring.natCast_one] at this
    exact DivRing.one_ne_zero this
  · rintro ⟨c, rfl⟩; rw [Semiring.natCast_mul, h, Semiring.zero_mul]

/-- The multiples of `1`. -/
def primeSubfield (D : Type u) [DivRing D] : D → Prop := fun x => ∃ n : Nat, x = (n : D)

theorem primeSubfield_isSubfield : IsSubfield (primeSubfield D) := by
  obtain ⟨p, hp, h0⟩ := exists_char D
  have hmul : ∀ a b, primeSubfield D a → primeSubfield D b → primeSubfield D (a * b) := by
    rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩; exact ⟨n * m, (Semiring.natCast_mul n m).symm⟩
  refine ⟨⟨1, Semiring.natCast_one.symm⟩, ?_, ?_, hmul, ?_⟩
  · rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩; exact ⟨n + m, (Semiring.natCast_add n m).symm⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨(p - 1) * n, ?_⟩
    have h1 : ((p - 1 : Nat) : D) = -1 := by
      have h2 : ((p - 1 + 1 : Nat) : D) = 0 := by rw [Nat.sub_add_cancel hp.pos]; exact h0
      rw [Semiring.natCast_add, Semiring.natCast_one] at h2
      have : ((p - 1 : Nat) : D) = ((p - 1 : Nat) : D) + 1 - 1 := by grind
      rw [this, h2]; grind
    rw [Semiring.natCast_mul, h1]; grind
  · rintro a ha h
    obtain ⟨k, hk, e⟩ := exists_pow_eq_one h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hpow : ∀ j : Nat, primeSubfield D (a ^ j) := by
      intro j
      induction j with
      | zero => exact ⟨1, by rw [Semiring.pow_zero, Semiring.natCast_one]⟩
      | succ j ih => rw [Semiring.pow_succ]; exact hmul _ _ ih ha
    have : a⁻¹ = a ^ j := by
      refine mul_left_cancel h ((DivRing.mul_inv a h).trans ?_)
      rw [← e, Nat.add_comm, Semiring.pow_add, Semiring.pow_one]
    rw [this]; exact hpow j

/-- The multiples of `1` form a field with `p` elements. -/
theorem card_primeSubfield {p : Nat} (hp : Prime p) (h0 : ((p : Nat) : D) = 0) : card (primeSubfield D) = p := by
  rw [card_eq_length (l := (List.range p).map fun n : Nat => (n : D)), List.length_map, List.length_range]
  · refine nodup_map_of_inj List.nodup_range fun i j hi hj e => ?_
    have hi := List.mem_range.1 hi
    have hj := List.mem_range.1 hj
    have key : ∀ {i j : Nat}, i ≤ j → j < p → (i : D) = (j : D) → i = j := by
      intro i j hij hj e
      obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      rw [Semiring.natCast_add] at e
      have := (natCast_eq_zero_iff hp h0 k).1 (add_right_inj_of ((Semiring.add_zero _).trans e)).symm
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
    rcases Nat.le_total i j with h | h
    · exact key h hj e
    · exact (key h hi e.symm).symm
  · intro x
    constructor
    · intro h
      obtain ⟨n, _, rfl⟩ := List.mem_map.1 h
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact List.mem_map.2 ⟨n % p, List.mem_range.2 (Nat.mod_lt _ hp.pos), natCast_mod h0 n⟩

/-- **A finite division ring has `p^n` elements** for a prime `p` with `p = 0` in the ring. -/
theorem size_eq_prime_pow (D : Type u) [DivRing D] [Fintype D] :
    ∃ p n, Prime p ∧ 0 < n ∧ size D = p ^ n ∧ ((p : Nat) : D) = 0 := by
  obtain ⟨p, hp, h0⟩ := exists_char D
  obtain ⟨n, hn⟩ := size_eq_pow (primeSubfield_isSubfield (D := D))
  rw [card_primeSubfield hp h0] at hn
  refine ⟨p, n, hp, Nat.pos_of_ne_zero ?_, hn, h0⟩
  rintro rfl
  have := (IsSubfield.univ (D := D)).card_ge_two
  rw [card_univ, hn, Nat.pow_zero] at this
  omega

/-- The exponent in `|D| = p^n` belongs to the characteristic `p`. -/
theorem char_of_size {p n : Nat} (hp : Prime p) (hn : size D = p ^ n) : ((p : Nat) : D) = 0 := by
  obtain ⟨r, m, hr, hm, e, h0⟩ := size_eq_prime_pow D
  have : r ∣ p ^ n := by
    rw [← hn, e]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  rcases hp.2 r (hr.dvd_pow this) with h | h
  · have := hr.1; omega
  · exact h ▸ h0

end DivRing

end FiniteFieldsCyclotomy
