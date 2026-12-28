import FiniteFieldsCyclotomy.Algebra

/-!
# Primes, divisors, the totient sum, Möbius inversion, binomial coefficients
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind

universe u v

/-! ## Primes -/

/-- A prime number. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem Prime.pos {p : Nat} (h : Prime p) : 0 < p := Nat.lt_of_lt_of_le (by decide) h.1

/-- Every number from 2 on has a prime divisor. -/
theorem exists_prime_dvd {n : Nat} (h : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have : ∃ d, d ∣ n ∧ ¬ (d = 1 ∨ d = n) := by
        apply Classical.byContradiction
        intro hn
        exact hp ⟨h, fun d hd => Classical.byContradiction fun hne => hn ⟨d, hd, hne⟩⟩
      obtain ⟨d, hd, hne⟩ := this
      have hle := Nat.le_of_dvd (by omega) hd
      have h0 : d ≠ 0 := by
        rintro rfl
        have := Nat.eq_zero_of_zero_dvd hd
        omega
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

/-- A prime that does not divide `a` is coprime to `a`. -/
theorem Prime.gcd_eq_one {p a : Nat} (hp : Prime p) (h : ¬ p ∣ a) : Nat.gcd p a = 1 :=
  (hp.2 _ (Nat.gcd_dvd_left p a)).resolve_right fun e => h (e ▸ Nat.gcd_dvd_right p a)

/-- Euclid's lemma. -/
theorem Prime.dvd_mul {p a b : Nat} (hp : Prime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact .inl ha
  · exact .inr (Nat.Coprime.dvd_of_dvd_mul_left (hp.gcd_eq_one ha) h)

theorem Prime.dvd_pow {p a n : Nat} (hp : Prime p) (h : p ∣ a ^ n) : p ∣ a := by
  induction n with
  | zero =>
    rw [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.1
    omega
  | succ n ih => rw [Nat.pow_succ] at h; exact (hp.dvd_mul h).elim ih id

/-- The factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem dvd_fact : ∀ {n k : Nat}, 0 < k → k ≤ n → k ∣ fact n
  | 0, k, h, h' => by omega
  | n + 1, k, h, h' => by
    rw [fact]
    by_cases e : k = n + 1
    · exact e ▸ Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (dvd_fact h (by omega)) (Nat.dvd_mul_left _ _)

/-- An exponent is determined by the power. -/
theorem pow_inj_exp {q a b : Nat} (hq : 2 ≤ q) (h : q ^ a = q ^ b) : a = b := by
  rcases Nat.lt_trichotomy a b with hl | hl | hl
  · exact absurd h (Nat.ne_of_lt (Nat.pow_lt_pow_right (by omega) hl))
  · exact hl
  · exact absurd h.symm (Nat.ne_of_lt (Nat.pow_lt_pow_right (by omega) hl))

/-! ## Binomial coefficients -/

/-- The binomial coefficient, by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_eq_zero : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [choose, choose_eq_zero (Nat.lt_of_succ_lt_succ h), choose_eq_zero (Nat.lt_of_succ_lt h)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose, choose_self n, choose_eq_zero (Nat.lt_succ_self n)]

/-- `(k + 1) C(n + 1, k + 1) = (n + 1) C(n, k)`. -/
theorem succ_mul_choose : ∀ n k, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    have := succ_mul_choose n 0
    simp only [choose, choose_zero] at this ⊢
    omega
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose n k
    have h2 := succ_mul_choose n (k + 1)
    rw [choose, Nat.mul_add, h2, show k + 1 + 1 = (k + 1) + 1 from rfl, Nat.succ_mul, h1]
    simp only [choose]
    grind

/-- A prime divides the inner binomial coefficients of its row. -/
theorem Prime.dvd_choose {p k : Nat} (hp : Prime p) (h0 : 0 < k) (hk : k < p) : p ∣ choose p k := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine (hp.dvd_mul (a := j + 1) ?_).resolve_left fun h => ?_
  · rw [succ_mul_choose]; exact Nat.dvd_mul_right _ _
  · have := Nat.le_of_dvd (by omega) h
    omega

section Binomial

variable {R : Type u} [CommRing R]

/-- The partial sum of the binomial expansion of `(a + b) ^ n`. -/
def binomSum (a b : R) (n m : Nat) : R := lsum (List.range m) fun k => (choose n k : R) * a ^ k * b ^ (n - k)

theorem lsum_range_succ (m : Nat) (f : Nat → R) :
    lsum (List.range (m + 1)) f = lsum (List.range m) f + f m := by
  rw [List.range_succ, lsum_append, lsum_cons, lsum_nil, Semiring.add_zero]

theorem binomSum_succ (a b : R) (n m : Nat) (h : m ≤ n) :
    binomSum a b (n + 1) (m + 1) = a * binomSum a b n m + b * binomSum a b n (m + 1) := by
  induction m with
  | zero =>
    simp only [binomSum, lsum_range_succ, List.range_zero, lsum_nil, choose_zero, Nat.sub_zero]
    grind
  | succ m ih =>
    have e1 := lsum_range_succ (m + 1) fun k => (choose (n + 1) k : R) * a ^ k * b ^ (n + 1 - k)
    have e2 := lsum_range_succ (m + 1) fun k => (choose n k : R) * a ^ k * b ^ (n - k)
    have e3 := lsum_range_succ m fun k => (choose n k : R) * a ^ k * b ^ (n - k)
    have ih := ih (by omega)
    simp only [binomSum] at ih ⊢
    rw [e1, ih, e2, e3, choose, Semiring.natCast_add, show n + 1 - (m + 1) = (n - (m + 1)) + 1 by omega,
      show n - m = (n - (m + 1)) + 1 by omega]
    grind

/-- The binomial theorem. -/
theorem binomial (a b : R) (n : Nat) : (a + b) ^ n = binomSum a b n (n + 1) := by
  induction n with
  | zero =>
    simp only [binomSum, lsum_range_succ, List.range_zero, lsum_nil, choose_zero]
    grind
  | succ n ih =>
    have h := binomSum_succ a b n n (Nat.le_refl n)
    have e1 := lsum_range_succ (n + 1) fun k => (choose (n + 1) k : R) * a ^ k * b ^ (n + 1 - k)
    have e2 := lsum_range_succ n fun k => (choose n k : R) * a ^ k * b ^ (n - k)
    simp only [binomSum] at h ih ⊢
    rw [e1, h, Semiring.pow_succ, ih, e2, choose_self, choose_self, Nat.sub_self, Nat.sub_self]
    grind

/-- **Freshman's dream.** If `p` is prime and `p = 0` in the ring, then `(a + b)^p = a^p + b^p`. -/
theorem add_pow_char {p : Nat} (hp : Prime p) (h0 : (p : R) = 0) (a b : R) :
    (a + b) ^ p = a ^ p + b ^ p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.1; omega⟩
  rw [binomial, binomSum, lsum_range_succ, List.range_succ_eq_map, lsum_cons, lsum_map,
    lsum_eq_zero fun k hk => ?_, choose_self, choose_zero, Nat.sub_self]
  · grind
  · have hk := List.mem_range.1 hk
    obtain ⟨c, hc⟩ := hp.dvd_choose (Nat.succ_pos k) (by omega)
    simp only [hc, Semiring.natCast_mul, h0]
    grind

end Binomial

/-! ## Divisors -/

/-- The positive divisors of `n` in increasing order. The list is empty for `n = 0`. -/
def divisors (n : Nat) : List Nat := (List.range' 1 n).filter fun d => n % d == 0

theorem mem_divisors {n d : Nat} : d ∈ divisors n ↔ 0 < n ∧ d ∣ n := by
  rw [divisors, List.mem_filter, List.mem_range'_1, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h, hd⟩; exact ⟨by omega, hd⟩
  · rintro ⟨h, hd⟩
    have := Nat.le_of_dvd h hd
    have := Nat.pos_of_dvd_of_pos hd h
    exact ⟨by omega, hd⟩

theorem nodup_divisors (n : Nat) : (divisors n).Nodup := (List.nodup_range').filter _

/-- The divisors of `n` smaller than `n`. -/
def properDivisors (n : Nat) : List Nat := (divisors n).filter fun d => d != n

theorem mem_properDivisors {n d : Nat} : d ∈ properDivisors n ↔ d ∣ n ∧ d < n := by
  rw [properDivisors, List.mem_filter, mem_divisors, bne_iff_ne]
  constructor
  · rintro ⟨⟨h, hd⟩, hn⟩
    have := Nat.le_of_dvd h hd
    exact ⟨hd, by omega⟩
  · rintro ⟨hd, h⟩; exact ⟨⟨by omega, hd⟩, by omega⟩

theorem nodup_properDivisors (n : Nat) : (properDivisors n).Nodup := (nodup_divisors n).filter _

theorem divisors_perm {n : Nat} (h : 0 < n) : (divisors n).Perm (n :: properDivisors n) := by
  refine (List.perm_ext_iff_of_nodup (nodup_divisors n) (List.nodup_cons.2
    ⟨fun hm => absurd (mem_properDivisors.1 hm).2 (Nat.lt_irrefl n), nodup_properDivisors n⟩)).2 fun d => ?_
  rw [mem_divisors, List.mem_cons, mem_properDivisors]
  constructor
  · rintro ⟨_, hd⟩
    have := Nat.le_of_dvd h hd
    by_cases e : d = n
    · exact .inl e
    · exact .inr ⟨hd, by omega⟩
  · rintro (rfl | h')
    · exact ⟨h, Nat.dvd_refl _⟩
    · exact ⟨h, h'.1⟩

theorem nodup_map_inj {α : Type u} {β : Type v} {f : α → β} {l : List α} (h : l.Nodup)
    (hf : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2 fun x y hx hy => hf x y (.tail _ hx) (.tail _ hy)⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h.1 (hf b a (.tail _ hb) (.head _) e ▸ hb)

/-- The map `d ↦ n / d` permutes the divisors. -/
theorem divisors_flip (n : Nat) : ((divisors n).map fun d => n / d).Perm (divisors n) := by
  have hinv : ∀ {d}, d ∈ divisors n → n / (n / d) = d := fun hd => by
    have := mem_divisors.1 hd
    exact Nat.div_div_self this.2 (by omega)
  refine (List.perm_ext_iff_of_nodup (nodup_map_inj (nodup_divisors n) fun x y hx hy e => ?_)
    (nodup_divisors n)).2 fun d => ?_
  · rw [← hinv hx, e, hinv hy]
  · rw [List.mem_map]
    have key : ∀ {d}, d ∈ divisors n → n / d ∈ divisors n := fun hd =>
      mem_divisors.2 ⟨(mem_divisors.1 hd).1, Nat.div_dvd_of_dvd (mem_divisors.1 hd).2⟩
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ key hx, fun hd => ⟨n / d, key hd, hinv hd⟩⟩

/-- For a prime `p` the divisors of `p m` are the numbers `p d` with `d ∣ m`, and the divisors of `m`
that `p` does not divide. -/
theorem divisors_prime_mul {p m : Nat} (hp : Prime p) (hm : 0 < m) :
    (divisors (p * m)).Perm ((divisors m).map (fun d => p * d) ++ (divisors m).filter fun d => !decide (p ∣ d)) := by
  have hp0 := hp.pos
  refine (List.perm_ext_iff_of_nodup (nodup_divisors _) (List.nodup_append.2
    ⟨nodup_map_inj (nodup_divisors m) fun x y _ _ e => Nat.eq_of_mul_eq_mul_left hp0 e,
      (nodup_divisors m).filter _, ?_⟩)).2 fun d => ?_
  · rintro a ha b hb rfl
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
    have := (List.mem_filter.1 hb).2
    simp [Nat.dvd_mul_right] at this
  · rw [mem_divisors, List.mem_append, List.mem_map, List.mem_filter, mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      by_cases h : p ∣ d
      · obtain ⟨c, rfl⟩ := h
        exact .inl ⟨c, mem_divisors.2 ⟨hm, Nat.dvd_of_mul_dvd_mul_left hp0 hd⟩, rfl⟩
      · have : Nat.Coprime d p := (Nat.gcd_comm d p).trans (hp.gcd_eq_one h)
        exact .inr ⟨⟨hm, this.dvd_of_dvd_mul_left hd⟩, by simp [h]⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨h, _⟩)
      · exact ⟨Nat.mul_pos hp0 hm, Nat.mul_dvd_mul_left p (mem_divisors.1 hc).2⟩
      · exact ⟨Nat.mul_pos hp0 hm, Nat.dvd_trans h.2 (Nat.dvd_mul_left m p)⟩

/-! ## Euler's totient -/

/-- Euler's totient: how many of `1, …, n` are coprime to `n`. -/
def totient (n : Nat) : Nat := ((List.range' 1 n).filter fun k => Nat.gcd k n == 1).length

theorem totient_pos {n : Nat} (h : 0 < n) : 0 < totient n := by
  refine List.length_pos_of_mem (a := 1) (List.mem_filter.2 ⟨List.mem_range'_1.2 (by omega), ?_⟩)
  simp

/-- Counting a list by the value of a function. -/
theorem length_eq_lsum {α : Type u} {β : Type v} [DecidableEq β] (l : List α) (g : α → β) (m : List β)
    (hm : m.Nodup) (h : ∀ x, x ∈ l → g x ∈ m) :
    l.length = lsum m fun d => (l.filter fun x => g x == d).length := by
  induction l with
  | nil => exact (lsum_zero m).symm
  | cons a l ih =>
    have e : ∀ d, ((a :: l).filter fun x => g x == d).length =
        (if d = g a then 1 else 0) + (l.filter fun x => g x == d).length := by
      intro d
      by_cases hd : g a = d
      · rw [List.filter_cons_of_pos (by simp [hd]), List.length_cons]; simp [hd, Nat.add_comm]
      · have hd' : ¬ d = g a := fun h => hd h.symm
        rw [List.filter_cons_of_neg (by simp [hd])]; simp [hd']
    rw [lsum_congr fun d _ => e d]
    rw [lsum_add, ← ih fun x hx => h x (.tail _ hx), lsum_single hm (h a (.head _)) fun x _ hx => by simp [hx]]
    simp [Nat.add_comm]

/-- The numbers up to `n` with `gcd k n = n / d` are counted by the totient of `d`. -/
theorem length_gcd_eq {n d : Nat} (hn : 0 < n) (hd : d ∣ n) :
    ((List.range' 1 n).filter fun k => Nat.gcd k n == n / d).length = totient d := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right hn
  have he0 : 0 < e := Nat.pos_of_mul_pos_left hn
  rw [Nat.mul_div_cancel_left e hd0, totient,
    ← List.length_map (f := fun j => e * j) (as := (List.range' 1 d).filter fun k => Nat.gcd k d == 1)]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ((List.nodup_range').filter _)
    (nodup_map_inj ((List.nodup_range').filter _) fun x y _ _ h => Nat.eq_of_mul_eq_mul_left he0 h)).2
      fun k => ?_)
  simp only [List.mem_filter, List.mem_map, List.mem_range'_1, beq_iff_eq]
  constructor
  · rintro ⟨h, hg⟩
    obtain ⟨j, rfl⟩ : e ∣ k := hg ▸ Nat.gcd_dvd_left k _
    refine ⟨j, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le Nat.zero_lt_one h.1)
    · have : e * j ≤ e * d := by rw [Nat.mul_comm e d]; omega
      have := Nat.le_of_mul_le_mul_left this he0
      omega
    · rw [Nat.mul_comm d e, Nat.gcd_mul_left] at hg
      exact Nat.eq_of_mul_eq_mul_left he0 (hg.trans (Nat.mul_one e).symm)
  · rintro ⟨j, ⟨h, hg⟩, rfl⟩
    refine ⟨⟨Nat.mul_pos he0 h.1, ?_⟩, ?_⟩
    · have := Nat.mul_le_mul_left e (show j ≤ d by omega)
      rw [Nat.mul_comm d e]; omega
    · rw [Nat.mul_comm d e, Nat.gcd_mul_left, hg, Nat.mul_one]

/-- **Gauss.** The totients of the divisors of `n` add up to `n`. -/
theorem sum_totient (n : Nat) : lsum (divisors n) totient = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · have h1 := length_eq_lsum (List.range' 1 n) (fun k => Nat.gcd k n) (divisors n) (nodup_divisors n)
      fun x _ => mem_divisors.2 ⟨hn, Nat.gcd_dvd_right x n⟩
    rw [List.length_range', ← lsum_perm (divisors_flip n), lsum_map] at h1
    exact (h1.trans (lsum_congr fun d hd => length_gcd_eq hn (mem_divisors.1 hd).2)).symm

/-! ## The Möbius function -/

/-- The Möbius function, defined by `Σ_{d ∣ n} μ(d) = 0` for `n > 1`. The usual description by
prime factors is `mobius_one`, `mobius_mul_of_dvd` and `mobius_mul_of_not_dvd`. -/
def mobius (n : Nat) : Int :=
  if n = 1 then 1 else -lsum (properDivisors n).attach fun d => mobius d.1
termination_by n
decreasing_by exact (mem_properDivisors.1 d.2).2

theorem lsum_attach {α : Type u} {R : Type v} [Semiring R] (l : List α) (f : α → R) :
    lsum l.attach (fun x => f x.1) = lsum l f := by
  rw [← lsum_map l.attach Subtype.val f, List.attach_map_subtype_val]

theorem mobius_one : mobius 1 = 1 := by rw [mobius]; rfl

theorem mobius_rec {n : Nat} (h : n ≠ 1) : mobius n = -lsum (properDivisors n) mobius := by
  rw [mobius]
  simp only [h, ↓reduceIte]
  rw [lsum_attach (properDivisors n) mobius]

theorem lsum_divisors {R : Type u} [Semiring R] {n : Nat} (h : 0 < n) (f : Nat → R) :
    lsum (divisors n) f = f n + lsum (properDivisors n) f := lsum_perm (divisors_perm h) f

/-- `Σ_{d ∣ n} μ(d)` is 1 for `n = 1` and 0 for `n > 1`. -/
theorem sum_mobius {n : Nat} (h : 0 < n) : lsum (divisors n) mobius = if n = 1 then 1 else 0 := by
  by_cases e : n = 1
  · subst e
    rw [show divisors 1 = [1] from rfl, lsum_cons, lsum_nil, mobius_one]; rfl
  · rw [lsum_divisors h, mobius_rec e]
    simp only [e, ↓reduceIte]
    grind

theorem lsum_prime_mul {R : Type u} [Semiring R] {p m : Nat} (hp : Prime p) (hm : 0 < m) (f : Nat → R) :
    lsum (divisors (p * m)) f =
      lsum (divisors m) fun d => f (p * d) + if p ∣ d then 0 else f d := by
  rw [lsum_perm (divisors_prime_mul hp hm), lsum_append, lsum_map, lsum_filter, lsum_add]
  congr 1
  exact lsum_congr fun d _ => by by_cases h : p ∣ d <;> simp [h]

/-- `μ(p m) = 0` when `p ∣ m`, and `μ(p m) = -μ(m)` otherwise. -/
theorem mobius_prime_mul {p : Nat} (hp : Prime p) (m : Nat) (hm : 0 < m) :
    mobius (p * m) = if p ∣ m then 0 else -mobius m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    have h1 : p * m ≠ 1 := fun e => by
      have := Nat.mul_le_mul hp.1 hm
      omega
    have h2 := sum_mobius (Nat.mul_pos hp.pos hm)
    rw [lsum_prime_mul hp hm, lsum_divisors hm, lsum_eq_zero fun d hd => ?_] at h2
    · simp only [h1, ↓reduceIte] at h2
      by_cases h : p ∣ m <;> simp only [h, ↓reduceIte] at h2 ⊢ <;> grind
    · have hd := mem_properDivisors.1 hd
      rw [ih d hd.2 (Nat.pos_of_dvd_of_pos hd.1 hm)]
      by_cases h : p ∣ d <;> simp only [h, ↓reduceIte] <;> grind

/-- `μ` vanishes on `p m` when `p` divides `m`: numbers with a square factor. -/
theorem mobius_mul_of_dvd {p m : Nat} (hp : Prime p) (hm : 0 < m) (h : p ∣ m) : mobius (p * m) = 0 := by
  rw [mobius_prime_mul hp m hm]; simp only [h, ↓reduceIte]

/-- A new prime factor changes the sign of `μ`. -/
theorem mobius_mul_of_not_dvd {p m : Nat} (hp : Prime p) (hm : 0 < m) (h : ¬ p ∣ m) :
    mobius (p * m) = -mobius m := by
  rw [mobius_prime_mul hp m hm]; simp only [h, ↓reduceIte]

/-- **Möbius inversion** over the integers. -/
theorem mobius_inversion {f g : Nat → Int} {n : Nat} (hn : 0 < n)
    (h : ∀ m, m ∣ n → g m = lsum (divisors m) f) :
    f n = lsum (divisors n) fun d => mobius (n / d) * g d := by
  have h1 : (lsum (divisors n) fun d => mobius (n / d) * g d) =
      lsum (divisors n) fun d => lsum (divisors n) fun e => if e ∣ d then mobius (n / d) * f e else 0 := by
    refine lsum_congr fun d hd => ?_
    have hd := mem_divisors.1 hd
    have hd0 := Nat.pos_of_dvd_of_pos hd.2 hn
    have hp : (divisors d).Perm ((divisors n).filter fun e => decide (e ∣ d)) := by
      refine (List.perm_ext_iff_of_nodup (nodup_divisors d) ((nodup_divisors n).filter _)).2 fun e => ?_
      rw [List.mem_filter, mem_divisors, mem_divisors, decide_eq_true_iff]
      exact ⟨fun h => ⟨⟨hn, Nat.dvd_trans h.2 hd.2⟩, h.2⟩, fun h => ⟨hd0, h.2⟩⟩
    rw [h d hd.2, ← lsum_mul, lsum_perm hp, lsum_filter]
    exact lsum_congr fun e _ => by simp only [decide_eq_true_iff]
  have h2 : ∀ e, e ∈ divisors n →
      (lsum (divisors n) fun d => if e ∣ d then mobius (n / d) * f e else 0) = if e = n then f n else 0 := by
    intro e he
    have he := mem_divisors.1 he
    have he0 := Nat.pos_of_dvd_of_pos he.2 hn
    obtain ⟨m, rfl⟩ := he.2
    have hm0 : 0 < m := Nat.pos_of_mul_pos_left hn
    -- the divisors `d` with `e ∣ d ∣ e m` are the numbers `e m / c` with `c ∣ m`
    have hp : ((divisors (e * m)).filter fun d => decide (e ∣ d)).Perm ((divisors m).map fun c => e * m / c) := by
      have hdiv : ∀ c, c ∣ m → e * m / c = e * (m / c) := fun c hc => Nat.mul_div_assoc e hc
      refine (List.perm_ext_iff_of_nodup ((nodup_divisors _).filter _) (nodup_map_inj (nodup_divisors m)
        fun x y hx hy h => ?_)).2 fun d => ?_
      · have hx := mem_divisors.1 hx
        have hy := mem_divisors.1 hy
        rw [hdiv x hx.2, hdiv y hy.2] at h
        have h := Nat.eq_of_mul_eq_mul_left he0 h
        rw [← Nat.div_div_self hx.2 (by omega), h, Nat.div_div_self hy.2 (by omega)]
      · rw [List.mem_filter, mem_divisors, decide_eq_true_iff, List.mem_map]
        constructor
        · rintro ⟨⟨_, hd⟩, ⟨c, rfl⟩⟩
          have hc := Nat.dvd_of_mul_dvd_mul_left he0 hd
          refine ⟨m / c, mem_divisors.2 ⟨hm0, Nat.div_dvd_of_dvd hc⟩, ?_⟩
          rw [hdiv _ (Nat.div_dvd_of_dvd hc), Nat.div_div_self hc (by omega)]
        · rintro ⟨c, hc, rfl⟩
          have hc := (mem_divisors.1 hc).2
          rw [hdiv c hc]
          exact ⟨⟨hn, Nat.mul_dvd_mul_left e (Nat.div_dvd_of_dvd hc)⟩, Nat.dvd_mul_right _ _⟩
    have h3 : (lsum (divisors (e * m)) fun d => if e ∣ d then mobius (e * m / d) * f e else 0) =
        lsum ((divisors (e * m)).filter fun d => decide (e ∣ d)) fun d => f e * mobius (e * m / d) := by
      rw [lsum_filter]
      exact lsum_congr fun d _ => by simp only [decide_eq_true_iff, Int.mul_comm]
    rw [h3, lsum_perm hp, lsum_map, lsum_mul, lsum_congr (g := mobius) fun c hc => ?_, sum_mobius hm0]
    · by_cases hm : m = 1
      · subst hm; simp
      · have : e ≠ e * m := fun h => hm (Nat.eq_of_mul_eq_mul_left he0 (h.symm.trans (Nat.mul_one e).symm))
        simp only [hm, this, ↓reduceIte, Int.mul_zero]
    · have hc := mem_divisors.1 hc
      rw [Nat.div_div_self (Nat.dvd_trans hc.2 (Nat.dvd_mul_left m e)) (by omega)]
  rw [h1, lsum_comm, lsum_congr h2, lsum_single (nodup_divisors n) (mem_divisors.2 ⟨hn, Nat.dvd_refl n⟩)
    fun x _ hx => by simp [hx]]
  simp

/-! ## Greatest common divisors of the numbers `x^a - 1` -/

/-- In every commutative ring `x^{gcd(a, b)} - 1` is a combination of `x^a - 1` and `x^b - 1`. -/
theorem pow_gcd_sub_one {R : Type u} [CommRing R] (x : R) (a b : Nat) :
    ∃ u v : R, u * (x ^ a - 1) + v * (x ^ b - 1) = x ^ Nat.gcd a b - 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => exact ⟨0, 1, by rw [Nat.gcd_zero_left]; grind⟩
  | H1 a b _ ih =>
    obtain ⟨u, v, h⟩ := ih
    have hdiv : ∀ k, ∃ w : R, x ^ (a * k) - 1 = w * (x ^ a - 1) := by
      intro k
      induction k with
      | zero => exact ⟨0, by rw [Nat.mul_zero]; grind⟩
      | succ k ih =>
        obtain ⟨w, hw⟩ := ih
        refine ⟨x ^ a * w + 1, ?_⟩
        rw [Nat.mul_succ, Semiring.pow_add]
        grind
    obtain ⟨w, hw⟩ := hdiv (b / a)
    have hb : x ^ b = x ^ (a * (b / a)) * x ^ (b % a) := by
      rw [← Semiring.pow_add, Nat.div_add_mod]
    refine ⟨v - u * w * x ^ (b % a), u, ?_⟩
    rw [Nat.gcd_rec, ← h, hb]
    grind

theorem pow_sub_one_dvd {R : Type u} [CommRing R] (x : R) {a b : Nat} (h : a ∣ b) :
    ∃ w, x ^ b - 1 = (x ^ a - 1) * w := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact ⟨0, by rw [Nat.mul_zero]; grind⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨x ^ a * w + 1, ?_⟩
    rw [Nat.mul_succ, Semiring.pow_add]
    grind

end FiniteFieldsCyclotomy
