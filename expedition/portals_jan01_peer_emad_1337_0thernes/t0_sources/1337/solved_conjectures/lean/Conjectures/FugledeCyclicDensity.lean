import Conjectures.FugledeCyclicDensity.Transfer
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Divisors

/-!
# Common tiling complements above density one thirtieth

Two nonempty sets `A`, `B` of residues modulo `N` form a spectral pair when they have the same
size `m` and the matrix `M` with entries `exp (2 π i x y / N)`, for `x ∈ A` and `y ∈ B`,
satisfies `M Mᴴ = m I`. A common complement of `B` is a set `T` such that every residue is
uniquely a sum of an element of `A` and an element of `T`, for every `A` that forms a spectral
pair with `B`.

Let `B` belong to at least one spectral pair, and write `m` for its size.

* `common_complement_of_density`: if `N < 30 * m`, then `B` has a common complement.
* `common_complement_of_index`: the same holds if `N = 3 * 2 ^ a * m` or `N = 4 * 3 ^ a * m`.
* `card_dvd_of_density`: if `N < 30 * m`, then `m` divides `N`.
* `small_prime_two`, `small_prime_three`: the two inductive assertions at the primes two and
  three.
* `odd_prime_reduction`: the reduction at an odd prime, due to Uyar (Proposition 7 under his
  condition (5)), proved here as well.

All results are unconditional.
-/

namespace FugledeCyclicDensity

open Finset Matrix

/-- The matrix `exp (2 π i x y / N)` with rows indexed by `A` and columns indexed by `B`. -/
noncomputable def charMatrix {N : ℕ} (A B : Finset (ZMod N)) : Matrix A B ℂ :=
  fun x y => Complex.exp (2 * Real.pi * Complex.I * ((x : ZMod N).val * (y : ZMod N).val) / N)

/-- Two nonempty sets of the same size `m` whose character matrix satisfies `M Mᴴ = m I`. -/
def SpectralPair {N : ℕ} (A B : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ A.card = B.card ∧
    charMatrix A B * (charMatrix A B)ᴴ = (B.card : ℂ) • (1 : Matrix A A ℂ)

/-- Every element of `ZMod N` has a unique representation `a + t` with `a ∈ A`, `t ∈ T`. -/
def Tiles {N : ℕ} (A T : Finset (ZMod N)) : Prop :=
  ∀ g : ZMod N, ∃! q : ZMod N × ZMod N, q.1 ∈ A ∧ q.2 ∈ T ∧ q.1 + q.2 = g

/-- `T` tiles the group with every partner of `B`. -/
def CommonComplement {N : ℕ} (B T : Finset (ZMod N)) : Prop :=
  ∀ A, SpectralPair A B → Tiles A T

section Bridge

variable {N : ℕ} [NeZero N] {A B T : Finset (ZMod N)}

lemma charMatrix_apply (x : A) (y : B) :
    charMatrix A B x y = ZMod.stdAddChar ((x : ZMod N) * (y : ZMod N)) := by
  have h1 : (x : ZMod N) * (y : ZMod N) =
      ((((x : ZMod N).val * (y : ZMod N).val : ℕ) : ℤ) : ZMod N) := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1, ZMod.stdAddChar_coe, charMatrix]
  push_cast
  rfl

lemma gram_apply (x x' : A) :
    (charMatrix A B * (charMatrix A B)ᴴ) x x' =
      ∑ b ∈ B, (ZMod.stdAddChar (((x : ZMod N) - (x' : ZMod N)) * b) : ℂ) := by
  rw [mul_apply, ← sum_coe_sort B]
  refine sum_congr rfl fun y _ => ?_
  rw [conjTranspose_apply, charMatrix_apply, charMatrix_apply, sub_mul, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  rfl

lemma spectralPair_iff : SpectralPair A B ↔ B.Nonempty ∧ PairZ N A B := by
  constructor
  · rintro ⟨-, h2, h3, h4⟩
    refine ⟨h2, h3, fun a ha a' ha' hne => ?_⟩
    have := congrFun (congrFun h4 ⟨a, ha⟩) ⟨a', ha'⟩
    rw [gram_apply, Matrix.smul_apply, one_apply_ne (by simpa using hne), smul_zero] at this
    exact this
  · rintro ⟨h2, h3, h4⟩
    refine ⟨card_pos.1 (h3 ▸ card_pos.2 h2), h2, h3, ?_⟩
    ext x x'
    rw [gram_apply, Matrix.smul_apply]
    by_cases hx : x = x'
    · subst hx; simp
    · rw [one_apply_ne hx, smul_zero]
      exact h4 x x.2 x' x'.2 fun h => hx (Subtype.ext h)

lemma tiles_iff : Tiles A T ↔ Tl A T := by
  constructor
  · intro H
    have hinj : ∀ a ∈ A, ∀ t ∈ T, ∀ a' ∈ A, ∀ t' ∈ T, a + t = a' + t' → a = a' := by
      intro a ha t ht a' ha' t' ht' he
      exact congrArg Prod.fst ((H (a + t)).unique (y₁ := (a, t)) (y₂ := (a', t'))
        ⟨ha, ht, rfl⟩ ⟨ha', ht', he.symm⟩)
    refine ⟨fun a ha a' ha' hne t ht t' ht' he => hne (hinj a ha t ht a' ha' t' ht' he), ?_⟩
    rw [← card_product, ← card_univ]
    refine card_bij (fun q _ => q.1 + q.2) (fun _ _ => mem_univ _) ?_ ?_
    · intro q hq q' hq' he
      obtain ⟨h1, h2⟩ := mem_product.1 hq
      obtain ⟨h1', h2'⟩ := mem_product.1 hq'
      exact (H (q.1 + q.2)).unique ⟨h1, h2, rfl⟩ ⟨h1', h2', he.symm⟩
    · intro g _
      obtain ⟨q, ⟨h1, h2, h3⟩, -⟩ := H g
      exact ⟨q, mem_product.2 ⟨h1, h2⟩, h3⟩
  · rintro ⟨h1, h2⟩ g
    have hinj : Set.InjOn (fun q : ZMod N × ZMod N => q.1 + q.2) (A ×ˢ T : Finset _) := by
      rintro ⟨a, t⟩ hq ⟨a', t'⟩ hq' he
      rw [mem_coe, mem_product] at hq hq'
      by_cases haa : a = a'
      · subst haa; exact Prod.ext rfl (add_left_cancel he)
      · exact absurd he (h1 a hq.1 a' hq'.1 haa t hq.2 t' hq'.2)
    have himg : (A ×ˢ T).image (fun q => q.1 + q.2) = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn hinj, card_product, h2]
    obtain ⟨q, hq, h3⟩ := mem_image.1 (himg ▸ mem_univ g)
    refine ⟨q, ⟨(mem_product.1 hq).1, (mem_product.1 hq).2, h3⟩, fun q' hq' => ?_⟩
    exact hinj (mem_coe.2 (mem_product.2 ⟨hq'.1, hq'.2.1⟩)) hq (hq'.2.2.trans h3.symm)

lemma commonComplement_iff (hB : B.Nonempty) :
    CommonComplement B T ↔ ∀ A, PairZ N A B → Tl A T := by
  refine forall_congr' fun A => ⟨fun H hA => ?_, fun H hA => ?_⟩
  · have h1 := spectralPair_iff.2 ⟨hB, hA⟩
    exact tiles_iff.1 (H h1)
  · exact tiles_iff.2 (H (spectralPair_iff.1 hA).2)

end Bridge

/-! ### The inputs at a single prime -/

/-- The assertion at two: if `N = 2 ^ n * h` and `m = 2 ^ v * s` with `h`, `s` odd and
`h ≤ 3 * s`, then `h = s` or `h = 3 * s`, and there is a common complement. -/
theorem small_prime_two {N n h v s : ℕ} [NeZero N] (hN : N = 2 ^ n * h) (hh : ¬ 2 ∣ h)
    (hs : ¬ 2 ∣ s) (hq : h ≤ 3 * s) {B : Finset (ZMod N)} (hB : B.card = 2 ^ v * s)
    (hA : ∃ A, SpectralPair A B) :
    (h = s ∨ h = 3 * s) ∧ v ≤ n ∧ ∃ T, CommonComplement B T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero h := ⟨fun h0 => hh (h0 ▸ dvd_zero _)⟩
  obtain ⟨A, hA⟩ := hA
  obtain ⟨hBne, hA⟩ := spectralPair_iff.1 hA
  obtain ⟨h1, h2, T, hT⟩ := small_prime_zmod hN ((Nat.prime_two.coprime_iff_not_dvd).2 hh) hs
    (by omega) hq (Or.inl rfl) hB ⟨A, hA⟩
  exact ⟨h1, h2, T, (commonComplement_iff hBne).2 hT⟩

/-- The assertion at three: if `N = 3 ^ n * h` and `m = 3 ^ v * s` with `h`, `s` prime to three,
`h ≤ 4 * s` and `h ≡ s` modulo three, then `h = s` or `h = 4 * s`, and there is a common
complement. -/
theorem small_prime_three {N n h v s : ℕ} [NeZero N] (hN : N = 3 ^ n * h) (hh : ¬ 3 ∣ h)
    (hs : ¬ 3 ∣ s) (hq : h ≤ 4 * s) (hhs : h ≡ s [MOD 3]) {B : Finset (ZMod N)}
    (hB : B.card = 3 ^ v * s) (hA : ∃ A, SpectralPair A B) :
    (h = s ∨ h = 4 * s) ∧ v ≤ n ∧ ∃ T, CommonComplement B T := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero h := ⟨fun h0 => hh (h0 ▸ dvd_zero _)⟩
  obtain ⟨A, hA⟩ := hA
  obtain ⟨hBne, hA⟩ := spectralPair_iff.1 hA
  obtain ⟨h1, h2, T, hT⟩ := small_prime_zmod hN ((Nat.prime_three.coprime_iff_not_dvd).2 hh) hs
    (Nat.modEq_iff_dvd.1 hhs) hq (Or.inr rfl) hB ⟨A, hA⟩
  exact ⟨h1, h2, T, (commonComplement_iff hBne).2 hT⟩

/-- The reduction at an odd prime `p` (the existence form of
Uyar, Proposition 7 under his condition (5); the explicit complement is in `odd_prime`). If
`N = p ^ n * h` and `m = p ^ v * s` with `p` prime to `h` and `s`, and `h < p * s`, then `v ≤ n`
and there is a set `B0` of size `s` in `ZMod h` that belongs to a spectral pair, such that `B`
has a common complement as soon as `B0` has one. -/
theorem odd_prime_reduction {p N n h v s : ℕ} [NeZero N] (hp : p.Prime) (hp2 : p ≠ 2)
    (hN : N = p ^ n * h) (hh : ¬ p ∣ h) (hs : ¬ p ∣ s) (hlt : h < p * s) {B : Finset (ZMod N)}
    (hB : B.card = p ^ v * s) (hA : ∃ A, SpectralPair A B) :
    v ≤ n ∧ ∃ B0 : Finset (ZMod h), B0.card = s ∧ (∃ A0, SpectralPair A0 B0) ∧
      ((∃ D, CommonComplement B0 D) → ∃ T, CommonComplement B T) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero h := ⟨fun h0 => hh (h0 ▸ dvd_zero _)⟩
  obtain ⟨A, hA⟩ := hA
  obtain ⟨hBne, hA⟩ := spectralPair_iff.1 hA
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨h1, B0, h2, ⟨A0, h3⟩, h4⟩ := odd_prime_zmod hN (hp.coprime_iff_not_dvd.2 hh) hs hp3 hlt
    hB ⟨A, hA⟩
  have hB0 : B0.Nonempty := by
    rw [← card_pos, h2]; exact Nat.pos_of_ne_zero fun h0 => hs (h0 ▸ dvd_zero _)
  refine ⟨h1, B0, h2, ⟨A0, spectralPair_iff.2 ⟨hB0, h3⟩⟩, ?_⟩
  rintro ⟨D, hD⟩
  obtain ⟨T, hT⟩ := h4 D ((commonComplement_iff hB0).1 hD)
  exact ⟨T, (commonComplement_iff hBne).2 hT⟩

/-! ### Reciprocal densities -/

lemma pow_mul_inj {p x y k l : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (H : p ^ k * x = p ^ l * y) : k = l ∧ x = y := by
  have h1 : p ^ k ∣ p ^ l :=
    (((hp.coprime_iff_not_dvd.2 hy).pow_left k)).dvd_of_dvd_mul_right (H ▸ dvd_mul_right _ _)
  have h2 : p ^ l ∣ p ^ k :=
    (((hp.coprime_iff_not_dvd.2 hx).pow_left l)).dvd_of_dvd_mul_right (H ▸ dvd_mul_right _ _)
  have h3 : k = l := le_antisymm ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1)
    ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h2)
  subst h3
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) H⟩

/-- The prime-to-`p` parts of `N` and `m` when `N / m = p ^ d * a / b`. -/
lemma parts {p N m d a b : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hm : m ≠ 0) (ha : ¬ p ∣ a)
    (hb : ¬ p ∣ b) (H : N * b = m * (p ^ d * a)) :
    ∃ n h v s, N = p ^ n * h ∧ m = p ^ v * s ∧ ¬ p ∣ h ∧ ¬ p ∣ s ∧ n = v + d ∧
      h * b = s * a := by
  obtain ⟨n, h, hh, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hp.ne_one
  obtain ⟨v, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have h1 : p ^ n * (h * b) = p ^ (v + d) * (s * a) := by rw [pow_add]; linear_combination H
  obtain ⟨h2, h3⟩ := pow_mul_inj hp (fun h => (hp.dvd_mul.1 h).elim hh hb)
    (fun h => (hp.dvd_mul.1 h).elim hs ha) h1
  exact ⟨n, h, v, s, rfl, rfl, hh, hs, h2, h3⟩

lemma card_ne_zero_of_pair {N : ℕ} {B : Finset (ZMod N)} (hA : ∃ A, SpectralPair A B) : B.card ≠ 0 :=
  hA.elim fun _ h => (card_pos.2 h.2.1).ne'

section Ratio

variable {N : ℕ} [NeZero N] {B : Finset (ZMod N)}

/-- The ratio `2 ^ d * a / b` with `a ≤ 3 * b`. -/
lemma ratio_two (hA : ∃ A, SpectralPair A B) {d a b : ℕ} (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b)
    (H : N * b = B.card * (2 ^ d * a)) (hab : a ≤ 3 * b) : ∃ T, CommonComplement B T := by
  obtain ⟨n, h, v, s, h1, h2, h3, h4, -, h5⟩ :=
    parts Nat.prime_two (NeZero.ne N) (card_ne_zero_of_pair hA) ha hb H
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => hb (h ▸ dvd_zero _)
  refine (small_prime_two h1 h3 h4 ?_ h2 hA).2.2
  refine Nat.le_of_mul_le_mul_right (c := b) ?_ hb0
  calc h * b = s * a := h5
    _ ≤ s * (3 * b) := Nat.mul_le_mul_left _ hab
    _ = 3 * s * b := by ring

/-- The ratio `3 ^ d * a / b` with `a ≤ 4 * b` and `a ≡ b` modulo three. -/
lemma ratio_three (hA : ∃ A, SpectralPair A B) {d a b : ℕ} (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b)
    (H : N * b = B.card * (3 ^ d * a)) (hab : a ≤ 4 * b) (hmod : a ≡ b [MOD 3]) :
    (a = b ∨ a = 4 * b) ∧ ∃ T, CommonComplement B T := by
  obtain ⟨n, h, v, s, h1, h2, h3, h4, -, h5⟩ :=
    parts Nat.prime_three (NeZero.ne N) (card_ne_zero_of_pair hA) ha hb H
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => hb (h ▸ dvd_zero _)
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => h4 (h ▸ dvd_zero _)
  have h6 : h ≤ 4 * s := by
    refine Nat.le_of_mul_le_mul_right (c := b) ?_ hb0
    calc h * b = s * a := h5
      _ ≤ s * (4 * b) := Nat.mul_le_mul_left _ hab
      _ = 4 * s * b := by ring
  have h7 : h ≡ s [MOD 3] := by
    refine Nat.ModEq.cancel_right_of_coprime (c := b)
      ((Nat.prime_three.coprime_iff_not_dvd).2 hb) ?_
    rw [h5]; exact Nat.ModEq.mul_left s hmod
  obtain ⟨h8, -, h9⟩ := small_prime_three h1 h3 h4 h6 h7 h2 hA
  refine ⟨h8.imp (fun h => ?_) fun h => ?_, h9⟩
  · rw [h] at h5; exact (Nat.eq_of_mul_eq_mul_left hs0 h5).symm
  · rw [h] at h5
    exact Nat.eq_of_mul_eq_mul_left hs0 (by rw [← h5]; ring)

end Ratio

/-- The ratios below thirty that no single prime reduces. -/
lemma ratio_check : ∀ a ∈ Nat.divisors 360, ∀ b ∈ range (a + 1), a < 30 * b → a.Coprime b →
    (2 ∣ a → 3 * b < a / Nat.gcd a 8) →
    (3 ∣ a → 3 * b ≤ a / Nat.gcd a 9 ∧
      ¬ (a / Nat.gcd a 9 % 3 = b % 3 ∧ a / Nat.gcd a 9 ≤ 4 * b)) →
    (5 ∣ a → 5 * b ≤ a / Nat.gcd a 5) → a = 1 := by
  decide +kernel

lemma gcd_pow_eq {p d x k : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x) (hd : d ≤ k) :
    Nat.gcd (p ^ d * x) (p ^ k) = p ^ d := by
  rw [Nat.Coprime.gcd_mul_right_cancel _ ((hp.coprime_iff_not_dvd.2 hx).symm.pow_right k)]
  exact Nat.gcd_eq_left (pow_dvd_pow p hd)

lemma density_aux (N : ℕ) : ∀ [NeZero N] (B : Finset (ZMod N)), (∃ A, SpectralPair A B) →
    N < 30 * B.card → ∃ T, CommonComplement B T := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro _ B hA hN
  have hm := card_ne_zero_of_pair hA
  have hmN : B.card ≤ N := (card_le_univ B).trans_eq (ZMod.card N)
  set g := Nat.gcd N B.card with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hm)
  obtain ⟨a, ha⟩ : g ∣ N := Nat.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ B.card := Nat.gcd_dvd_right _ _
  have hab : a.Coprime b := by
    have h1 : Nat.gcd (g * a) (g * b) = g := by rw [← ha, ← hb]
    rw [Nat.gcd_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left hg0 (h1.trans (mul_one g).symm)
  have hab30 : a < 30 * b := by
    refine Nat.lt_of_mul_lt_mul_left (a := g) ?_
    calc g * a = N := ha.symm
      _ < 30 * B.card := hN
      _ = g * (30 * b) := by rw [hb]; ring
  have hba : b ≤ a := by
    refine Nat.le_of_mul_le_mul_left (c := g) ?_ hg0
    rwa [← ha, ← hb]
  have hb0 : 0 < b := by omega
  have ha0 : a ≠ 0 := by omega
  have hNb : N * b = B.card * a := by
    calc N * b = g * a * b := by rw [← ha]
      _ = g * b * a := by ring
      _ = B.card * a := by rw [← hb]
  by_contra hcon
  -- an odd prime divisor of the numerator with a small cofactor reduces the problem
  have hodd : ∀ p d x, p.Prime → p ≠ 2 → a = p ^ (d + 1) * x → ¬ p ∣ x → p * b ≤ x := by
    intro p d x hp hp2 hx hpx
    by_contra hlt
    push Not at hlt
    have hpb : ¬ p ∣ b := fun h => hp.one_lt.ne'
      (Nat.dvd_one.1 (hab ▸ Nat.dvd_gcd (hx ▸ (dvd_pow_self p d.succ_ne_zero).mul_right x) h))
    obtain ⟨n, h, v, s, h1, h2, h3, h4, h5, h6⟩ :=
      parts hp (NeZero.ne N) hm hpx hpb (by rw [hNb, hx])
    have h7 : h < p * s := by
      refine Nat.lt_of_mul_lt_mul_right (a := b) ?_
      have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => h4 (h ▸ dvd_zero _)
      calc h * b = s * x := h6
        _ < s * (p * b) := Nat.mul_lt_mul_of_pos_left hlt hs0
        _ = p * s * b := by ring
    obtain ⟨h8, B0, h9, h10, h11⟩ := odd_prime_reduction hp hp2 h1 h3 h4 h7 h2 hA
    have hh0 : 0 < h := Nat.pos_of_ne_zero fun h0 => h3 (h0 ▸ dvd_zero _)
    have : NeZero h := ⟨hh0.ne'⟩
    refine hcon (h11 (ih h ?_ B0 h10 ?_))
    · rw [h1]
      exact (Nat.lt_mul_iff_one_lt_left hh0).2 (Nat.one_lt_pow (by omega) hp.one_lt)
    · rw [h9]
      refine Nat.lt_of_mul_lt_mul_left (a := p ^ n) ?_
      calc p ^ n * h = N := h1.symm
        _ < 30 * B.card := hN
        _ = p ^ v * (30 * s) := by rw [h2]; ring
        _ ≤ p ^ n * (30 * s) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos h8)
  have hpow : ∀ p, p.Prime → p ∣ a → ∃ d x, a = p ^ (d + 1) * x ∧ ¬ p ∣ x := by
    intro p hp hpa
    obtain ⟨d, x, h1, h2⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha0 p hp.ne_one
    rcases d with _ | d
    · rw [pow_zero, one_mul] at h2; exact absurd (h2 ▸ hpa) h1
    · exact ⟨d, x, h2, h1⟩
  have hndvd : ∀ p, p.Prime → p ∣ a → ¬ p ∣ b := fun p hp h1 h2 =>
    hp.one_lt.ne' (Nat.dvd_one.1 (hab ▸ Nat.dvd_gcd h1 h2))
  have hbound : ∀ q c x, a = q * x → c * b ≤ x → q * c < 30 := by
    intro q c x h1 h2
    refine Nat.lt_of_mul_lt_mul_right (a := b) ?_
    calc q * c * b = q * (c * b) := by ring
      _ ≤ q * x := Nat.mul_le_mul_left _ h2
      _ < 30 * b := h1 ▸ hab30
  have htwo : ∀ d x, a = 2 ^ (d + 1) * x → ¬ 2 ∣ x → 3 * b < x := by
    intro d x hx h2x
    by_contra hle
    exact hcon (ratio_two hA h2x
      (hndvd 2 Nat.prime_two (hx ▸ (dvd_pow_self 2 d.succ_ne_zero).mul_right x))
      (by rw [hNb, hx]) (not_lt.1 hle))
  have hthree : ∀ d x, a = 3 ^ (d + 1) * x → ¬ 3 ∣ x → ¬ (x % 3 = b % 3 ∧ x ≤ 4 * b) := by
    rintro d x hx h3x ⟨h1, h2⟩
    exact hcon (ratio_three hA h3x
      (hndvd 3 Nat.prime_three (hx ▸ (dvd_pow_self 3 d.succ_ne_zero).mul_right x))
      (by rw [hNb, hx]) h2 h1).2
  -- exponents of the primes dividing the numerator
  have e2 : ∀ d x, a = 2 ^ (d + 1) * x → ¬ 2 ∣ x → d + 1 ≤ 3 := by
    intro d x hx h2x
    have h1 := hbound _ 3 x hx (htwo d x hx h2x).le
    by_contra h2
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 4 ≤ d + 1 by omega)
    omega
  have e3 : ∀ d x, a = 3 ^ (d + 1) * x → ¬ 3 ∣ x → d + 1 ≤ 2 := by
    intro d x hx h3x
    have h1 := hbound _ 3 x hx (hodd 3 d x Nat.prime_three (by norm_num) hx h3x)
    by_contra h2
    have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show 3 ≤ d + 1 by omega)
    omega
  have e5 : ∀ d x, a = 5 ^ (d + 1) * x → ¬ 5 ∣ x → d + 1 ≤ 1 := by
    intro d x hx h5x
    have h1 := hbound _ 5 x hx (hodd 5 d x Nat.prime_five (by norm_num) hx h5x)
    by_contra h2
    have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) (show 2 ≤ d + 1 by omega)
    omega
  have hprime : ∀ p, p.Prime → p ∣ a → p = 2 ∨ p = 3 ∨ p = 5 := by
    intro p hp hpa
    by_contra hne
    push Not at hne
    obtain ⟨d, x, hx, hpx⟩ := hpow p hp hpa
    have h1 := hbound _ p x hx (hodd p d x hp hne.1 hx hpx)
    have h2 : p ^ 1 ≤ p ^ (d + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have h3 : p < 6 := by rw [pow_one] at h2; nlinarith
    interval_cases p <;> first | omega | exact absurd hp (by decide)
  have h360 : a ∣ 360 := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd 360 a).2 fun p k hp hpk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hpa : p ∣ a := (dvd_pow_self p hk.ne').trans hpk
    obtain ⟨d, x, hx, hpx⟩ := hpow p hp hpa
    have hkd : p ^ k ∣ p ^ (d + 1) :=
      ((hp.coprime_iff_not_dvd.2 hpx).pow_left k).dvd_of_dvd_mul_right (hx ▸ hpk)
    rcases hprime p hp hpa with rfl | rfl | rfl
    · exact hkd.trans ((pow_dvd_pow 2 (e2 d x hx hpx)).trans (by norm_num))
    · exact hkd.trans ((pow_dvd_pow 3 (e3 d x hx hpx)).trans (by norm_num))
    · exact hkd.trans ((pow_dvd_pow 5 (e5 d x hx hpx)).trans (by norm_num))
  have hquot : ∀ p k d x, p.Prime → a = p ^ (d + 1) * x → ¬ p ∣ x → d + 1 ≤ k →
      a / Nat.gcd a (p ^ k) = x := by
    intro p k d x hp hx hpx hk
    rw [hx, gcd_pow_eq hp hpx hk, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have h1 : a = 1 := by
    refine ratio_check a (Nat.mem_divisors.2 ⟨h360, by norm_num⟩) b (mem_range.2 (by omega))
      hab30 hab (fun h => ?_) (fun h => ?_) fun h => ?_
    · obtain ⟨d, x, hx, hpx⟩ := hpow 2 Nat.prime_two h
      have := hquot 2 3 d x Nat.prime_two hx hpx (e2 d x hx hpx)
      norm_num at this
      rw [this]; exact htwo d x hx hpx
    · obtain ⟨d, x, hx, hpx⟩ := hpow 3 Nat.prime_three h
      have := hquot 3 2 d x Nat.prime_three hx hpx (e3 d x hx hpx)
      norm_num at this
      rw [this]
      exact ⟨hodd 3 d x Nat.prime_three (by norm_num) hx hpx, hthree d x hx hpx⟩
    · obtain ⟨d, x, hx, hpx⟩ := hpow 5 Nat.prime_five h
      have := hquot 5 1 d x Nat.prime_five hx hpx (e5 d x hx hpx)
      norm_num at this
      rw [this]; exact hodd 5 d x Nat.prime_five (by norm_num) hx hpx
  -- ratio one
  have h2 : b = 1 := by omega
  refine hcon ⟨{0}, fun A hA' => ?_⟩
  have h3 : A = univ := by
    apply eq_univ_of_card
    rw [ZMod.card, hA'.2.2.1, hb, h2, ← h1]; exact ha.symm
  intro x
  refine ⟨(x, 0), by simp [h3], ?_⟩
  rintro ⟨y, t⟩ ⟨-, h5, h6⟩
  rw [mem_singleton] at h5
  change t = 0 at h5
  subst h5
  simpa using h6

/-! ### The main results -/

/-- The size of a set with a common complement and a partner divides the order. -/
lemma card_dvd_of_commonComplement {N : ℕ} [NeZero N] {B T : Finset (ZMod N)}
    (hA : ∃ A, SpectralPair A B) (hT : CommonComplement B T) : B.card ∣ N := by
  obtain ⟨A, hA⟩ := hA
  have h1 := (tiles_iff.1 (hT A hA)).2
  rw [ZMod.card, hA.2.2.1] at h1
  exact Dvd.intro _ h1

/-- **First case of the theorem.** In `ZMod N`, a set `B` that belongs to a spectral pair and
satisfies `N < 30 * |B|` has a common complement: one set that tiles the group with every
partner of `B`. -/
theorem common_complement_of_density {N : ℕ} [NeZero N] (B : Finset (ZMod N))
    (hB : ∃ A, SpectralPair A B) (hN : N < 30 * B.card) : ∃ T, CommonComplement B T :=
  density_aux N B hB hN

/-- **Second case of the theorem.** The same conclusion holds at the indices `3 * 2 ^ a` and
`4 * 3 ^ a`. -/
theorem common_complement_of_index {N : ℕ} [NeZero N] (B : Finset (ZMod N))
    (hB : ∃ A, SpectralPair A B) (a : ℕ)
    (hN : N = 3 * 2 ^ a * B.card ∨ N = 4 * 3 ^ a * B.card) : ∃ T, CommonComplement B T := by
  rcases hN with hN | hN
  · exact ratio_two hB (d := a) (a := 3) (b := 1) (by norm_num) (by norm_num)
      (by linear_combination hN) (by norm_num)
  · exact (ratio_three hB (d := a) (a := 4) (b := 1) (by norm_num) (by norm_num)
      (by linear_combination hN) (by norm_num) (by decide)).2

/-- Under the density hypothesis the size divides the order. -/
theorem card_dvd_of_density {N : ℕ} [NeZero N] (B : Finset (ZMod N))
    (hB : ∃ A, SpectralPair A B) (hN : N < 30 * B.card) : B.card ∣ N :=
  (common_complement_of_density B hB hN).elim fun _ hT => card_dvd_of_commonComplement hB hT

/-- No set in a spectral pair has index `360 / 13`. -/
theorem index_ne_360_div_13 {N : ℕ} [NeZero N] (B : Finset (ZMod N))
    (hB : ∃ A, SpectralPair A B) : 13 * N ≠ 360 * B.card := by
  intro h
  have h1 := (ratio_three hB (d := 2) (a := 40) (b := 13) (by norm_num) (by norm_num)
    (by linear_combination h) (by norm_num) (by decide)).1
  omega

end FugledeCyclicDensity

namespace FugledeCyclicDensity

/-- Spectral implies tile: a set `A` with a spectrum tiles `ZMod N` if `N < 30 * |A|`. -/
theorem tiles_of_density {N : ℕ} [NeZero N] {A B : Finset (ZMod N)} (h : SpectralPair A B)
    (hN : N < 30 * A.card) : ∃ T, Tiles A T :=
  (common_complement_of_density B ⟨A, h⟩ (h.2.2.1 ▸ hN)).imp fun _ hT => hT A h

/-- Spectral implies tile at the indices `3 * 2 ^ a` and `4 * 3 ^ a`. -/
theorem tiles_of_index {N : ℕ} [NeZero N] {A B : Finset (ZMod N)} (h : SpectralPair A B) (a : ℕ)
    (hN : N = 3 * 2 ^ a * A.card ∨ N = 4 * 3 ^ a * A.card) : ∃ T, Tiles A T :=
  (common_complement_of_index B ⟨A, h⟩ a (h.2.2.1 ▸ hN)).imp fun _ hT => hT A h

end FugledeCyclicDensity
