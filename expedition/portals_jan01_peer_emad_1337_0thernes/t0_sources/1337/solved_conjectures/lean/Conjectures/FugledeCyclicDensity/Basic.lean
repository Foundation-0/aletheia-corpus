import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Character sums on `ZMod (p ^ n) × ZMod h`

The pairing, orthogonal pairs, invariance of vanishing character sums under units, and the
equivalence between a vanishing sum and an equal splitting of weighted child counts.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

/-- The product group in which the argument takes place. -/
abbrev G (p n h : ℕ) := ZMod (p ^ n) × ZMod h

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h]

/-- The standard pairing of the product group with itself. -/
noncomputable def E (g b : G p n h) : ℂ :=
  ZMod.stdAddChar (g.1 * b.1) * ZMod.stdAddChar (g.2 * b.2)

/-- The character sum of `B` at `g`. -/
noncomputable def hat (B : Finset (G p n h)) (g : G p n h) : ℂ := ∑ b ∈ B, E g b

/-- `A` and `B` have the same size and the rows indexed by `A` are orthogonal on `B`. -/
def Pair (A B : Finset (G p n h)) : Prop :=
  A.card = B.card ∧ ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → hat B (a - a') = 0

lemma E_comm (g b : G p n h) : E g b = E b g := by
  simp [E, mul_comm]

lemma E_add_left (g g' b : G p n h) : E (g + g') b = E g b * E g' b := by
  simp only [E, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]; ring

lemma E_zero_left (b : G p n h) : E 0 b = 1 := by simp [E]

lemma E_neg_left (g b : G p n h) : E (-g) b = star (E g b) := by
  simp only [E, Prod.fst_neg, Prod.snd_neg, neg_mul, AddChar.map_neg_eq_conj, star_mul']
  rfl

lemma E_ne_zero (g b : G p n h) : E g b ≠ 0 := by
  intro h0
  have := E_add_left g (-g) b
  rw [add_neg_cancel, E_zero_left, h0, zero_mul] at this
  exact one_ne_zero this

lemma E_star_mul (g b : G p n h) : star (E g b) * E g b = 1 := by
  rw [← E_neg_left, ← E_add_left, neg_add_cancel, E_zero_left]

lemma E_sub_left (g g' b : G p n h) : E (g - g') b = E g b * star (E g' b) := by
  rw [sub_eq_add_neg, E_add_left, E_neg_left]

lemma E_nsmul_left (c : ℕ) (g b : G p n h) : E (c • g) b = E g b ^ c := by
  induction c with
  | zero => simp [E_zero_left]
  | succ c ih => rw [succ_nsmul, E_add_left, ih, pow_succ]

lemma E_pow_card (g b : G p n h) : E g b ^ (p ^ n * h) = 1 := by
  rw [← E_nsmul_left]
  have : (p ^ n * h) • g = 0 := by
    ext
    · rw [Prod.smul_fst, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self]; simp
    · rw [Prod.smul_snd, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self]; simp
  rw [this, E_zero_left]

lemma hat_zero (B : Finset (G p n h)) : hat B 0 = B.card := by
  simp [hat, E_zero_left]

/-- Orthogonality of the rows of a square matrix gives orthogonality of the columns. -/
lemma Pair.symm {A B : Finset (G p n h)} (H : Pair A B) : Pair B A := by
  obtain ⟨hc, ho⟩ := H
  refine ⟨hc.symm, ?_⟩
  rcases Nat.eq_zero_or_pos A.card with h0 | h0
  · rw [hc] at h0
    intro b hb
    simp [card_eq_zero.1 h0] at hb
  have e : A ≃ B := Finset.equivOfCardEq hc
  let M : Matrix A B ℂ := fun a b => E a.1 b.1
  let M' : Matrix B A ℂ := fun b a => (A.card : ℂ)⁻¹ * star (E a.1 b.1)
  have hA : (A.card : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h1 : M * M' = 1 := by
    ext a a'
    have : (M * M') a a' = (A.card : ℂ)⁻¹ * hat B (a.1 - a'.1) := by
      rw [Matrix.mul_apply, hat, mul_sum, ← Finset.sum_coe_sort B]
      refine sum_congr rfl fun b _ => ?_
      change E a.1 b.1 * ((A.card : ℂ)⁻¹ * star (E a'.1 b.1)) = _
      rw [E_sub_left]; ring
    rw [this]
    by_cases haa : a = a'
    · subst haa
      rw [sub_self, hat_zero, ← hc, Matrix.one_apply_eq, inv_mul_cancel₀ hA]
    · rw [Matrix.one_apply_ne haa, ho _ a.2 _ a'.2 (fun h => haa (Subtype.ext h)), mul_zero]
  have h2 : M' * M = 1 := (Matrix.mul_eq_one_comm_of_equiv e).1 h1
  intro b hb b' hb' hbb
  have h3 := congrFun (congrFun h2 ⟨b', hb'⟩) ⟨b, hb⟩
  rw [Matrix.one_apply_ne (fun h => hbb (congrArg Subtype.val h).symm)] at h3
  have : (M' * M) ⟨b', hb'⟩ ⟨b, hb⟩ = (A.card : ℂ)⁻¹ * hat A (b - b') := by
    rw [Matrix.mul_apply, hat, mul_sum, ← Finset.sum_coe_sort A]
    refine sum_congr rfl fun a _ => ?_
    change (A.card : ℂ)⁻¹ * star (E a.1 b') * E a.1 b = _
    rw [E_sub_left, E_comm a.1 b, E_comm a.1 b']; ring
  rw [this] at h3
  exact (mul_eq_zero.1 h3).resolve_left (inv_ne_zero hA)

/-- A sum of `N`-th roots of unity that vanishes still vanishes after raising every term to
a power coprime to `N`. -/
lemma sum_pow_eq_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ) {N c : ℕ} (hN : 0 < N)
    (hf : ∀ i ∈ s, f i ^ N = 1) (hc : c.Coprime N) (h0 : ∑ i ∈ s, f i = 0) :
    ∑ i ∈ s, f i ^ c = 0 := by
  classical
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ N :=
    ⟨_, Complex.isPrimitiveRoot_exp N hN.ne'⟩
  have : NeZero N := ⟨hN.ne'⟩
  have hk : ∀ i : ι, ∃ k : ℕ, i ∈ s → ζ ^ k = f i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one (hf i hi)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose k hk using hk
  let P : Polynomial ℚ := ∑ i ∈ s, Polynomial.X ^ k i
  have hP : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sum, map_pow, Polynomial.aeval_X]
    rw [← h0]; exact sum_congr rfl hk
  have hd : Polynomial.cyclotomic N ℚ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hζ hN]; exact minpoly.dvd ℚ ζ hP
  have hζc : IsPrimitiveRoot (ζ ^ c) N := hζ.pow_of_coprime c hc
  have h1 : Polynomial.aeval (ζ ^ c) P = 0 := by
    obtain ⟨Q, hQ⟩ := hd
    rw [hQ, map_mul, Polynomial.cyclotomic_eq_minpoly_rat hζc hN, minpoly.aeval, zero_mul]
  simp only [P, map_sum, map_pow, Polynomial.aeval_X] at h1
  rw [← h1]
  refine sum_congr rfl fun i hi => ?_
  rw [← hk i hi, ← pow_mul, ← pow_mul, mul_comm]

/-- Vanishing of a character sum only depends on the frequency up to units of both factors. -/
lemma hat_unit (hph : p.Coprime h) (B : Finset (G p n h)) (g : G p n h)
    (u : (ZMod (p ^ n))ˣ) (w : (ZMod h)ˣ) (h0 : hat B g = 0) :
    hat B ((u : ZMod (p ^ n)) * g.1, (w : ZMod h) * g.2) = 0 := by
  have hco : (p ^ n).Coprime h := hph.pow_left n
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hco (u : ZMod (p ^ n)).val (w : ZMod h).val
  have e1 : (c : ZMod (p ^ n)) = u := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hc1, ZMod.natCast_zmod_val]
  have e2 : (c : ZMod h) = w := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hc2, ZMod.natCast_zmod_val]
  have hcop : c.Coprime (p ^ n * h) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [← ZMod.isUnit_iff_coprime, e1]; exact u.isUnit
    · rw [← ZMod.isUnit_iff_coprime, e2]; exact w.isUnit
  have hg : (((u : ZMod (p ^ n)) * g.1, (w : ZMod h) * g.2) : G p n h) = c • g := by
    ext
    · simp [← e1, nsmul_eq_mul]
    · simp [← e2, nsmul_eq_mul]
  rw [hg, hat]
  simp only [E_nsmul_left]
  exact sum_pow_eq_zero B (fun b => E g b) (Nat.pos_of_ne_zero
    (mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (NeZero.ne h)))
    (fun b _ => E_pow_card g b) hcop h0

/-! ### Digits -/

/-- The residue of a natural number modulo `p ^ l`, that is its `l` lowest digits. -/
def pre (p l w : ℕ) : ℕ := w % p ^ l

/-- The digit at position `l`, counted from the least significant one. -/
def dig (p l w : ℕ) : ℕ := w / p ^ l % p

lemma dig_lt (l w : ℕ) : dig p l w < p := Nat.mod_lt _ hp.out.pos

lemma pre_lt (l w : ℕ) : pre p l w < p ^ l := Nat.mod_lt _ (pow_pos hp.out.pos _)

lemma pre_succ (l w : ℕ) : pre p (l + 1) w = pre p l w + p ^ l * dig p l w := by
  rw [pre, pre, dig, Nat.mod_pow_succ]

lemma pre_pre {l m : ℕ} (hlm : l ≤ m) (w : ℕ) : pre p l (pre p m w) = pre p l w :=
  Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hlm)

lemma pre_eq_of_le {l m w w' : ℕ} (hlm : l ≤ m) (H : pre p m w = pre p m w') :
    pre p l w = pre p l w' := by
  rw [← pre_pre hlm w, H, pre_pre hlm]

lemma pre_succ_iff (l w w' : ℕ) :
    pre p (l + 1) w = pre p (l + 1) w' ↔ pre p l w = pre p l w' ∧ dig p l w = dig p l w' := by
  constructor
  · intro H
    have h1 := pre_eq_of_le (Nat.le_succ l) H
    refine ⟨h1, ?_⟩
    rw [pre_succ, pre_succ, h1] at H
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos l) (Nat.add_left_cancel H)
  · rintro ⟨h1, h2⟩; rw [pre_succ, pre_succ, h1, h2]

lemma dig_eq_of_pre {l m w w' : ℕ} (hlm : l < m) (H : pre p m w = pre p m w') :
    dig p l w = dig p l w' :=
  ((pre_succ_iff l w w').1 (pre_eq_of_le hlm H)).2

lemma dig_pre {l m : ℕ} (hlm : l < m) (w : ℕ) : dig p l (pre p m w) = dig p l w :=
  dig_eq_of_pre hlm (pre_pre le_rfl w)

lemma pre_zero (w : ℕ) : pre p 0 w = 0 := by simp [pre, Nat.mod_one]

/-- Two numbers with different prefixes have a first differing digit. -/
lemma exists_first {m w w' : ℕ} (H : pre p m w ≠ pre p m w') :
    ∃ l < m, pre p l w = pre p l w' ∧ dig p l w ≠ dig p l w' := by
  induction m with
  | zero => simp [pre_zero] at H
  | succ m ih =>
    by_cases h1 : pre p m w = pre p m w'
    · exact ⟨m, Nat.lt_succ_self m, h1, fun h2 => H ((pre_succ_iff _ _ _).2 ⟨h1, h2⟩)⟩
    · obtain ⟨l, hl, h2⟩ := ih h1
      exact ⟨l, hl.trans (Nat.lt_succ_self m), h2⟩

lemma pre_val (z : ZMod (p ^ n)) : pre p n z.val = z.val := Nat.mod_eq_of_lt (ZMod.val_lt z)

/-- The difference of two residues with first differing digit `i` is a unit times `p ^ i`. -/
lemma sub_eq_unit_mul {i : ℕ} {z z' : ZMod (p ^ n)}
    (h1 : pre p i z.val = pre p i z'.val) (h2 : dig p i z.val ≠ dig p i z'.val) :
    ∃ u : (ZMod (p ^ n))ˣ, z - z' = u * (p : ZMod (p ^ n)) ^ i := by
  have hd : ((p ^ i : ℕ) : ℤ) ∣ (z.val : ℤ) - z'.val :=
    (Nat.modEq_iff_dvd.1 (show z'.val ≡ z.val [MOD p ^ i] from h1.symm))
  obtain ⟨k, hk⟩ := hd
  have hnd : ¬ (p : ℤ) ∣ k := by
    rintro ⟨k', rfl⟩
    have : pre p (i + 1) z'.val = pre p (i + 1) z.val := by
      refine (Nat.modEq_iff_dvd (n := p ^ (i + 1))).2 ⟨k', ?_⟩
      rw [hk]; push_cast; ring
    exact h2 (((pre_succ_iff _ _ _).1 this).2.symm)
  have hz : z - z' = (k : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ i := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
    push_cast at this
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
    rw [this, mul_comm]
  have hu : IsUnit (k : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 hnd).pow_left
  exact ⟨hu.unit, hz⟩

/-- The product of a row difference and a column coordinate only depends on the prefix of the
column when the lengths of the two prefixes add up to `n`. -/
lemma sub_mul_congr {r : ℕ} (hr : r ≤ n) {z z' w w' : ZMod (p ^ n)}
    (hz : pre p (n - r) z.val = pre p (n - r) z'.val) (hw : pre p r w.val = pre p r w'.val) :
    (z - z') * w = (z - z') * w' := by
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 (show z'.val ≡ z.val [MOD p ^ (n - r)] from hz.symm)
  obtain ⟨k', hk'⟩ := Nat.modEq_iff_dvd.1 (show w'.val ≡ w.val [MOD p ^ r] from hw.symm)
  have e1 := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  have e2 := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk'
  push_cast at e1 e2
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at e1 e2
  have e3 : (p : ZMod (p ^ n)) ^ (n - r) * (p : ZMod (p ^ n)) ^ r = 0 := by
    rw [← pow_add, Nat.sub_add_cancel hr]
    exact_mod_cast ZMod.natCast_self (p ^ n)
  linear_combination (z - z') * e2 + (p : ZMod (p ^ n)) ^ r * k' * e1 + k * k' * e3

/-! ### Splitting -/

/-- At position `j` the `φ`-weighted counts of the `p` children agree for each prefix. -/
def Spl (B : Finset (G p n h)) (φ : G p n h → ℂ) (j : ℕ) : Prop :=
  ∀ β t t', t < p → t' < p →
    ∑ b ∈ B with pre p j b.1.val = β ∧ dig p j b.1.val = t, φ b =
      ∑ b ∈ B with pre p j b.1.val = β ∧ dig p j b.1.val = t', φ b

lemma geom_zero {ω : ℂ} {L : ℕ} (h1 : ω ≠ 1) (hL : ω ^ L = 1) : ∑ i ∈ range L, ω ^ i = 0 := by
  have := mul_geom_sum ω L
  rw [hL, sub_self] at this
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)

lemma stdAddChar_eq_one_iff {N : ℕ} [NeZero N] (z : ZMod N) :
    (ZMod.stdAddChar z : ℂ) = 1 ↔ z = 0 := by
  constructor
  · intro H; exact ZMod.injective_stdAddChar (by rw [H, AddChar.map_zero_eq_one])
  · rintro rfl; exact AddChar.map_zero_eq_one _

lemma E_split (z : ZMod (p ^ n)) (x : ZMod h) (b : G p n h) :
    E (z, x) b = ZMod.stdAddChar (z * b.1) * E (0, x) b := by simp [E]

lemma pow_split {j : ℕ} (hj : j < n) :
    (p : ZMod (p ^ n)) ^ (n - 1 - j) * (p : ZMod (p ^ n)) ^ (j + 1) = 0 := by
  rw [← pow_add, show n - 1 - j + (j + 1) = n by omega]
  exact_mod_cast ZMod.natCast_self (p ^ n)

/-- The prefix sums of length `j + 1` are recovered by Fourier inversion. -/
lemma inversion {j : ℕ} (hj : j < n) (B : Finset (G p n h)) (x : ZMod h) (γ : ℕ) :
    ∑ u ∈ range (p ^ (j + 1)), hat B ((u : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1 - j), x) *
        ZMod.stdAddChar (-((u : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1 - j) * (γ : ZMod (p ^ n)))) =
      (p : ℂ) ^ (j + 1) * ∑ b ∈ B with pre p (j + 1) b.1.val = pre p (j + 1) γ, E (0, x) b := by
  simp only [hat, sum_mul]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  set ω : ℂ := ZMod.stdAddChar ((p : ZMod (p ^ n)) ^ (n - 1 - j) * (b.1 - (γ : ZMod (p ^ n)))) with hω
  have h1 : ∀ u : ℕ, E ((u : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1 - j), x) b *
      ZMod.stdAddChar (-((u : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1 - j) * (γ : ZMod (p ^ n)))) =
      E (0, x) b * ω ^ u := by
    intro u
    rw [E_split, hω, ← AddChar.map_nsmul_eq_pow, mul_right_comm, ← AddChar.map_add_eq_mul,
      mul_comm, nsmul_eq_mul]
    congr 2; ring
  simp only [h1, ← mul_sum]
  by_cases hc : pre p (j + 1) b.1.val = pre p (j + 1) γ
  · rw [ite_eq_left hc]
    have : ω = 1 := by
      rw [hω, stdAddChar_eq_one_iff]
      obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 (show γ ≡ b.1.val [MOD p ^ (j + 1)] from hc.symm)
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
      push_cast at this
      rw [ZMod.natCast_zmod_val] at this
      rw [this, ← mul_assoc, pow_split hj, zero_mul]
    simp [this, mul_comm]
  · rw [ite_eq_right hc, mul_zero, geom_zero, mul_zero]
    · intro H
      rw [hω, stdAddChar_eq_one_iff] at H
      apply hc
      symm
      refine (Nat.modEq_iff_dvd (n := p ^ (j + 1))).2 ?_
      have h2 : (((p ^ (n - 1 - j) : ℕ) * ((b.1.val : ℤ) - γ) : ℤ) : ZMod (p ^ n)) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact H
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      have h3 : ((p ^ n : ℕ) : ℤ) = ((p ^ (n - 1 - j) : ℕ) : ℤ) * ((p ^ (j + 1) : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, show n - 1 - j + (j + 1) = n by omega]
      rw [h3] at h2
      exact Int.dvd_of_mul_dvd_mul_left
        (by exact_mod_cast (pow_pos hp.out.pos _).ne') h2
    · rw [hω, ← AddChar.map_nsmul_eq_pow, stdAddChar_eq_one_iff, nsmul_eq_mul, ← mul_assoc]
      push_cast
      rw [mul_comm ((p : ZMod (p ^ n)) ^ (j + 1)), pow_split hj, zero_mul]

/-- A vanishing character sum gives equal weighted child counts. -/
lemma spl_of_hat (hph : p.Coprime h) {j : ℕ} (hj : j < n) {B : Finset (G p n h)} {x : ZMod h}
    (H : hat B ((p : ZMod (p ^ n)) ^ (n - 1 - j), x) = 0) : Spl B (E (0, x)) j := by
  have key : ∀ γ : ℕ, ∑ b ∈ B with pre p (j + 1) b.1.val = pre p (j + 1) (γ + p ^ j), E (0, x) b =
      ∑ b ∈ B with pre p (j + 1) b.1.val = pre p (j + 1) γ, E (0, x) b := by
    intro γ
    have hne : (p : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    apply mul_left_cancel₀ hne
    rw [← inversion hj, ← inversion hj]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : p ∣ u
    · obtain ⟨k, rfl⟩ := hu
      congr 2
      have h1 := pow_split (p := p) hj
      push_cast
      have : (p : ZMod (p ^ n)) ^ (j + 1) = p * p ^ j := pow_succ' _ _
      rw [this] at h1
      linear_combination (-(k : ZMod (p ^ n))) * h1
    · have hc : IsUnit ((u : ℕ) : ZMod (p ^ n)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact ((hp.out.coprime_iff_not_dvd.2 hu).symm).pow_right _
      have := hat_unit hph B _ hc.unit 1 H
      simp only [IsUnit.unit_spec, Units.val_one, one_mul] at this
      rw [this, zero_mul, zero_mul]
  have step : ∀ β < p ^ j, ∀ t < p,
      ∑ b ∈ B with pre p j b.1.val = β ∧ dig p j b.1.val = t, E (0, x) b =
        ∑ b ∈ B with pre p j b.1.val = β ∧ dig p j b.1.val = 0, E (0, x) b := by
    intro β hβ
    have conv : ∀ t < p, ∑ b ∈ B with pre p j b.1.val = β ∧ dig p j b.1.val = t, E (0, x) b =
        ∑ b ∈ B with pre p (j + 1) b.1.val = pre p (j + 1) (β + p ^ j * t), E (0, x) b := by
      intro t ht
      have e1 : pre p j (β + p ^ j * t) = β := by
        simp [pre, Nat.mod_eq_of_lt hβ]
      have e2 : dig p j (β + p ^ j * t) = t := by
        rw [dig, Nat.add_mul_div_left _ _ (pow_pos hp.out.pos _), Nat.div_eq_of_lt hβ, zero_add,
          Nat.mod_eq_of_lt ht]
      refine sum_congr (filter_congr fun b _ => ?_) fun _ _ => rfl
      rw [pre_succ_iff, e1, e2]
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro ht
      rw [← ih (by omega), conv _ ht, conv t (by omega), ← key (β + p ^ j * t), mul_add, mul_one,
        add_assoc]
  intro β t t' ht ht'
  by_cases hβ : β < p ^ j
  · rw [step β hβ t ht, step β hβ t' ht']
  · have : ∀ t, ∑ b ∈ B with pre p j b.1.val = β ∧ dig p j b.1.val = t, E (0, x) b = 0 := by
      intro t
      refine sum_eq_zero fun b hb => absurd (pre_lt (p := p) j b.1.val) ?_
      rw [(mem_filter.1 hb).2.1]; exact hβ
    rw [this, this]

/-- Summation over prefixes of length `j` and digits at `j`. -/
lemma sum_prefix (B : Finset (G p n h)) (j : ℕ) (f : G p n h → ℂ) :
    ∑ b ∈ B, f b = ∑ β ∈ range (p ^ j), ∑ t ∈ range p,
      ∑ b ∈ B with pre p j b.1.val = β ∧ dig p j b.1.val = t, f b := by
  rw [← sum_product', ← sum_fiberwise_of_maps_to
    (g := fun b : G p n h => (pre p j b.1.val, dig p j b.1.val)) (t := range (p ^ j) ×ˢ range p)]
  · refine sum_congr rfl fun q _ => sum_congr (filter_congr fun b _ => ?_) fun _ _ => rfl
    rw [Prod.ext_iff]
  · intro b _
    simp [pre_lt, dig_lt]

/-- Equal weighted child counts make the character sums of the matching order vanish. -/
lemma hat_of_spl {j : ℕ} (hj : j < n) {B : Finset (G p n h)} {x : ZMod h}
    (H : Spl B (E (0, x)) j) (u : (ZMod (p ^ n))ˣ) :
    hat B ((u : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1 - j), x) = 0 := by
  set z : ZMod (p ^ n) := u * (p : ZMod (p ^ n)) ^ (n - 1 - j) with hz
  set ω : ℂ := ZMod.stdAddChar (z * (p : ZMod (p ^ n)) ^ j) with hω
  have hz0 : z * (p : ZMod (p ^ n)) ^ (j + 1) = 0 := by rw [hz, mul_assoc, pow_split hj, mul_zero]
  have hω1 : ω ≠ 1 := by
    rw [hω, Ne, stdAddChar_eq_one_iff, hz, mul_assoc, Units.mul_right_eq_zero, ← pow_add,
      show n - 1 - j + j = n - 1 by omega]
    intro h1
    have h2 : ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 := by exact_mod_cast h1
    rw [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at h2
    omega
  have hωp : ω ^ p = 1 := by
    rw [hω, ← AddChar.map_nsmul_eq_pow, stdAddChar_eq_one_iff, nsmul_eq_mul, ← hz0]; ring
  have hE : ∀ b : G p n h, E (z, x) b =
      ZMod.stdAddChar (z * ((pre p j b.1.val : ℕ) : ZMod (p ^ n))) * ω ^ dig p j b.1.val * E (0, x) b := by
    intro b
    rw [E_split, hω, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
    congr 2
    have h1 : b.1.val = pre p (j + 1) b.1.val + p ^ (j + 1) * (b.1.val / p ^ (j + 1)) :=
      (Nat.mod_add_div _ _).symm
    have h2 : b.1 = ((b.1.val : ℕ) : ZMod (p ^ n)) := (ZMod.natCast_zmod_val _).symm
    rw [pre_succ] at h1
    have h3 := congrArg (Nat.cast : ℕ → ZMod (p ^ n)) h1
    rw [← h2] at h3
    push_cast at h3
    rw [nsmul_eq_mul]
    linear_combination z * h3 +
      ((b.1.val / p ^ (j + 1) : ℕ) : ZMod (p ^ n)) * hz0
  rw [hat, sum_prefix B j]
  refine sum_eq_zero fun β _ => ?_
  have : ∀ t ∈ range p, ∑ b ∈ B with pre p j b.1.val = β ∧ dig p j b.1.val = t, E (z, x) b =
      (ZMod.stdAddChar (z * ((β : ℕ) : ZMod (p ^ n))) *
        ∑ b ∈ B with pre p j b.1.val = β ∧ dig p j b.1.val = 0, E (0, x) b) * ω ^ t := by
    intro t ht
    rw [← H β t 0 (mem_range.1 ht) hp.out.pos, mul_sum, sum_mul]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hb
    rw [hE, h1, h2]; ring
  rw [sum_congr rfl this, ← mul_sum, geom_zero hω1 hωp, mul_zero]

/-- A position splits on a set cut out by a condition on its prefix when it splits on the
whole set. -/
lemma Spl.filter {B : Finset (G p n h)} {φ : G p n h → ℂ} {j : ℕ} (H : Spl B φ j)
    (Q : ℕ → Prop) [DecidablePred Q] : Spl (B.filter fun b => Q (pre p j b.1.val)) φ j := by
  intro β t t' ht ht'
  by_cases hQ : Q β
  · have : ∀ t, (B.filter fun b => Q (pre p j b.1.val)).filter
        (fun b => pre p j b.1.val = β ∧ dig p j b.1.val = t) =
        B.filter fun b => pre p j b.1.val = β ∧ dig p j b.1.val = t := by
      intro t
      ext b
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.1 ▸ hQ⟩, h2⟩
    rw [this, this]; exact H β t t' ht ht'
  · have : ∀ t, (B.filter fun b => Q (pre p j b.1.val)).filter
        (fun b => pre p j b.1.val = β ∧ dig p j b.1.val = t) = ∅ := by
      intro t
      ext b
      simp only [mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨-, h1⟩, h2⟩; exact hQ (h2.1 ▸ h1)
    rw [this, this]

/-- Retaining one child at each prefix divides the weight of a set of prefixes by `p`. -/
lemma Spl.peel {B : Finset (G p n h)} {φ : G p n h → ℂ} {j : ℕ} (H : Spl B φ j)
    (Q : ℕ → Prop) [DecidablePred Q] (c : ℕ → ℕ) (hc : ∀ β, c β < p) :
    (p : ℂ) * ∑ b ∈ B with Q (pre p j b.1.val) ∧ dig p j b.1.val = c (pre p j b.1.val), φ b =
      ∑ b ∈ B with Q (pre p j b.1.val), φ b := by
  have h1 : ∑ b ∈ B with Q (pre p j b.1.val) ∧ dig p j b.1.val = c (pre p j b.1.val), φ b =
      ∑ β ∈ range (p ^ j), ∑ b ∈ B.filter (fun b => Q (pre p j b.1.val)) with
        pre p j b.1.val = β ∧ dig p j b.1.val = c β, φ b := by
    rw [← sum_fiberwise_of_maps_to (g := fun b : G p n h => pre p j b.1.val) (t := range (p ^ j))]
    · refine sum_congr rfl fun β _ => sum_congr ?_ fun _ _ => rfl
      ext b
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨a, b, c⟩, rfl⟩; exact ⟨⟨a, b⟩, rfl, c⟩
      · rintro ⟨⟨a, b⟩, rfl, c⟩; exact ⟨⟨a, b, c⟩, rfl⟩
    · intro b _; exact mem_range.2 (pre_lt _ _)
  rw [h1, sum_prefix _ j, mul_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [sum_congr rfl fun t ht => H.filter Q β t (c β) (mem_range.1 ht) (hc β)]
  simp

end FugledeCyclicDensity
