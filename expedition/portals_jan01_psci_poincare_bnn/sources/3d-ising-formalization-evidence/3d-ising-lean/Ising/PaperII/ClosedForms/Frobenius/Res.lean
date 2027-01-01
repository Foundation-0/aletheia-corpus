import Ising.PaperII.ClosedForms.Frobenius.Definitions

/-!
# Stage NoGoC, part C-a: residues of `ℤ_(2)` and closure of `noGoC_AutoMod`

The residue `noGoC_res k : ℚ → ZMod (2^k)` is `q ↦ num · den⁻¹`. On the ring `ℤ_(2)`
(`noGoC_Z2`, rationals with odd denominator) it is the reduction modulo `2^k`:

* `noGoC_res_div`, `noGoC_res_unique`: for `b` odd, `noGoC_res k (a / b)` is the unique `r` with
  `r · b = a` in `ℤ/2^k`;
* `noGoC_res_intCast`, `noGoC_res_add`, `noGoC_res_mul`, `noGoC_res_hom`: it is a ring
  homomorphism `ℤ_(2) → ℤ/2^k`, and the identity on integers;
* `noGoC_res_eq_zero_iff`, `noGoC_res_eq_zero`: its kernel is `2^k ℤ_(2)`;
* `noGoC_res_cast`, `noGoC_res_two_pow_mul`: compatibility of the residues modulo `2^(k+e)` and
  `2^k`, and exact division by `2^e` as a map of residues;
* `noGoC_logCoeff`: the coefficient `(-1)^(l+1) 2^l / l` of `log(1 + 2c)` lies in `2 ℤ_(2)` and
  vanishes modulo `2^k` for `l ≥ 2k`.

Closure of `noGoC_AutoMod` (rational sequences that are `2`-integral and `2`-automatic modulo
every power of two): sums, multiples by constants of `ℤ_(2)`, exact division by `2^e`, the
sequence supported at `0`, shifts, dilations `n ↦ [2 ∣ n] y(n/2)`, and the Frobenius defect
(`noGoC_autoMod_defect`). The shift and the dilation are proved for arbitrary sequences with a
finite binary kernel (`noGoC_isAuto_shift`, `noGoC_isAuto_dilate`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Units and membership -/

/-- Membership in `ℤ_(2)`: the denominator is odd. -/
theorem noGoC_mem_Z2_iff {x : ℚ} : x ∈ noGoC_Z2 ↔ Odd x.den := by
  rw [mem_pLocal_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]

/-- An odd natural number is a unit of `ℤ/2^k`: `b · b⁻¹ = 1`. -/
theorem noGoC_odd_mul_inv (k : ℕ) {b : ℕ} (hb : Odd b) :
    (b : ZMod (2 ^ k)) * (b : ZMod (2 ^ k))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one b (Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hb))

/-- `a / b ∈ ℤ_(2)` for an integer `a` and an odd natural number `b`. -/
theorem noGoC_div_mem_Z2 (a : ℤ) {b : ℕ} (hb : Odd b) : (a : ℚ) / b ∈ noGoC_Z2 := by
  have hb0 : (b : ℚ) ≠ 0 := by
    have : b ≠ 0 := fun h ↦ by simp [h] at hb
    exact_mod_cast this
  refine mem_pLocal_of_natCast_mul_eq_intCast Nat.prime_two (k := b) (z := a) ?_
    (mul_div_cancel₀ _ hb0)
  rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
  exact hb

/-- Integers lie in `ℤ_(2)`. -/
theorem noGoC_intCast_mem_Z2 (a : ℤ) : (a : ℚ) ∈ noGoC_Z2 :=
  intCast_mem _ a

/-- A number of `2 ℤ_(2)` lies in `ℤ_(2)`. -/
theorem noGoC_mem_Z2_of_twoDvd {q : ℚ} (h : noGoC_TwoDvd q) : q ∈ noGoC_Z2 := by
  have h2 : (2 : ℚ) ∈ noGoC_Z2 := by exact_mod_cast noGoC_intCast_mem_Z2 2
  have := mul_mem h2 h
  rwa [mul_div_cancel₀ _ (two_ne_zero)] at this

/-! ### The residue -/

/-- The residue of `a / b`, `b` odd. -/
theorem noGoC_res_div (k : ℕ) (a : ℤ) (b : ℕ) (hb : Odd b) :
    noGoC_res k ((a : ℚ) / b) * (b : ZMod (2 ^ k)) = (a : ZMod (2 ^ k)) := by
  set q : ℚ := (a : ℚ) / b with hq
  have hb0 : (b : ℚ) ≠ 0 := by
    have : b ≠ 0 := fun h ↦ by simp [h] at hb
    exact_mod_cast this
  have hden : Odd q.den := noGoC_mem_Z2_iff.mp (noGoC_div_mem_Z2 a hb)
  have key : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    have h2 : ((q.num * b : ℤ) : ℚ) = ((a * q.den : ℤ) : ℚ) := by
      push_cast
      rw [h1, hq]
      field_simp
    exact_mod_cast h2
  have keyZ : (q.num : ZMod (2 ^ k)) * (b : ZMod (2 ^ k)) =
      (a : ZMod (2 ^ k)) * (q.den : ZMod (2 ^ k)) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod (2 ^ k)) key
  rw [noGoC_res]
  calc (q.num : ZMod (2 ^ k)) * (q.den : ZMod (2 ^ k))⁻¹ * (b : ZMod (2 ^ k))
      = (q.num : ZMod (2 ^ k)) * (b : ZMod (2 ^ k)) * (q.den : ZMod (2 ^ k))⁻¹ := by ring
    _ = (a : ZMod (2 ^ k)) := by rw [keyZ, mul_assoc, noGoC_odd_mul_inv k hden, mul_one]

/-- For `b` odd the residue of `a / b` is the unique `r` with `r · b = a` in `ℤ/2^k`. -/
theorem noGoC_res_unique (k : ℕ) (a : ℤ) {b : ℕ} (hb : Odd b) {r : ZMod (2 ^ k)}
    (h : r * (b : ZMod (2 ^ k)) = (a : ZMod (2 ^ k))) : noGoC_res k ((a : ℚ) / b) = r := by
  have h1 := noGoC_res_div k a b hb
  calc noGoC_res k ((a : ℚ) / b)
      = noGoC_res k ((a : ℚ) / b) * (b : ZMod (2 ^ k)) * (b : ZMod (2 ^ k))⁻¹ := by
        rw [mul_assoc, noGoC_odd_mul_inv k hb, mul_one]
    _ = r * (b : ZMod (2 ^ k)) * (b : ZMod (2 ^ k))⁻¹ := by rw [h1, h]
    _ = r := by rw [mul_assoc, noGoC_odd_mul_inv k hb, mul_one]

/-- For `x ∈ ℤ_(2)`: `res(x) · den(x) = num(x)` in `ℤ/2^k`. -/
theorem noGoC_res_mul_den (k : ℕ) {x : ℚ} (hx : x ∈ noGoC_Z2) :
    noGoC_res k x * (x.den : ZMod (2 ^ k)) = (x.num : ZMod (2 ^ k)) := by
  have h := noGoC_res_div k x.num x.den (noGoC_mem_Z2_iff.mp hx)
  rwa [Rat.num_div_den] at h

/-- For `x ∈ ℤ_(2)` the residue is the unique `r` with `r · den(x) = num(x)`. -/
theorem noGoC_res_eq_of_mul_den (k : ℕ) {x : ℚ} (hx : x ∈ noGoC_Z2) {r : ZMod (2 ^ k)}
    (h : r * (x.den : ZMod (2 ^ k)) = (x.num : ZMod (2 ^ k))) : noGoC_res k x = r := by
  have h1 := noGoC_res_unique k x.num (noGoC_mem_Z2_iff.mp hx) h
  rwa [Rat.num_div_den] at h1

/-- The residue of an integer. -/
theorem noGoC_res_intCast (k : ℕ) (a : ℤ) : noGoC_res k (a : ℚ) = (a : ZMod (2 ^ k)) := by
  have h := noGoC_res_unique k a (b := 1) odd_one (r := (a : ZMod (2 ^ k))) (by simp)
  simpa using h

/-- The residue of a natural number. -/
theorem noGoC_res_natCast (k : ℕ) (a : ℕ) : noGoC_res k (a : ℚ) = (a : ZMod (2 ^ k)) := by
  have h := noGoC_res_intCast k (a : ℤ)
  simpa using h

/-- The residue of `0`. -/
theorem noGoC_res_zero (k : ℕ) : noGoC_res k 0 = 0 := by
  have h := noGoC_res_intCast k 0
  simpa using h

/-- The residue of `1`. -/
theorem noGoC_res_one (k : ℕ) : noGoC_res k 1 = 1 := by
  have h := noGoC_res_intCast k 1
  simpa using h

/-- Residues are additive on `ℤ_(2)`. -/
theorem noGoC_res_add (k : ℕ) {x y : ℚ} (hx : x ∈ noGoC_Z2) (hy : y ∈ noGoC_Z2) :
    noGoC_res k (x + y) = noGoC_res k x + noGoC_res k y := by
  have hxd := noGoC_mem_Z2_iff.mp hx
  have hyd := noGoC_mem_Z2_iff.mp hy
  have hxq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyq : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have e : x + y = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp
  rw [e]
  apply noGoC_res_unique k _ (hxd.mul hyd)
  push_cast
  linear_combination (y.den : ZMod (2 ^ k)) * noGoC_res_mul_den k hx +
    (x.den : ZMod (2 ^ k)) * noGoC_res_mul_den k hy

/-- Residues are multiplicative on `ℤ_(2)`. -/
theorem noGoC_res_mul (k : ℕ) {x y : ℚ} (hx : x ∈ noGoC_Z2) (hy : y ∈ noGoC_Z2) :
    noGoC_res k (x * y) = noGoC_res k x * noGoC_res k y := by
  have hxd := noGoC_mem_Z2_iff.mp hx
  have hyd := noGoC_mem_Z2_iff.mp hy
  have hxq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyq : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have e : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp
  rw [e]
  apply noGoC_res_unique k _ (hxd.mul hyd)
  push_cast
  linear_combination (noGoC_res k y * (y.den : ZMod (2 ^ k))) * noGoC_res_mul_den k hx +
    (x.num : ZMod (2 ^ k)) * noGoC_res_mul_den k hy

/-- The residue is a ring homomorphism `ℤ_(2) → ℤ/2^k` (so it is additive and multiplicative on
rationals with odd denominator). -/
theorem noGoC_res_hom (k : ℕ) :
    ∃ φ : noGoC_Z2 →+* ZMod (2 ^ k), ∀ (x : ℚ) (hx : x ∈ noGoC_Z2), φ ⟨x, hx⟩ = noGoC_res k x :=
  ⟨{  toFun := fun x ↦ noGoC_res k x.1
      map_one' := noGoC_res_one k
      map_mul' := fun x y ↦ noGoC_res_mul k x.2 y.2
      map_zero' := noGoC_res_zero k
      map_add' := fun x y ↦ noGoC_res_add k x.2 y.2 }, fun _ _ ↦ rfl⟩

/-- The residue of `-x`. -/
theorem noGoC_res_neg (k : ℕ) {x : ℚ} (hx : x ∈ noGoC_Z2) :
    noGoC_res k (-x) = -noGoC_res k x := by
  have h := noGoC_res_add k hx (neg_mem hx)
  rw [add_neg_cancel, noGoC_res_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- Residues are compatible with subtraction on `ℤ_(2)`. -/
theorem noGoC_res_sub (k : ℕ) {x y : ℚ} (hx : x ∈ noGoC_Z2) (hy : y ∈ noGoC_Z2) :
    noGoC_res k (x - y) = noGoC_res k x - noGoC_res k y := by
  rw [sub_eq_add_neg, noGoC_res_add k hx (neg_mem hy), noGoC_res_neg k hy, ← sub_eq_add_neg]

/-- Residues of finite sums of elements of `ℤ_(2)`. -/
theorem noGoC_res_sum (k : ℕ) {ι : Type*} (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, x i ∈ noGoC_Z2) :
    noGoC_res k (∑ i ∈ s, x i) = ∑ i ∈ s, noGoC_res k (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [noGoC_res_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      noGoC_res_add k (hx a (Finset.mem_insert_self a s))
        (sum_mem fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)]

/-- The residue of `x · a` for an integer `a`. -/
theorem noGoC_res_mul_intCast (k : ℕ) {x : ℚ} (hx : x ∈ noGoC_Z2) (a : ℤ) :
    noGoC_res k (x * (a : ℚ)) = noGoC_res k x * (a : ZMod (2 ^ k)) := by
  rw [noGoC_res_mul k hx (noGoC_intCast_mem_Z2 a), noGoC_res_intCast]

/-- `x ∈ 2^k ℤ_(2)` iff `x ∈ ℤ_(2)` has residue `0` modulo `2^k`. -/
theorem noGoC_res_eq_zero_iff (k : ℕ) {x : ℚ} (hx : x ∈ noGoC_Z2) :
    noGoC_res k x = 0 ↔ x / 2 ^ k ∈ noGoC_Z2 := by
  constructor
  · intro h
    have h1 := noGoC_res_mul_den k hx
    rw [h, zero_mul] at h1
    have h2 : ((2 ^ k : ℕ) : ℤ) ∣ x.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1.symm
    obtain ⟨c, hc⟩ := h2
    have e : x / 2 ^ k = (c : ℚ) / x.den := by
      have hxq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
      conv_lhs => rw [← Rat.num_div_den x, hc]
      push_cast
      field_simp
    rw [e]
    exact noGoC_div_mem_Z2 c (noGoC_mem_Z2_iff.mp hx)
  · intro h
    have e : x = ((2 ^ k : ℤ) : ℚ) * (x / 2 ^ k) := by
      push_cast
      field_simp
    rw [e, noGoC_res_mul k (noGoC_intCast_mem_Z2 _) h, noGoC_res_intCast]
    have h0 : ((2 ^ k : ℤ) : ZMod (2 ^ k)) = 0 := by
      have := ZMod.natCast_self (2 ^ k)
      exact_mod_cast this
    rw [h0, zero_mul]

/-- A number of `2 ℤ_(2)` multiplied by `2^(k-1)`-divisible data: `2^k ℤ_(2)` has residue `0`. -/
theorem noGoC_res_eq_zero (k : ℕ) (a : ℤ) (b : ℕ) (hb : Odd b) :
    noGoC_res k (2 ^ k * (a : ℚ) / b) = 0 := by
  have e : (2 : ℚ) ^ k * (a : ℚ) / b = ((2 ^ k * a : ℤ) : ℚ) / b := by push_cast; ring
  rw [e]
  apply noGoC_res_unique k _ hb
  have h0 : ((2 ^ k : ℤ) : ZMod (2 ^ k)) = 0 := by
    have := ZMod.natCast_self (2 ^ k)
    exact_mod_cast this
  rw [zero_mul, Int.cast_mul, h0, zero_mul]

/-- Reduction of residues: the canonical map `ℤ/2^(k+e) → ℤ/2^k` sends the residue modulo
`2^(k+e)` of `x ∈ ℤ_(2)` to its residue modulo `2^k`. -/
theorem noGoC_res_cast (k e : ℕ) {x : ℚ} (hx : x ∈ noGoC_Z2) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right k e)) (ZMod (2 ^ k))
      (noGoC_res (k + e) x) = noGoC_res k x := by
  have h := congrArg (ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right k e)) (ZMod (2 ^ k)))
    (noGoC_res_mul_den (k + e) hx)
  rw [map_mul, map_natCast, map_intCast] at h
  exact (noGoC_res_eq_of_mul_den k hx h).symm

/-- Exact division by `2^e` as a map of residues: for `x ∈ ℤ_(2)`, the residue of `x` modulo
`2^k` is obtained from the residue `r` of `2^e x` modulo `2^(k+e)` as `⌊val(r) / 2^e⌋`. -/
theorem noGoC_res_two_pow_mul (k e : ℕ) {x : ℚ} (hx : x ∈ noGoC_Z2) :
    (((noGoC_res (k + e) (2 ^ e * x)).val / 2 ^ e : ℕ) : ZMod (2 ^ k)) = noGoC_res k x := by
  set r : ZMod (2 ^ (k + e)) := noGoC_res (k + e) x with hr
  have h1 : noGoC_res (k + e) (2 ^ e * x) = ((2 ^ e * r.val : ℕ) : ZMod (2 ^ (k + e))) := by
    have e1 : (2 : ℚ) ^ e * x = ((2 ^ e : ℤ) : ℚ) * x := by push_cast; ring
    rw [e1, noGoC_res_mul (k + e) (noGoC_intCast_mem_Z2 _) hx, noGoC_res_intCast, ← hr]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have h2 : ∀ v : ℕ, (2 ^ e * v) % 2 ^ (k + e) = 2 ^ e * (v % 2 ^ k) := by
    intro v
    rw [pow_add, mul_comm (2 ^ k) (2 ^ e), Nat.mul_mod_mul_left]
  rw [h1, ZMod.val_natCast, h2, Nat.mul_div_cancel_left _ (by positivity), ZMod.natCast_mod,
    ZMod.natCast_val, ← ZMod.castHom_apply (h := pow_dvd_pow 2 (Nat.le_add_right k e)), hr,
    noGoC_res_cast k e hx]

/-- `2 v ≤ 2^v` for `v ≥ 1`. -/
theorem noGoC_two_mul_le_two_pow {v : ℕ} (hv : 1 ≤ v) : 2 * v ≤ 2 ^ v := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have h : w < 2 ^ w := Nat.lt_pow_self (by norm_num)
  rw [pow_succ]
  omega

/-- `(-1)^(l+1) 2^l / l ∈ 2 ℤ_(2)` for `l ≥ 1`, and it is `≡ 0 (mod 2^k)` for `l ≥ 2k`. -/
theorem noGoC_logCoeff (k l : ℕ) (hl : 1 ≤ l) :
    noGoC_TwoDvd ((-1) ^ (l + 1) * 2 ^ l / l) ∧
      (2 * k ≤ l → noGoC_res k ((-1) ^ (l + 1) * 2 ^ l / l) = 0) := by
  have hl0 : (l : ℚ) ≠ 0 := by
    have : l ≠ 0 := by omega
    exact_mod_cast this
  have hsign : ((-1 : ℚ)) ^ (l + 1) ∈ noGoC_Z2 := by
    have := noGoC_intCast_mem_Z2 ((-1) ^ (l + 1))
    exact_mod_cast this
  have htwo : noGoC_TwoDvd ((-1) ^ (l + 1) * 2 ^ l / l) := by
    obtain ⟨r, rfl⟩ : ∃ r, l = r + 1 := ⟨l - 1, by omega⟩
    have h := natCast_pow_div_succ_mem_pLocal Nat.prime_two r
    have e : ((-1 : ℚ)) ^ (r + 1 + 1) * 2 ^ (r + 1) / ((r + 1 : ℕ) : ℚ) / 2 =
        (-1) ^ (r + 1 + 1) * (((2 : ℕ) : ℚ) ^ r / ((r + 1 : ℕ) : ℚ)) := by
      push_cast
      field_simp
      ring
    rw [noGoC_TwoDvd, e]
    exact mul_mem hsign h
  refine ⟨htwo, fun hkl ↦ ?_⟩
  rw [noGoC_res_eq_zero_iff k (noGoC_mem_Z2_of_twoDvd htwo)]
  obtain ⟨v, m, hm, hr⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := l) (by omega) 2 (by norm_num)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero 2)
  have hvl : 2 ^ v ≤ l := by
    rw [hr]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
  have hvk : v + k ≤ l := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · omega
    · have := noGoC_two_mul_le_two_pow hv
      omega
  obtain ⟨d, hd⟩ : ∃ d, l = d + v + k := ⟨l - (v + k), by omega⟩
  have hpow : (2 : ℚ) ^ l = 2 ^ d * 2 ^ v * 2 ^ k := by rw [hd, pow_add, pow_add]
  have hlq : (l : ℚ) = 2 ^ v * m := by exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) hr
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  apply mem_pLocal_of_natCast_mul_eq_intCast Nat.prime_two hm (k := m)
    (z := (-1) ^ (l + 1) * 2 ^ d)
  rw [hpow, hlq]
  push_cast
  field_simp

/-! ### Sequences with a finite binary kernel -/

/-- Shift of an automatic sequence (bounded affine summation over the single index `n + 1`, as
for `h_n = E_{n+1}` in stage AO). The kernel of the shifted sequence consists of kernel elements
of `a` and of their shifts, so no hypothesis on the output set is used. -/
theorem noGoC_isAuto_shift {R : Type*} [CommSemiring R] [Fintype R] (a : ℕ → R)
    (h : cubAL_IsAuto (cubAL_ofSeq a)) : cubAL_IsAuto (cubAL_ofSeq fun n ↦ a (n + 1)) := by
  rw [cubAL_isAuto_ofSeq_iff] at h ⊢
  refine (h.union (h.image fun g n ↦ g (n + 1))).subset ?_
  rintro g ⟨e, r, hr, rfl⟩
  by_cases hr1 : r + 1 < 2 ^ e
  · exact Or.inl ⟨e, r + 1, hr1, rfl⟩
  · have hr2 : r + 1 = 2 ^ e := by omega
    refine Or.inr ⟨fun n ↦ a (2 ^ e * n + 0), ⟨e, 0, by positivity, rfl⟩, ?_⟩
    funext n
    simp only
    congr 1
    rw [add_assoc, hr2]
    ring

/-- Dilation `n ↦ [2 ∣ n] a(n/2)` of an automatic sequence. -/
theorem noGoC_isAuto_dilate {R : Type*} [Zero R] (a : ℕ → R)
    (h : cubAL_IsAuto (cubAL_ofSeq a)) :
    cubAL_IsAuto (cubAL_ofSeq fun n ↦ if 2 ∣ n then a (n / 2) else 0) := by
  rw [cubAL_isAuto_ofSeq_iff] at h ⊢
  refine ((h.insert (fun n ↦ if 2 ∣ n then a (n / 2) else 0)).insert (fun _ ↦ 0)).subset ?_
  rintro g ⟨e, r, hr, rfl⟩
  rcases e with _ | e
  · have hr0 : r = 0 := by simpa using hr
    subst hr0
    refine Or.inr (Or.inl ?_)
    funext n
    simp
  · by_cases hpar : 2 ∣ r
    · obtain ⟨s, rfl⟩ := hpar
      refine Or.inr (Or.inr ⟨e, s, ?_, ?_⟩)
      · rw [pow_succ] at hr
        omega
      · funext n
        have e1 : 2 ^ (e + 1) * n + 2 * s = 2 * (2 ^ e * n + s) := by ring
        simp only [e1, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos]
    · refine Or.inl ?_
      funext n
      have hnd : ¬ 2 ∣ 2 ^ (e + 1) * n + r := by
        rw [Nat.dvd_add_right (Dvd.dvd.mul_right (dvd_pow_self 2 (Nat.succ_ne_zero e)) n)]
        exact hpar
      simp only [hnd, ↓reduceIte]

/-- The sequence supported at `0` has a finite binary kernel. -/
theorem noGoC_isAuto_single {R : Type*} [Zero R] (c : R) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ if n = 0 then c else 0) := by
  rw [cubAL_isAuto_ofSeq_iff]
  refine ((Set.finite_singleton (fun _ : ℕ ↦ (0 : R))).insert
    (fun n ↦ if n = 0 then c else 0)).subset ?_
  rintro g ⟨e, r, hr, rfl⟩
  by_cases h0 : r = 0
  · subst h0
    refine Or.inl ?_
    funext n
    simp
  · refine Or.inr ?_
    funext n
    simp [h0]

/-! ### Closure of `noGoC_AutoMod` -/

/-- The zero sequence. -/
theorem noGoC_autoMod_zero : noGoC_AutoMod fun _ ↦ 0 :=
  ⟨fun _ ↦ zero_mem _, fun _ ↦ cubAL_isAuto_const _⟩

/-- Sums. -/
theorem noGoC_autoMod_add {y y' : ℕ → ℚ} (h : noGoC_AutoMod y) (h' : noGoC_AutoMod y') :
    noGoC_AutoMod fun n ↦ y n + y' n := by
  refine ⟨fun n ↦ add_mem (h.1 n) (h'.1 n), fun k ↦ ?_⟩
  have h2 := cubAL_isAuto_map₂ (fun a b : ZMod (2 ^ k) ↦ a + b) (h.2 k) (h'.2 k)
  have e : (cubAL_ofSeq fun n ↦ noGoC_res k (y n + y' n)) = fun n ↦
      (fun a b : ZMod (2 ^ k) ↦ a + b) (cubAL_ofSeq (fun n ↦ noGoC_res k (y n)) n)
        (cubAL_ofSeq (fun n ↦ noGoC_res k (y' n)) n) := by
    funext n
    exact noGoC_res_add k (h.1 _) (h'.1 _)
  rw [e]
  exact h2

/-- Finite sums. -/
theorem noGoC_autoMod_sum {ι : Type*} (s : Finset ι) (y : ι → ℕ → ℚ)
    (h : ∀ i ∈ s, noGoC_AutoMod (y i)) : noGoC_AutoMod fun n ↦ ∑ i ∈ s, y i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using noGoC_autoMod_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact noGoC_autoMod_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Multiples by a constant of `ℤ_(2)`. -/
theorem noGoC_autoMod_smul (q : ℚ) (hq : q ∈ noGoC_Z2) {y : ℕ → ℚ} (h : noGoC_AutoMod y) :
    noGoC_AutoMod fun n ↦ q * y n := by
  refine ⟨fun n ↦ mul_mem hq (h.1 n), fun k ↦ ?_⟩
  have h2 := cubAL_isAuto_comp (fun a : ZMod (2 ^ k) ↦ noGoC_res k q * a) (h.2 k)
  have e : (cubAL_ofSeq fun n ↦ noGoC_res k (q * y n)) = fun n ↦
      (fun a : ZMod (2 ^ k) ↦ noGoC_res k q * a) (cubAL_ofSeq (fun n ↦ noGoC_res k (y n)) n) := by
    funext n
    exact noGoC_res_mul k hq (h.1 _)
  rw [e]
  exact h2

/-- Negatives. -/
theorem noGoC_autoMod_neg {y : ℕ → ℚ} (h : noGoC_AutoMod y) : noGoC_AutoMod fun n ↦ -y n := by
  have h2 := noGoC_autoMod_smul (-1) (neg_mem (one_mem _)) h
  simpa using h2

/-- Differences. -/
theorem noGoC_autoMod_sub {y y' : ℕ → ℚ} (h : noGoC_AutoMod y) (h' : noGoC_AutoMod y') :
    noGoC_AutoMod fun n ↦ y n - y' n := by
  have h2 := noGoC_autoMod_add h (noGoC_autoMod_neg h')
  simpa [sub_eq_add_neg] using h2

/-- Exact division by a power of two: if `2^e y` is automatic modulo every power of two and `y`
is `2`-integral, then `y` is automatic modulo every power of two. -/
theorem noGoC_autoMod_of_two_pow_mul (e : ℕ) {y : ℕ → ℚ} (hy : ∀ n, y n ∈ noGoC_Z2)
    (h : noGoC_AutoMod fun n ↦ 2 ^ e * y n) : noGoC_AutoMod y := by
  refine ⟨hy, fun k ↦ ?_⟩
  have h2 := cubAL_isAuto_comp
    (fun a : ZMod (2 ^ (k + e)) ↦ ((a.val / 2 ^ e : ℕ) : ZMod (2 ^ k))) (h.2 (k + e))
  have e1 : (cubAL_ofSeq fun n ↦ noGoC_res k (y n)) = fun n ↦
      (fun a : ZMod (2 ^ (k + e)) ↦ ((a.val / 2 ^ e : ℕ) : ZMod (2 ^ k)))
        (cubAL_ofSeq (fun n ↦ noGoC_res (k + e) (2 ^ e * y n)) n) := by
    funext n
    exact (noGoC_res_two_pow_mul k e (hy _)).symm
  rw [e1]
  exact h2

/-- The sequence supported at `0`. -/
theorem noGoC_autoMod_single (q : ℚ) (hq : q ∈ noGoC_Z2) :
    noGoC_AutoMod fun n ↦ if n = 0 then q else 0 := by
  refine ⟨fun n ↦ ?_, fun k ↦ ?_⟩
  · beta_reduce
    split_ifs
    · exact hq
    · exact zero_mem _
  · have e : (fun n : ℕ ↦ noGoC_res k (if n = 0 then q else 0)) =
        fun n ↦ if n = 0 then noGoC_res k q else 0 := by
      funext n
      split_ifs
      · rfl
      · exact noGoC_res_zero k
    rw [e]
    exact noGoC_isAuto_single _

/-- Shifts. -/
theorem noGoC_autoMod_shift {y : ℕ → ℚ} (h : noGoC_AutoMod y) :
    noGoC_AutoMod fun n ↦ y (n + 1) :=
  ⟨fun n ↦ h.1 (n + 1), fun k ↦ noGoC_isAuto_shift (fun n ↦ noGoC_res k (y n)) (h.2 k)⟩

/-- Dilations `n ↦ [2 ∣ n] y(n/2)`. -/
theorem noGoC_autoMod_dilate {y : ℕ → ℚ} (h : noGoC_AutoMod y) :
    noGoC_AutoMod fun n ↦ if 2 ∣ n then y (n / 2) else 0 := by
  refine ⟨fun n ↦ ?_, fun k ↦ ?_⟩
  · beta_reduce
    split_ifs
    · exact h.1 _
    · exact zero_mem _
  · have e : (fun n : ℕ ↦ noGoC_res k (if 2 ∣ n then y (n / 2) else 0)) =
        fun n ↦ if 2 ∣ n then noGoC_res k (y (n / 2)) else 0 := by
      funext n
      split_ifs
      · rfl
      · exact noGoC_res_zero k
    rw [e]
    exact noGoC_isAuto_dilate (fun n ↦ noGoC_res k (y n)) (h.2 k)

/-- The coefficients of the defect. -/
theorem noGoC_coeff_defect (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (noGoC_defect F) =
      (if 2 ∣ n then PowerSeries.coeff (n / 2) F else 0) - 2 * PowerSeries.coeff n F := by
  rw [noGoC_defect, map_sub, PowerSeries.coeff_expand, map_nsmul, nsmul_eq_mul]
  norm_num

/-- The defect of a series that is automatic modulo every power of two. -/
theorem noGoC_autoMod_defect {F : PowerSeries ℚ}
    (h : noGoC_AutoMod fun n ↦ PowerSeries.coeff n F) :
    noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect F) := by
  have h2 : (2 : ℚ) ∈ noGoC_Z2 := by exact_mod_cast noGoC_intCast_mem_Z2 2
  have h3 := noGoC_autoMod_sub (noGoC_autoMod_dilate h) (noGoC_autoMod_smul 2 h2 h)
  have e : (fun n ↦ PowerSeries.coeff n (noGoC_defect F)) = fun n ↦
      (if 2 ∣ n then PowerSeries.coeff (n / 2) F else 0) - 2 * PowerSeries.coeff n F := by
    funext n
    exact noGoC_coeff_defect F n
  rw [e]
  exact h3

/-- The defect is additive. -/
theorem noGoC_defect_add (F G : PowerSeries ℚ) :
    noGoC_defect (F + G) = noGoC_defect F + noGoC_defect G := by
  rw [noGoC_defect, noGoC_defect, noGoC_defect, map_add, smul_add]
  ring

/-- The defect commutes with multiplication by a rational constant. -/
theorem noGoC_defect_smul (q : ℚ) (F : PowerSeries ℚ) :
    noGoC_defect (q • F) = q • noGoC_defect F := by
  rw [noGoC_defect, noGoC_defect, map_smul, smul_sub, smul_comm 2 q F]

end Ising3D
