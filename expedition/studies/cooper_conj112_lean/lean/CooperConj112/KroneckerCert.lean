/-
  CooperConj112/KroneckerCert.lean
  Provably sound Kronecker base-B (B = 2^20 = 1,048,576) packed-Nat polynomial engine
  for exact truncated q-series arithmetic modulo m in Pure-Init Lean 4.36.0.

  Key design:
    - `PackedMod N m x f` asserts that `x : Nat` canonically encodes `f : FPS` mod `m`
      on degrees `0 .. N` in base `B = 2^20`.
    - `packNat_lt`, `lane_packNat`, `packNat_lane_eq` prove exact base-B uniqueness.
    - `packedMod_mul`, `packedMod_add`, `packedMod_sub`, `packedMod_scale`, `packedMod_stretch`
      bridge fast radix-8 packed `Nat` operations directly to mathematical `FPS` operations
      with ZERO trust gap, ZERO `native_decide`, ZERO `Classical.choice`, ZERO `sorry`.

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide, zero set_option.
-/

import CooperConj112.SturmBounds
import CooperConj112.FormalSeries

namespace CooperConj112

/-! ## 1. Base-B Constants and Packed Radix-8 Operations -/

/-- Kronecker packing radix `B = 2^20 = 1,048,576`.
    For `N ≤ 405` and `m ≤ 25`, every unreduced Cauchy convolution coefficient satisfies
    `(N + 1) * (m - 1)^2 ≤ 406 * 576 = 233,856 < B`, guaranteeing zero inter-lane carry. -/
def B : Nat := 1048576

/-- Named wrapper `Bpow k = B ^ k` (avoids Lean elaborator literal-exponent threshold warnings for `k > 256`). -/
def Bpow (k : Nat) : Nat := B ^ k

theorem Bpow_eq (k : Nat) : Bpow k = B ^ k := rfl
theorem Bpow_zero : Bpow 0 = 1 := rfl
theorem Bpow_one : Bpow 1 = B := Nat.pow_one B
theorem Bpow_succ (k : Nat) : Bpow (k + 1) = Bpow k * B := Nat.pow_succ B k
theorem Bpow_add (a b : Nat) : Bpow (a + b) = Bpow a * Bpow b := Nat.pow_add B a b

theorem B_pos : 0 < B := by unfold B; omega
theorem B_gt_one : 1 < B := by unfold B; omega
theorem Bpow_pos (k : Nat) : 0 < Bpow k := Nat.pow_pos B_pos
theorem Bpow_le_Bpow {a b : Nat} (h : a ≤ b) : Bpow a ≤ Bpow b := Nat.pow_le_pow_right B_pos h
theorem Bpow_lt_Bpow {a b : Nat} (h : a < b) : Bpow a < Bpow b := nat_pow_lt_pow_right B_gt_one h

def B2 : Nat := B * B
def B3 : Nat := B2 * B
def B4 : Nat := B2 * B2
def B5 : Nat := B4 * B
def B6 : Nat := B4 * B2
def B7 : Nat := B6 * B
def B8 : Nat := B4 * B4
def B16 : Nat := B8 * B8
def B24 : Nat := B16 * B8
def B32 : Nat := B16 * B16
def B40 : Nat := B32 * B8
def B48 : Nat := B32 * B16
def B56 : Nat := B48 * B8
def B64 : Nat := B32 * B32
def B128 : Nat := B64 * B64
def B192 : Nat := B128 * B64
def B256 : Nat := B128 * B128
def B320 : Nat := B256 * B64
def B384 : Nat := B256 * B128
def B448 : Nat := B384 * B64

theorem B_pows_eq :
    B2 = Bpow 2 ∧ B3 = Bpow 3 ∧ B4 = Bpow 4 ∧ B5 = Bpow 5 ∧ B6 = Bpow 6 ∧ B7 = Bpow 7 ∧
    B8 = Bpow 8 ∧ B16 = Bpow 16 ∧ B24 = Bpow 24 ∧ B32 = Bpow 32 ∧ B40 = Bpow 40 ∧
    B48 = Bpow 48 ∧ B56 = Bpow 56 ∧ B64 = Bpow 64 ∧ B128 = Bpow 128 ∧ B192 = Bpow 192 ∧
    B256 = Bpow 256 ∧ B320 = Bpow 320 ∧ B384 = Bpow 384 ∧ B448 = Bpow 448 := by
  have h2 : B2 = Bpow 2 := by unfold B2; rw [Bpow_succ, Bpow_one]
  have h3 : B3 = Bpow 3 := by unfold B3; rw [h2, ← Bpow_succ]
  have h4 : B4 = Bpow 4 := by unfold B4; rw [h2, ← Bpow_add]
  have h5 : B5 = Bpow 5 := by unfold B5; rw [h4, ← Bpow_succ]
  have h6 : B6 = Bpow 6 := by unfold B6; rw [h4, h2, ← Bpow_add]
  have h7 : B7 = Bpow 7 := by unfold B7; rw [h6, ← Bpow_succ]
  have h8 : B8 = Bpow 8 := by unfold B8; rw [h4, ← Bpow_add]
  have h16 : B16 = Bpow 16 := by unfold B16; rw [h8, ← Bpow_add]
  have h24 : B24 = Bpow 24 := by unfold B24; rw [h16, h8, ← Bpow_add]
  have h32 : B32 = Bpow 32 := by unfold B32; rw [h16, ← Bpow_add]
  have h40 : B40 = Bpow 40 := by unfold B40; rw [h32, h8, ← Bpow_add]
  have h48 : B48 = Bpow 48 := by unfold B48; rw [h32, h16, ← Bpow_add]
  have h56 : B56 = Bpow 56 := by unfold B56; rw [h48, h8, ← Bpow_add]
  have h64 : B64 = Bpow 64 := by unfold B64; rw [h32, ← Bpow_add]
  have h128 : B128 = Bpow 128 := by unfold B128; rw [h64, ← Bpow_add]
  have h192 : B192 = Bpow 192 := by unfold B192; rw [h128, h64, ← Bpow_add]
  have h256 : B256 = Bpow 256 := by unfold B256; rw [h128, ← Bpow_add]
  have h320 : B320 = Bpow 320 := by unfold B320; rw [h256, h64, ← Bpow_add]
  have h384 : B384 = Bpow 384 := by unfold B384; rw [h256, h128, ← Bpow_add]
  have h448 : B448 = Bpow 448 := by unfold B448; rw [h384, h64, ← Bpow_add]
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h16, h24, h32, h40, h48, h56, h64, h128, h192, h256, h320, h384, h448⟩

/-- Binary exponentiation with structural fuel (depth ≤ 12). -/
def powBinAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then acc * base else acc
      powBinAux fuel (base * base) (exp / 2) acc'

def powB (n : Nat) : Nat := powBinAux 12 B n 1

theorem powBinAux_spec :
    ∀ fuel base exp acc : Nat, exp < 2 ^ fuel →
      powBinAux fuel base exp acc = acc * base ^ exp := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp acc hexp
    have h0 : exp = 0 := by omega
    subst h0
    unfold powBinAux
    rw [Nat.pow_zero, Nat.mul_one]
  | succ fuel ih =>
    intro base exp acc hexp
    unfold powBinAux
    by_cases he0 : exp = 0
    · subst he0
      rw [show ((0 : Nat) == 0) = true from rfl, if_true_eq, Nat.pow_zero, Nat.mul_one]
    · have hne : (exp == 0) = false := nat_beq_false he0
      rw [hne, if_false_eq]
      have hhalf : exp / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
        omega
      rw [ih (base * base) (exp / 2) _ hhalf]
      have hsq : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
        have h2 : base * base = base ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
        rw [h2, ← Nat.pow_mul]
      rw [hsq]
      by_cases hodd : exp % 2 = 1
      · have hbo : (exp % 2 == 1) = true := nat_beq_true hodd
        rw [hbo, if_true_eq, Nat.mul_assoc]
        have heq : 2 * (exp / 2) + 1 = exp := by omega
        have hpow : base * base ^ (2 * (exp / 2)) = base ^ exp := by
          rw [Nat.mul_comm, ← Nat.pow_succ]
          exact congrArg (Nat.pow base) heq
        rw [hpow]
      · have hbo : (exp % 2 == 1) = false := nat_beq_false hodd
        rw [hbo, if_false_eq]
        have heq : 2 * (exp / 2) = exp := by omega
        rw [heq]

theorem powB_eq (n : Nat) (hn : n < 4096) : powB n = Bpow n := by
  unfold powB Bpow
  rw [powBinAux_spec 12 B n 1 (by omega), Nat.one_mul]

/-- Extract the `k`-th base-`B` lane of `x`. -/
def lane (x k : Nat) : Nat := (x / Bpow k) % B

/-- Radix-8 reduction modulo `m` across 1, 8, 64, and 512 base-`B` lanes (recursion depth = 0). -/
def red1 (m x : Nat) : Nat := (x % B) % m

def red8 (m x : Nat) : Nat :=
  red1 m x +
  red1 m (x / B) * B +
  red1 m (x / B2) * B2 +
  red1 m (x / B3) * B3 +
  red1 m (x / B4) * B4 +
  red1 m (x / B5) * B5 +
  red1 m (x / B6) * B6 +
  red1 m (x / B7) * B7

def red64 (m x : Nat) : Nat :=
  red8 m (x % B8) +
  red8 m ((x / B8) % B8) * B8 +
  red8 m ((x / B16) % B8) * B16 +
  red8 m ((x / B24) % B8) * B24 +
  red8 m ((x / B32) % B8) * B32 +
  red8 m ((x / B40) % B8) * B40 +
  red8 m ((x / B48) % B8) * B48 +
  red8 m ((x / B56) % B8) * B56

def red512 (m x : Nat) : Nat :=
  red64 m (x % B64) +
  red64 m ((x / B64) % B64) * B64 +
  red64 m ((x / B128) % B64) * B128 +
  red64 m ((x / B192) % B64) * B192 +
  red64 m ((x / B256) % B64) * B256 +
  red64 m ((x / B320) % B64) * B320 +
  red64 m ((x / B384) % B64) * B384 +
  red64 m ((x / B448) % B64) * B448

/-- All-ones vector across 512 base-`B` lanes (for borrow-free subtraction). -/
def ones8 : Nat := 1 + B + B2 + B3 + B4 + B5 + B6 + B7
def ones64 : Nat := ones8 + ones8 * B8 + ones8 * B16 + ones8 * B24 + ones8 * B32 + ones8 * B40 + ones8 * B48 + ones8 * B56
def ones512 : Nat := ones64 + ones64 * B64 + ones64 * B128 + ones64 * B192 + ones64 * B256 + ones64 * B320 + ones64 * B384 + ones64 * B448

/-- Packed polynomial operations truncated to `lenMask = Bpow (N+1)` and reduced mod `m`. -/
def mul512 (lenMask m a b : Nat) : Nat := red512 m ((a * b) % lenMask)
def add512 (lenMask m a b : Nat) : Nat := red512 m ((a + b) % lenMask)
def sub512 (lenMask m a b : Nat) : Nat := red512 m ((a + m * ones512 - b) % lenMask)
def scale512 (lenMask m c a : Nat) : Nat := red512 m ((c * a) % lenMask)

/-- Radix-8 `V_p` stretch: maps `∑_{i=0}^{255} c_i B^i` to `∑_{i=0}^{255} c_i (B^p)^i` mod `lenMask`. -/
def stretch8 (bp x : Nat) : Nat :=
  let bp2 := bp * bp
  let bp3 := bp2 * bp
  let bp4 := bp2 * bp2
  let bp5 := bp4 * bp
  let bp6 := bp4 * bp2
  let bp7 := bp6 * bp
  (x % B) +
  ((x / B) % B) * bp +
  ((x / B2) % B) * bp2 +
  ((x / B3) % B) * bp3 +
  ((x / B4) % B) * bp4 +
  ((x / B5) % B) * bp5 +
  ((x / B6) % B) * bp6 +
  ((x / B7) % B) * bp7

def stretch64 (bp lenMask x : Nat) : Nat :=
  let bp8 := powBinAux 12 bp 8 1 % lenMask
  let bp16 := (bp8 * bp8) % lenMask
  let bp24 := (bp16 * bp8) % lenMask
  let bp32 := (bp16 * bp16) % lenMask
  let bp40 := (bp32 * bp8) % lenMask
  let bp48 := (bp32 * bp16) % lenMask
  let bp56 := (bp48 * bp8) % lenMask
  ((stretch8 bp (x % B8)) +
   (stretch8 bp ((x / B8) % B8)) * bp8 +
   (stretch8 bp ((x / B16) % B8)) * bp16 +
   (stretch8 bp ((x / B24) % B8)) * bp24 +
   (stretch8 bp ((x / B32) % B8)) * bp32 +
   (stretch8 bp ((x / B40) % B8)) * bp40 +
   (stretch8 bp ((x / B48) % B8)) * bp48 +
   (stretch8 bp ((x / B56) % B8)) * bp56) % lenMask

def stretch512 (lenMask p x : Nat) : Nat :=
  let bp := powB p
  let bp64 := powBinAux 12 bp 64 1 % lenMask
  let bp128 := (bp64 * bp64) % lenMask
  let bp192 := (bp128 * bp64) % lenMask
  ((stretch64 bp lenMask (x % B64)) +
   (stretch64 bp lenMask ((x / B64) % B64)) * bp64 +
   (stretch64 bp lenMask ((x / B128) % B64)) * bp128 +
   (stretch64 bp lenMask ((x / B192) % B64)) * bp192) % lenMask

/-! ## 2. Base-B Packing Theory (`packNat` Uniqueness) -/

/-- Canonical base-`B` packing `∑_{i=0}^{n-1} a_i * B^i`. -/
def packNat (n : Nat) (a : Nat → Nat) : Nat :=
  sumNatUpTo n (fun i => a i * Bpow i)

theorem sumNatUpTo_base (f : Nat → Nat) : sumNatUpTo 0 f = 0 := rfl
theorem sumNatUpTo_succ (n : Nat) (f : Nat → Nat) :
    sumNatUpTo (n + 1) f = sumNatUpTo n f + f n := rfl

theorem sumNatUpTo_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumNatUpTo n f = sumNatUpTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumNatUpTo_succ, sumNatUpTo_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumNatUpTo_zero (n : Nat) : sumNatUpTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumNatUpTo_succ, ih]

theorem sumNatUpTo_add (n : Nat) (f g : Nat → Nat) :
    sumNatUpTo n (fun i => f i + g i) = sumNatUpTo n f + sumNatUpTo n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumNatUpTo_succ, sumNatUpTo_succ, sumNatUpTo_succ, ih]; omega

theorem sumNatUpTo_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNatUpTo n (fun i => c * f i) = c * sumNatUpTo n f := by
  induction n with
  | zero => rw [sumNatUpTo_base, sumNatUpTo_base, Nat.mul_zero]
  | succ k ih => rw [sumNatUpTo_succ, sumNatUpTo_succ, ih, Nat.mul_add]

theorem sumNatUpTo_mul_right (n c : Nat) (f : Nat → Nat) :
    sumNatUpTo n (fun i => f i * c) = sumNatUpTo n f * c := by
  induction n with
  | zero => rw [sumNatUpTo_base, sumNatUpTo_base, Nat.zero_mul]
  | succ k ih => rw [sumNatUpTo_succ, sumNatUpTo_succ, ih, Nat.add_mul]

theorem sumNatUpTo_split (a b : Nat) (f : Nat → Nat) :
    sumNatUpTo (a + b) f = sumNatUpTo a f + sumNatUpTo b (fun i => f (a + i)) := by
  induction b with
  | zero => rw [Nat.add_zero, sumNatUpTo_base, Nat.add_zero]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, sumNatUpTo_succ, ih, sumNatUpTo_succ, Nat.add_assoc]

theorem sumNatUpTo_ofNat_eq_sumInt (n : Nat) (f : Nat → Nat) :
    ((sumNatUpTo n f : Nat) : Int) = sumInt n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumNatUpTo_succ, sumInt_succ, ← ih]
    rfl

theorem packNat_lt (n : Nat) (a : Nat → Nat) (ha : ∀ i, i < n → a i < B) :
    packNat n a < Bpow n := by
  induction n with
  | zero =>
    unfold packNat
    rw [sumNatUpTo_base, Bpow_zero]
    omega
  | succ k ih =>
    unfold packNat
    rw [sumNatUpTo_succ]
    have h1 : packNat k a < Bpow k := ih (fun i hi => ha i (by omega))
    have h2 : a k + 1 ≤ B := ha k (by omega)
    have h3 : (a k + 1) * Bpow k ≤ B * Bpow k := Nat.mul_le_mul_right (Bpow k) h2
    have h4 : Bpow (k + 1) = B * Bpow k := by rw [Bpow_succ, Nat.mul_comm]
    rw [Nat.add_mul, Nat.one_mul] at h3
    unfold packNat at h1
    omega

theorem packNat_mod_Bpow (n m : Nat) (a : Nat → Nat) (ha : ∀ i, i < n → a i < B) (hmn : m ≤ n) :
    packNat n a % Bpow m = packNat m a := by
  have hsplit : n = m + (n - m) := by omega
  unfold packNat
  rw [hsplit, sumNatUpTo_split]
  have hhi :
      sumNatUpTo (n - m) (fun i => a (m + i) * Bpow (m + i)) =
      sumNatUpTo (n - m) (fun i => a (m + i) * Bpow i) * Bpow m := by
    rw [← sumNatUpTo_mul_right]
    apply sumNatUpTo_congr
    intro i _
    rw [Bpow_add, Nat.mul_assoc, Nat.mul_comm (Bpow m) (Bpow i), ← Nat.mul_assoc]
  rw [hhi, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (packNat_lt m a (fun i hi => ha i (by omega)))

theorem packNat_div_Bpow (n m : Nat) (a : Nat → Nat) (ha : ∀ i, i < n → a i < B) (hmn : m ≤ n) :
    packNat n a / Bpow m = packNat (n - m) (fun i => a (m + i)) := by
  have hsplit : n = m + (n - m) := by omega
  have hpos : 0 < Bpow m := Bpow_pos m
  have hhi :
      sumNatUpTo (n - m) (fun i => a (m + i) * Bpow (m + i)) =
      sumNatUpTo (n - m) (fun i => a (m + i) * Bpow i) * Bpow m := by
    rw [← sumNatUpTo_mul_right]
    apply sumNatUpTo_congr
    intro i _
    rw [Bpow_add, Nat.mul_assoc, Nat.mul_comm (Bpow m) (Bpow i), ← Nat.mul_assoc]
  have hlt : sumNatUpTo m (fun i => a i * Bpow i) < Bpow m :=
    packNat_lt m a (fun i hi => ha i (by omega))
  calc packNat n a / Bpow m
      = sumNatUpTo (m + (n - m)) (fun i => a i * Bpow i) / Bpow m := by
          unfold packNat; exact congrArg (fun t => sumNatUpTo t (fun i => a i * Bpow i) / Bpow m) hsplit
    _ = (sumNatUpTo m (fun i => a i * Bpow i) + sumNatUpTo (n - m) (fun i => a (m + i) * Bpow i) * Bpow m) / Bpow m := by
          rw [sumNatUpTo_split, hhi]
    _ = sumNatUpTo m (fun i => a i * Bpow i) / Bpow m + sumNatUpTo (n - m) (fun i => a (m + i) * Bpow i) :=
          Nat.add_mul_div_right _ _ hpos
    _ = packNat (n - m) (fun i => a (m + i)) := by
          rw [Nat.div_eq_of_lt hlt, Nat.zero_add]; rfl

theorem lane_packNat (n : Nat) (a : Nat → Nat) (ha : ∀ i, i < n → a i < B) (k : Nat) :
    lane (packNat n a) k = if k < n then a k else 0 := by
  unfold lane
  by_cases hkn : k < n
  · rw [ite_pos hkn, packNat_div_Bpow n k a ha (by omega)]
    have h1 : 1 ≤ n - k := by omega
    have hmod := packNat_mod_Bpow (n - k) 1 (fun i => a (k + i)) (fun i hi => ha (k + i) (by omega)) h1
    rw [Bpow_one] at hmod
    rw [hmod]
    unfold packNat
    rw [sumNatUpTo_succ, sumNatUpTo_base, Nat.zero_add, Bpow_zero, Nat.mul_one]
    change a (k + 0) = a k
    rw [Nat.add_zero]
  · rw [ite_neg hkn]
    have hlt : packNat n a < Bpow k := by
      have h1 := packNat_lt n a ha
      have h2 : Bpow n ≤ Bpow k := Nat.pow_le_pow_right B_pos (by omega)
      omega
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

theorem packNat_lane_eq (n x : Nat) (hx : x < Bpow n) :
    packNat n (lane x) = x := by
  induction n generalizing x with
  | zero =>
    rw [Bpow_zero] at hx
    unfold packNat
    rw [sumNatUpTo_base]
    omega
  | succ k ih =>
    have hdiv_lt : x / B < Bpow k := by
      have hpow : Bpow (k + 1) = Bpow k * B := Bpow_succ k
      rw [hpow] at hx
      exact nat_div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
    have hih := ih (x / B) hdiv_lt
    unfold packNat
    have hsplit : k + 1 = 1 + k := by omega
    rw [hsplit, sumNatUpTo_split]
    have h0 : sumNatUpTo 1 (fun i => lane x i * Bpow i) = x % B := by
      rw [sumNatUpTo_succ, sumNatUpTo_base, Nat.zero_add, Bpow_zero, Nat.mul_one]
      unfold lane
      rw [Bpow_zero, Nat.div_one]
    have htail :
        sumNatUpTo k (fun i => lane x (1 + i) * Bpow (1 + i)) =
        B * packNat k (lane (x / B)) := by
      unfold packNat
      rw [← sumNatUpTo_mul_left]
      apply sumNatUpTo_congr
      intro i _
      have hlane : lane x (1 + i) = lane (x / B) i := by
        unfold lane
        rw [Nat.div_div_eq_div_mul, Bpow_add, Bpow_one]
      rw [hlane, Bpow_add, Bpow_one, Nat.mul_left_comm]
    rw [h0, htail, hih]
    have hdm := Nat.div_add_mod x B
    omega

theorem lane_mod_Bpow (x n k : Nat) :
    lane (x % Bpow n) k = if k < n then lane x k else 0 := by
  unfold lane
  by_cases hkn : k < n
  · rw [ite_pos hkn]
    have hsplit : Bpow n = Bpow k * Bpow (n - k) := by
      rw [← Bpow_add, show k + (n - k) = n by omega]
    have hsub : n - k = 1 + (n - k - 1) := by omega
    have hsplit2 : Bpow (n - k) = B * Bpow (n - k - 1) := by
      calc Bpow (n - k) = Bpow (1 + (n - k - 1)) := congrArg Bpow hsub
        _ = B * Bpow (n - k - 1) := by rw [Bpow_add, Bpow_one]
    have hposk : 0 < Bpow k := Bpow_pos k
    have hdm := Nat.div_add_mod x (Bpow n)
    let q := x / Bpow n
    let r := x % Bpow n
    have hx : x = r + (q * Bpow (n - k)) * Bpow k := by
      calc x = Bpow n * q + r := hdm.symm
        _ = r + Bpow n * q := Nat.add_comm _ _
        _ = r + (Bpow k * Bpow (n - k)) * q := by rw [hsplit]
        _ = r + (q * Bpow (n - k)) * Bpow k := by
              rw [Nat.mul_assoc, Nat.mul_comm (Bpow k), Nat.mul_comm (Bpow (n - k))]
    have hdiv : x / Bpow k = q * Bpow (n - k) + r / Bpow k := by
      calc x / Bpow k = (r + (q * Bpow (n - k)) * Bpow k) / Bpow k := congrArg (fun t => t / Bpow k) hx
        _ = r / Bpow k + q * Bpow (n - k) := Nat.add_mul_div_right _ _ hposk
        _ = q * Bpow (n - k) + r / Bpow k := Nat.add_comm _ _
    change r / Bpow k % B = x / Bpow k % B
    rw [hdiv, hsplit2, ← Nat.mul_assoc, Nat.mul_comm q B, Nat.mul_assoc, Nat.mul_add_mod]
  · rw [ite_neg hkn]
    have hlt1 : x % Bpow n < Bpow n := Nat.mod_lt x (Bpow_pos n)
    have hle : Bpow n ≤ Bpow k := Nat.pow_le_pow_right B_pos (by omega)
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]

theorem lane_div_Bpow (x r k : Nat) : lane (x / Bpow r) k = lane x (k + r) := by
  unfold lane
  rw [Nat.div_div_eq_div_mul, ← Bpow_add, Nat.add_comm r k]

/-! ## 3. Exact Specifications for `red512`, `ones512`, and `stretch512` -/

theorem red8_eq_packNat (m x : Nat) :
    red8 m x = packNat 8 (fun i => lane x i % m) := by
  have hp := B_pows_eq
  unfold red8 red1 packNat
  rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1]
  repeat rw [sumNatUpTo_succ]
  rw [sumNatUpTo_base, Nat.zero_add]
  change x % B % m + x / B % B % m * B + x / Bpow 2 % B % m * Bpow 2 +
         x / Bpow 3 % B % m * Bpow 3 + x / Bpow 4 % B % m * Bpow 4 +
         x / Bpow 5 % B % m * Bpow 5 + x / Bpow 6 % B % m * Bpow 6 +
         x / Bpow 7 % B % m * Bpow 7 =
         lane x 0 % m * Bpow 0 + lane x 1 % m * Bpow 1 + lane x 2 % m * Bpow 2 +
         lane x 3 % m * Bpow 3 + lane x 4 % m * Bpow 4 + lane x 5 % m * Bpow 5 +
         lane x 6 % m * Bpow 6 + lane x 7 % m * Bpow 7
  unfold lane
  rw [Bpow_zero, Nat.div_one, Nat.mul_one, Bpow_one]

theorem red64_eq_packNat (m x : Nat) :
    red64 m x = packNat 64 (fun i => lane x i % m) := by
  have hp := B_pows_eq
  have hblk : ∀ q r, r < 8 → lane ((x / Bpow (8 * q)) % Bpow 8) r = lane x (8 * q + r) := by
    intro q r hr
    rw [lane_mod_Bpow, ite_pos hr, lane_div_Bpow, Nat.add_comm]
  have hstep : ∀ q, red8 m ((x / Bpow (8 * q)) % Bpow 8) * Bpow (8 * q) =
      sumNatUpTo 8 (fun r => (lane x (8 * q + r) % m) * Bpow (8 * q + r)) := by
    intro q
    rw [red8_eq_packNat]
    unfold packNat
    rw [← sumNatUpTo_mul_right]
    apply sumNatUpTo_congr
    intro r hr
    change (lane ((x / Bpow (8 * q)) % Bpow 8) r % m) * Bpow r * Bpow (8 * q) = _
    rw [hblk q r hr, Nat.mul_assoc, ← Bpow_add, Nat.add_comm r (8 * q)]
  have h0 : red8 m (x % B8) = sumNatUpTo 8 (fun r => (lane x r % m) * Bpow r) := by
    have h := hstep 0
    rw [Nat.mul_zero, Bpow_zero, Nat.div_one, Nat.mul_one] at h
    rw [hp.2.2.2.2.2.2.1, h]
    apply sumNatUpTo_congr
    intro r _
    rw [Nat.zero_add]
  unfold red64
  rw [h0, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [hstep 1, hstep 2, hstep 3, hstep 4, hstep 5, hstep 6, hstep 7]
  unfold packNat
  rw [show (64 : Nat) = 56 + 8 by rfl, sumNatUpTo_split,
      show (56 : Nat) = 48 + 8 by rfl, sumNatUpTo_split,
      show (48 : Nat) = 40 + 8 by rfl, sumNatUpTo_split,
      show (40 : Nat) = 32 + 8 by rfl, sumNatUpTo_split,
      show (32 : Nat) = 24 + 8 by rfl, sumNatUpTo_split,
      show (24 : Nat) = 16 + 8 by rfl, sumNatUpTo_split,
      show (16 : Nat) = 8 + 8 by rfl, sumNatUpTo_split]

theorem red512_eq_packNat (m x : Nat) :
    red512 m x = packNat 512 (fun i => lane x i % m) := by
  have hp := B_pows_eq
  have hblk : ∀ q r, r < 64 → lane ((x / Bpow (64 * q)) % Bpow 64) r = lane x (64 * q + r) := by
    intro q r hr
    rw [lane_mod_Bpow, ite_pos hr, lane_div_Bpow, Nat.add_comm]
  have hstep : ∀ q, red64 m ((x / Bpow (64 * q)) % Bpow 64) * Bpow (64 * q) =
      sumNatUpTo 64 (fun r => (lane x (64 * q + r) % m) * Bpow (64 * q + r)) := by
    intro q
    rw [red64_eq_packNat]
    unfold packNat
    rw [← sumNatUpTo_mul_right]
    apply sumNatUpTo_congr
    intro r hr
    change (lane ((x / Bpow (64 * q)) % Bpow 64) r % m) * Bpow r * Bpow (64 * q) = _
    rw [hblk q r hr, Nat.mul_assoc, ← Bpow_add, Nat.add_comm r (64 * q)]
  have h0 : red64 m (x % B64) = sumNatUpTo 64 (fun r => (lane x r % m) * Bpow r) := by
    have h := hstep 0
    rw [Nat.mul_zero, Bpow_zero, Nat.div_one, Nat.mul_one] at h
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h]
    apply sumNatUpTo_congr
    intro r _
    rw [Nat.zero_add]
  unfold red512
  rw [h0,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  rw [hstep 1, hstep 2, hstep 3, hstep 4, hstep 5, hstep 6, hstep 7]
  unfold packNat
  rw [show (512 : Nat) = 448 + 64 by rfl, sumNatUpTo_split,
      show (448 : Nat) = 384 + 64 by rfl, sumNatUpTo_split,
      show (384 : Nat) = 320 + 64 by rfl, sumNatUpTo_split,
      show (320 : Nat) = 256 + 64 by rfl, sumNatUpTo_split,
      show (256 : Nat) = 192 + 64 by rfl, sumNatUpTo_split,
      show (192 : Nat) = 128 + 64 by rfl, sumNatUpTo_split,
      show (128 : Nat) = 64 + 64 by rfl, sumNatUpTo_split]

theorem ones512_eq_packNat : ones512 = packNat 512 (fun _ => 1) := by
  have hp := B_pows_eq
  have h8 : ones8 = packNat 8 (fun _ => 1) := by
    unfold ones8 packNat
    rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1]
    repeat rw [sumNatUpTo_succ]
    rw [sumNatUpTo_base, Nat.zero_add, Bpow_zero, Bpow_one]
    repeat rw [Nat.one_mul]
  have h64 : ones64 = packNat 64 (fun _ => 1) := by
    have hstep : ∀ q, ones8 * Bpow (8 * q) = sumNatUpTo 8 (fun r => 1 * Bpow (8 * q + r)) := by
      intro q
      rw [h8]
      unfold packNat
      rw [← sumNatUpTo_mul_right]
      apply sumNatUpTo_congr
      intro r _
      rw [Nat.one_mul, Nat.one_mul, ← Bpow_add, Nat.add_comm r (8 * q)]
    unfold ones64
    rw [hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [hstep 1, hstep 2, hstep 3, hstep 4, hstep 5, hstep 6, hstep 7, h8]
    unfold packNat
    rw [show (64 : Nat) = 56 + 8 by rfl, sumNatUpTo_split,
        show (56 : Nat) = 48 + 8 by rfl, sumNatUpTo_split,
        show (48 : Nat) = 40 + 8 by rfl, sumNatUpTo_split,
        show (40 : Nat) = 32 + 8 by rfl, sumNatUpTo_split,
        show (32 : Nat) = 24 + 8 by rfl, sumNatUpTo_split,
        show (24 : Nat) = 16 + 8 by rfl, sumNatUpTo_split,
        show (16 : Nat) = 8 + 8 by rfl, sumNatUpTo_split]
  have hstep : ∀ q, ones64 * Bpow (64 * q) = sumNatUpTo 64 (fun r => 1 * Bpow (64 * q + r)) := by
    intro q
    rw [h64]
    unfold packNat
    rw [← sumNatUpTo_mul_right]
    apply sumNatUpTo_congr
    intro r _
    rw [Nat.one_mul, Nat.one_mul, ← Bpow_add, Nat.add_comm r (64 * q)]
  unfold ones512
  rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  rw [hstep 1, hstep 2, hstep 3, hstep 4, hstep 5, hstep 6, hstep 7, h64]
  unfold packNat
  rw [show (512 : Nat) = 448 + 64 by rfl, sumNatUpTo_split,
      show (448 : Nat) = 384 + 64 by rfl, sumNatUpTo_split,
      show (384 : Nat) = 320 + 64 by rfl, sumNatUpTo_split,
      show (320 : Nat) = 256 + 64 by rfl, sumNatUpTo_split,
      show (256 : Nat) = 192 + 64 by rfl, sumNatUpTo_split,
      show (192 : Nat) = 128 + 64 by rfl, sumNatUpTo_split,
      show (128 : Nat) = 64 + 64 by rfl, sumNatUpTo_split]

theorem red512_lt_of_lt (m x n : Nat) (hn : n ≤ 512) (hm : 0 < m) (hmB : m ≤ B) (hx : x < Bpow n) :
    red512 m x < Bpow n := by
  rw [red512_eq_packNat]
  have hsplit : 512 = n + (512 - n) := by omega
  unfold packNat
  rw [hsplit, sumNatUpTo_split]
  have hhi : sumNatUpTo (512 - n) (fun i => (lane x (n + i) % m) * Bpow (n + i)) = 0 := by
    rw [sumNatUpTo_congr (512 - n) _ (fun _ => 0)]
    · exact sumNatUpTo_zero (512 - n)
    · intro i _
      have hle : Bpow n ≤ Bpow (n + i) := Nat.pow_le_pow_right B_pos (by omega)
      have hl : lane x (n + i) = 0 := by
        unfold lane
        rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]
      rw [hl, Nat.zero_mod, Nat.zero_mul]
  rw [hhi, Nat.add_zero]
  exact packNat_lt n (fun i => lane x i % m) (fun i _ => by
    have := Nat.mod_lt (lane x i) hm; omega)

/-! ## 4. The `PackedMod` Invariant and Universal Soundness Theorems -/

/-- `PackedMod N m x f` asserts that `x` canonically encodes `f : FPS` mod `m` on `0 .. N`
    in base `B = 2^20`. -/
def PackedMod (N m x : Nat) (f : FPS) : Prop :=
  x < Bpow (N + 1) ∧
  ∀ k : Nat, k ≤ N → lane x k < m ∧ ((lane x k : Nat) : Int) = f k % (m : Int)

theorem packedMod_rewrite {N m x y : Nat} {f : FPS} (h : PackedMod N m x f) (hxy : x = y) :
    PackedMod N m y f := by
  subst hxy
  exact h

theorem packedMod_congr_fps {N m x : Nat} {f g : FPS}
    (h : PackedMod N m x f) (hfg : ModEqUpTo (m : Int) N f g) :
    PackedMod N m x g := by
  refine ⟨h.1, fun k hk => ?_⟩
  have ⟨hlt, heq⟩ := h.2 k hk
  exact ⟨hlt, heq.trans (hfg k hk)⟩

/-- Core extraction theorem: if `PackedMod N m 0 f`, then `f k ≡ 0 (mod m)` for ALL `0 ≤ k ≤ N`. -/
theorem packedMod_zero_implies_modEqUpTo {N m : Nat} {f : FPS}
    (h : PackedMod N m 0 f) : ∀ k : Nat, k ≤ N → f k % (m : Int) = 0 := by
  intro k hk
  have heq := (h.2 k hk).2
  have h0 : lane 0 k = 0 := by unfold lane; rw [Nat.zero_div, Nat.zero_mod]
  rw [h0] at heq
  exact heq.symm

/-- Constant-term certificate extraction from `PackedMod`. -/
theorem packedMod_const_term {N m x : Nat} {f : FPS} (h : PackedMod N m x f) :
    (((x % B) : Nat) : Int) = f 0 % (m : Int) := by
  have heq := (h.2 0 (Nat.zero_le N)).2
  unfold lane at heq
  rw [Bpow_zero, Nat.div_one] at heq
  exact heq

theorem packedMod_one (N m : Nat) (hm : 1 < m) : PackedMod N m 1 oneFPS := by
  refine ⟨?_, fun k _ => ?_⟩
  · have h1 : 1 < B := B_gt_one
    have h2 : B ≤ Bpow (N + 1) := by
      have : Bpow 1 ≤ Bpow (N + 1) := Nat.pow_le_pow_right B_pos (by omega)
      rw [Bpow_one] at this
      exact this
    omega
  · unfold lane oneFPS
    by_cases hk0 : k = 0
    · subst hk0
      rw [Bpow_zero, Nat.div_one, Nat.mod_eq_of_lt B_gt_one,
          show ((0 : Nat) == 0) = true from rfl, if_true_eq]
      refine ⟨hm, ?_⟩
      change (1 : Int) = (1 : Int) % (m : Int)
      exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    · have hlt : 1 < Bpow k := by
        have h1 : Bpow 1 ≤ Bpow k := Nat.pow_le_pow_right B_pos (by omega)
        rw [Bpow_one] at h1
        have := B_gt_one
        omega
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, nat_beq_false hk0, if_false_eq]
      exact ⟨by omega, (Int.zero_emod (m : Int)).symm⟩

theorem packedMod_mono_one (N m r : Nat) (hr : r ≤ N) (hm : 1 < m) (hN : N < 4096) :
    PackedMod N m (powB r) (monoFPS r 1) := by
  rw [powB_eq r (by omega)]
  refine ⟨nat_pow_lt_pow_right B_gt_one (by omega), fun k _ => ?_⟩
  unfold lane monoFPS
  by_cases hkr : k = r
  · subst hkr
    rw [Nat.div_self (Bpow_pos k), Nat.mod_eq_of_lt B_gt_one, nat_beq_self, if_true_eq]
    refine ⟨hm, ?_⟩
    change (1 : Int) = (1 : Int) % (m : Int)
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · rw [nat_beq_false hkr, if_false_eq]
    have hzero : (Bpow r / Bpow k) % B = 0 := by
      by_cases hlt : r < k
      · rw [Nat.div_eq_of_lt (Bpow_lt_Bpow hlt), Nat.zero_mod]
      · have hgt : k < r := by omega
        have hsplit : Bpow r = Bpow k * (Bpow (r - k - 1) * B) := by
          rw [← Bpow_succ, ← Bpow_add, show k + (r - k - 1 + 1) = r by omega]
        rw [hsplit, Nat.mul_div_cancel_left _ (Bpow_pos k), Nat.mul_mod_left]
    rw [hzero]
    exact ⟨by omega, (Int.zero_emod (m : Int)).symm⟩

theorem packedMod_eta_factor (N m r : Nat) (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hm : 1 < m) (hmB : m ≤ B) (hN : N < 4096) :
    PackedMod N m (1 + (m - 1) * powB r) (subFPS oneFPS (monoFPS r 1)) := by
  rw [powB_eq r (by omega)]
  have hm1lt : m - 1 < B := by omega
  let a : Nat → Nat := fun i => if i == 0 then 1 else if i == r then m - 1 else 0
  have ha_lt : ∀ i, i < N + 1 → a i < B := by
    intro i _
    change (if i == 0 then 1 else if i == r then m - 1 else 0) < B
    cases (i == 0)
    · cases (i == r)
      · exact B_pos
      · exact hm1lt
    · exact B_gt_one
  have hpack : packNat (N + 1) a = 1 + (m - 1) * Bpow r := by
    have hsplit : N + 1 = 1 + N := by omega
    unfold packNat
    rw [hsplit, sumNatUpTo_split]
    have h0 : sumNatUpTo 1 (fun i => a i * Bpow i) = 1 := by
      rw [sumNatUpTo_succ, sumNatUpTo_base, Nat.zero_add, Bpow_zero, Nat.mul_one]
      rfl
    have hrest : sumNatUpTo N (fun i => a (1 + i) * Bpow (1 + i)) = (m - 1) * Bpow r := by
      have hdelta :
          sumNatUpTo N (fun i => a (1 + i) * Bpow (1 + i)) =
          sumNatUpTo N (fun i => if i == r - 1 then (m - 1) * Bpow r else 0) := by
        apply sumNatUpTo_congr
        intro i _
        change (if (1 + i == 0) = true then 1 else if (1 + i == r) = true then m - 1 else 0) * Bpow (1 + i) = _
        have hne0 : (1 + i == 0) = false := nat_beq_false (by omega)
        rw [hne0, if_false_eq]
        by_cases hir : i = r - 1
        · subst hir
          have h1 : 1 + (r - 1) = r := by omega
          rw [h1, nat_beq_self, nat_beq_self, if_true_eq, if_true_eq]
        · have hne1 : (1 + i == r) = false := nat_beq_false (by omega)
          have hne2 : (i == r - 1) = false := nat_beq_false hir
          rw [hne1, hne2, if_false_eq, if_false_eq, Nat.zero_mul]
      rw [hdelta]
      have hsumD : ∀ M j v : Nat, j < M → sumNatUpTo M (fun i => if i == j then v else 0) = v := by
        intro M j v hj
        induction M with
        | zero => omega
        | succ k ih =>
          rw [sumNatUpTo_succ]
          by_cases hjk : j = k
          · subst hjk
            have hz : sumNatUpTo j (fun i => if i == j then v else 0) = 0 := by
              rw [sumNatUpTo_congr j _ (fun _ => 0)]
              · exact sumNatUpTo_zero j
              · intro i hi; rw [nat_beq_false (by omega), if_false_eq]
            rw [hz, nat_beq_self, if_true_eq, Nat.zero_add]
          · rw [ih (by omega), nat_beq_false (by omega), if_false_eq, Nat.add_zero]
      exact hsumD N (r - 1) ((m - 1) * Bpow r) (by omega)
    rw [h0, hrest]
  rw [← hpack]
  refine ⟨packNat_lt (N + 1) a ha_lt, fun k hk => ?_⟩
  rw [lane_packNat (N + 1) a ha_lt k, ite_pos (by omega)]
  change (if k == 0 then 1 else if k == r then m - 1 else 0) < m ∧
         (((if k == 0 then 1 else if k == r then m - 1 else 0) : Nat) : Int) =
         (oneFPS k - monoFPS r 1 k) % (m : Int)
  rw [oneFPS_at, monoFPS_at]
  by_cases hk0 : k = 0
  · subst hk0
    rw [nat_beq_self, nat_beq_false (by omega : 0 ≠ r), if_true_eq, if_false_eq]
    refine ⟨hm, ?_⟩
    change (1 : Int) = (1 - 0 : Int) % (m : Int)
    rw [Int.sub_zero]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · rw [nat_beq_false hk0, if_false_eq, if_false_eq]
    by_cases hkr : k = r
    · subst hkr
      rw [nat_beq_self, if_true_eq, if_true_eq]
      refine ⟨by omega, ?_⟩
      have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
      rw [hm1]
      have hmod : (0 - 1 : Int) % (m : Int) = (m : Int) - 1 := by
        have h1 : (0 - 1 : Int) = (-1) * (m : Int) + ((m : Int) - 1) := by omega
        have h2 : ((-1 : Int) * (m : Int) + ((m : Int) - 1)) % (m : Int) = ((m : Int) - 1) % (m : Int) := by
          rw [Int.add_comm, Int.mul_comm, Int.add_mul_emod_self_left]
        rw [h1, h2, Int.emod_eq_of_lt (by omega) (by omega)]
      exact hmod.symm
    · rw [nat_beq_false hkr, if_false_eq, if_false_eq]
      exact ⟨by omega, (Int.zero_emod (m : Int)).symm⟩

/-- Packed addition soundness. -/
theorem packedMod_add {N m x y : Nat} {f g : FPS}
    (hx : PackedMod N m x f) (hy : PackedMod N m y g)
    (hN : N < 512) (hm : 0 < m) (h2m : 2 * m ≤ B) :
    PackedMod N m (add512 (powB (N + 1)) m x y) (addFPS f g) := by
  unfold add512
  rw [powB_eq (N + 1) (by omega)]
  have hsum : x + y = packNat (N + 1) (fun i => lane x i + lane y i) := by
    calc x + y
        = packNat (N + 1) (lane x) + packNat (N + 1) (lane y) := by
            rw [packNat_lane_eq (N + 1) x hx.1, packNat_lane_eq (N + 1) y hy.1]
      _ = sumNatUpTo (N + 1) (fun i => lane x i * Bpow i + lane y i * Bpow i) :=
            (sumNatUpTo_add (N + 1) _ _).symm
      _ = packNat (N + 1) (fun i => lane x i + lane y i) := by
            unfold packNat
            apply sumNatUpTo_congr
            intro i _
            exact (Nat.add_mul (lane x i) (lane y i) (Bpow i)).symm
  have hlt_lane : ∀ i, i < N + 1 → lane x i + lane y i < B := by
    intro i hi
    have h1 := (hx.2 i (by omega)).1
    have h2 := (hy.2 i (by omega)).1
    omega
  have hlt_sum : x + y < Bpow (N + 1) := by
    rw [hsum]; exact packNat_lt (N + 1) _ hlt_lane
  rw [Nat.mod_eq_of_lt hlt_sum]
  refine ⟨red512_lt_of_lt m (x + y) (N + 1) (by omega) hm (by omega) hlt_sum, fun k hk => ?_⟩
  rw [red512_eq_packNat, lane_packNat 512 _ (fun i _ => by have := Nat.mod_lt (lane (x + y) i) hm; omega) k,
      ite_pos (by omega)]
  have hlk : lane (x + y) k = lane x k + lane y k := by
    rw [hsum, lane_packNat (N + 1) _ hlt_lane k, ite_pos (by omega)]
  rw [hlk]
  refine ⟨Nat.mod_lt _ hm, ?_⟩
  rw [addFPS_at]
  have hfx := (hx.2 k hk).2
  have hgy := (hy.2 k hk).2
  calc (((lane x k + lane y k) % m : Nat) : Int)
      = ((lane x k : Int) + (lane y k : Int)) % (m : Int) := by rfl
    _ = (f k % (m : Int) + g k % (m : Int)) % (m : Int) := by rw [hfx, hgy]
    _ = (f k + g k) % (m : Int) := (Int.add_emod (f k) (g k) (m : Int)).symm

/-- Packed subtraction soundness (borrow-free via `m * ones512`). -/
theorem packedMod_sub {N m x y : Nat} {f g : FPS}
    (hx : PackedMod N m x f) (hy : PackedMod N m y g)
    (hN : N < 512) (hm : 0 < m) (h2m : 2 * m ≤ B) :
    PackedMod N m (sub512 (powB (N + 1)) m x y) (subFPS f g) := by
  unfold sub512
  rw [powB_eq (N + 1) (by omega)]
  have h512 : N + 1 ≤ 512 := by omega
  have hx512 : x < Bpow 512 := Nat.lt_of_lt_of_le hx.1 (Bpow_le_Bpow h512)
  have hy512 : y < Bpow 512 := Nat.lt_of_lt_of_le hy.1 (Bpow_le_Bpow h512)
  have hyle : ∀ i, i < 512 → lane y i ≤ lane x i + m := by
    intro i _
    by_cases hleN : i ≤ N
    · have := (hy.2 i hleN).1; omega
    · have hy0 : lane y i = 0 := by
        unfold lane
        have hpow : Bpow (N + 1) ≤ Bpow i := Bpow_le_Bpow (by omega)
        have hlt : y < Bpow i := Nat.lt_of_lt_of_le hy.1 hpow
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      omega
  have hsub_pack : x + m * ones512 - y = packNat 512 (fun i => lane x i + m - lane y i) := by
    have h1 : x + m * ones512 = packNat 512 (fun i => lane x i + m) := by
      calc x + m * ones512
          = packNat 512 (lane x) + m * packNat 512 (fun _ => 1) := by
              rw [packNat_lane_eq 512 x hx512, ones512_eq_packNat]
        _ = sumNatUpTo 512 (fun i => lane x i * Bpow i) + sumNatUpTo 512 (fun i => m * (1 * Bpow i)) := by
              unfold packNat; rw [← sumNatUpTo_mul_left]
        _ = sumNatUpTo 512 (fun i => lane x i * Bpow i + m * (1 * Bpow i)) :=
              (sumNatUpTo_add 512 _ _).symm
        _ = packNat 512 (fun i => lane x i + m) := by
              unfold packNat
              apply sumNatUpTo_congr
              intro i _
              rw [Nat.one_mul, Nat.add_mul]
    have h2 : packNat 512 (fun i => lane x i + m - lane y i) + y = x + m * ones512 := by
      calc packNat 512 (fun i => lane x i + m - lane y i) + y
          = packNat 512 (fun i => lane x i + m - lane y i) + packNat 512 (lane y) := by
              rw [packNat_lane_eq 512 y hy512]
        _ = sumNatUpTo 512 (fun i => (lane x i + m - lane y i) * Bpow i + lane y i * Bpow i) :=
              (sumNatUpTo_add 512 _ _).symm
        _ = packNat 512 (fun i => lane x i + m) := by
              unfold packNat
              apply sumNatUpTo_congr
              intro i hi
              rw [← Nat.add_mul, Nat.sub_add_cancel (hyle i hi)]
        _ = x + m * ones512 := h1.symm
    omega
  have hlt_lane : ∀ i, i < 512 → lane x i + m - lane y i < B := by
    intro i _
    by_cases hleN : i ≤ N
    · have h1 := (hx.2 i hleN).1; omega
    · have hx0 : lane x i = 0 := by
        unfold lane
        have hpow : Bpow (N + 1) ≤ Bpow i := Nat.pow_le_pow_right B_pos (by omega)
        have hlt : x < Bpow i := Nat.lt_of_lt_of_le hx.1 hpow
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      omega
  have hmod_lt : (x + m * ones512 - y) % Bpow (N + 1) < Bpow (N + 1) :=
    Nat.mod_lt _ (Bpow_pos (N + 1))
  refine ⟨red512_lt_of_lt m _ (N + 1) h512 hm (by omega) hmod_lt, fun k hk => ?_⟩
  rw [red512_eq_packNat,
      lane_packNat 512 _ (fun i _ => by have := Nat.mod_lt (lane ((x + m * ones512 - y) % Bpow (N + 1)) i) hm; omega) k,
      ite_pos (by omega)]
  rw [lane_mod_Bpow, ite_pos (by omega), hsub_pack,
      lane_packNat 512 _ hlt_lane k, ite_pos (by omega)]
  refine ⟨Nat.mod_lt _ hm, ?_⟩
  rw [subFPS_at]
  have hfx := (hx.2 k hk).2
  have hgy := (hy.2 k hk).2
  have hylt := (hy.2 k hk).1
  have hcast : (((lane x k + m - lane y k : Nat) : Int)) = (lane x k : Int) + (m : Int) - (lane y k : Int) := by
    omega
  calc (((lane x k + m - lane y k) % m : Nat) : Int)
      = ((lane x k + m - lane y k : Nat) : Int) % (m : Int) := rfl
    _ = ((lane x k : Int) + (m : Int) - (lane y k : Int)) % (m : Int) := by rw [hcast]
    _ = (((lane x k : Int) - (lane y k : Int)) + (m : Int) * 1) % (m : Int) := by
          have : (lane x k : Int) + (m : Int) - (lane y k : Int) =
                 ((lane x k : Int) - (lane y k : Int)) + (m : Int) * 1 := by omega
          rw [this]
    _ = ((lane x k : Int) - (lane y k : Int)) % (m : Int) := Int.add_mul_emod_self_left _ _ _
    _ = (f k % (m : Int) - g k % (m : Int)) % (m : Int) := by rw [hfx, hgy]
    _ = (f k - g k) % (m : Int) := (Int.sub_emod (f k) (g k) (m : Int)).symm

/-- Packed scalar multiplication soundness. -/
theorem packedMod_scale {N m c x : Nat} {f : FPS}
    (hx : PackedMod N m x f)
    (hN : N < 512) (hm : 0 < m) (hcm : c * m < B) (hmB : m ≤ B) :
    PackedMod N m (scale512 (powB (N + 1)) m c x) (scaleFPS (c : Int) f) := by
  unfold scale512
  rw [powB_eq (N + 1) (by omega)]
  have hsc : c * x = packNat (N + 1) (fun i => c * lane x i) := by
    calc c * x
        = c * packNat (N + 1) (lane x) := by rw [packNat_lane_eq (N + 1) x hx.1]
      _ = sumNatUpTo (N + 1) (fun i => c * (lane x i * Bpow i)) :=
            (sumNatUpTo_mul_left (N + 1) c _).symm
      _ = packNat (N + 1) (fun i => c * lane x i) := by
            unfold packNat
            apply sumNatUpTo_congr
            intro i _
            exact (Nat.mul_assoc c (lane x i) (Bpow i)).symm
  have hlt_lane : ∀ i, i < N + 1 → c * lane x i < B := by
    intro i hi
    have h1 := (hx.2 i (by omega)).1
    have hle : c * lane x i ≤ c * m := Nat.mul_le_mul_left c (by omega)
    omega
  have hlt_sc : c * x < Bpow (N + 1) := by
    rw [hsc]; exact packNat_lt (N + 1) _ hlt_lane
  rw [Nat.mod_eq_of_lt hlt_sc]
  refine ⟨red512_lt_of_lt m (c * x) (N + 1) (by omega) hm hmB hlt_sc, fun k hk => ?_⟩
  rw [red512_eq_packNat,
      lane_packNat 512 _ (fun i _ => by have := Nat.mod_lt (lane (c * x) i) hm; omega) k,
      ite_pos (by omega)]
  rw [hsc, lane_packNat (N + 1) _ hlt_lane k, ite_pos (by omega)]
  refine ⟨Nat.mod_lt _ hm, ?_⟩
  rw [scaleFPS_at]
  have hfx := (hx.2 k hk).2
  calc (((c * lane x k) % m : Nat) : Int)
      = ((c : Int) * (lane x k : Int)) % (m : Int) := rfl
    _ = ((c : Int) * (f k % (m : Int))) % (m : Int) := by rw [hfx]
    _ = (((c : Int) % (m : Int)) * (f k % (m : Int))) % (m : Int) := by
          rw [Int.mul_emod, Int.emod_emod]
    _ = ((c : Int) * f k) % (m : Int) := (Int.mul_emod (c : Int) (f k) (m : Int)).symm

/-- Exact Kronecker base-`B` Cauchy product expansion (zero inter-lane carry). -/
theorem packNat_mul_lane (N : Nat) (a b : Nat → Nat)
    (hcarry : ∀ k, k ≤ 2 * N →
      sumNatUpTo (k + 1) (fun i => (if i ≤ N ∧ k - i ≤ N then a i * b (k - i) else 0)) < B) :
    ∀ k, k ≤ N →
      lane (packNat (N + 1) a * packNat (N + 1) b) k =
      sumNatUpTo (k + 1) (fun i => a i * b (k - i)) := by
  let conv : Nat → Nat := fun k =>
    sumNatUpTo (k + 1) (fun i => if i ≤ N ∧ k - i ≤ N then a i * b (k - i) else 0)
  have hprod : packNat (N + 1) a * packNat (N + 1) b = packNat (2 * N + 1) conv := by
    have hlhs :
        packNat (N + 1) a * packNat (N + 1) b =
        sumNatUpTo (N + 1) (fun i => sumNatUpTo (N + 1) (fun j => a i * b j * Bpow (i + j))) := by
      unfold packNat
      rw [← sumNatUpTo_mul_right]
      apply sumNatUpTo_congr
      intro i _
      rw [Nat.mul_comm (a i * Bpow i), ← sumNatUpTo_mul_right]
      apply sumNatUpTo_congr
      intro j _
      rw [Bpow_add]
      calc b j * Bpow j * (a i * Bpow i)
          = b j * (Bpow j * (a i * Bpow i)) := Nat.mul_assoc _ _ _
        _ = b j * (a i * (Bpow j * Bpow i)) := by rw [Nat.mul_left_comm (Bpow j) (a i)]
        _ = (b j * a i) * (Bpow j * Bpow i) := (Nat.mul_assoc _ _ _).symm
        _ = a i * b j * (Bpow i * Bpow j) := by rw [Nat.mul_comm (b j) (a i), Nat.mul_comm (Bpow j) (Bpow i)]
    have hconv_sum :
        packNat (2 * N + 1) conv =
        sumNatUpTo (2 * N + 1) (fun k =>
          sumNatUpTo (k + 1) (fun i =>
            if i ≤ N ∧ k - i ≤ N then a i * b (k - i) * Bpow k else 0)) := by
      unfold packNat conv
      apply sumNatUpTo_congr
      intro k _
      rw [← sumNatUpTo_mul_right]
      apply sumNatUpTo_congr
      intro i _
      by_cases hcond : i ≤ N ∧ k - i ≤ N
      · rw [ite_pos hcond, ite_pos hcond]
      · rw [ite_neg hcond, ite_neg hcond, Nat.zero_mul]
    have htri : ∀ (M : Nat) (F : Nat → Nat → Nat),
        sumNatUpTo (M + 1) (fun k => sumNatUpTo (k + 1) (fun i => F k i)) =
        sumNatUpTo (M + 1) (fun i => sumNatUpTo (M + 1 - i) (fun j => F (i + j) i)) := by
      intro M F
      induction M with
      | zero => rfl
      | succ m ih =>
        have hl :
            sumNatUpTo (m + 2) (fun k => sumNatUpTo (k + 1) (fun i => F k i)) =
            sumNatUpTo (m + 1) (fun k => sumNatUpTo (k + 1) (fun i => F k i)) +
            sumNatUpTo (m + 2) (fun i => F (m + 1) i) := sumNatUpTo_succ _ _
        have hr :
            sumNatUpTo (m + 2) (fun i => sumNatUpTo (m + 2 - i) (fun j => F (i + j) i)) =
            sumNatUpTo (m + 1) (fun i => sumNatUpTo (m + 2 - i) (fun j => F (i + j) i)) +
            sumNatUpTo (m + 2 - (m + 1)) (fun j => F ((m + 1) + j) (m + 1)) := sumNatUpTo_succ _ _
        rw [hl, hr, ih]
        have hlast : sumNatUpTo (m + 2 - (m + 1)) (fun j => F ((m + 1) + j) (m + 1)) = F (m + 1) (m + 1) := by
          have h1 : m + 2 - (m + 1) = 1 := by omega
          rw [h1, sumNatUpTo_succ, sumNatUpTo_base, Nat.zero_add, Nat.add_zero]
        have hmid : sumNatUpTo (m + 2) (fun i => F (m + 1) i) =
            sumNatUpTo (m + 1) (fun i => F (m + 1) i) + F (m + 1) (m + 1) := sumNatUpTo_succ _ _
        rw [hlast, hmid]
        have hcomb :
            sumNatUpTo (m + 1) (fun i => sumNatUpTo (m + 1 - i) (fun j => F (i + j) i)) +
            sumNatUpTo (m + 1) (fun i => F (m + 1) i) =
            sumNatUpTo (m + 1) (fun i => sumNatUpTo (m + 2 - i) (fun j => F (i + j) i)) := by
          rw [← sumNatUpTo_add]
          apply sumNatUpTo_congr
          intro i hi
          have hlen : m + 2 - i = (m + 1 - i) + 1 := by omega
          rw [hlen, sumNatUpTo_succ]
          have hidx : i + (m + 1 - i) = m + 1 := by omega
          rw [hidx]
        omega
    rw [hlhs, hconv_sum, htri (2 * N)]
    have houter :
        sumNatUpTo (2 * N + 1) (fun i =>
          sumNatUpTo (2 * N + 1 - i) (fun j =>
            if i ≤ N ∧ (i + j) - i ≤ N then a i * b ((i + j) - i) * Bpow (i + j) else 0)) =
        sumNatUpTo (N + 1) (fun i =>
          sumNatUpTo (2 * N + 1 - i) (fun j =>
            if i ≤ N ∧ (i + j) - i ≤ N then a i * b ((i + j) - i) * Bpow (i + j) else 0)) := by
      have hsp : 2 * N + 1 = (N + 1) + N := by omega
      let G : Nat → Nat := fun i =>
        sumNatUpTo (2 * N + 1 - i) (fun j =>
          if i ≤ N ∧ (i + j) - i ≤ N then a i * b ((i + j) - i) * Bpow (i + j) else 0)
      change sumNatUpTo (2 * N + 1) G = sumNatUpTo (N + 1) G
      rw [hsp, sumNatUpTo_split (N + 1) N G]
      have htail : sumNatUpTo N (fun t => G (N + 1 + t)) = 0 := by
        rw [sumNatUpTo_congr N _ (fun _ => 0)]
        · exact sumNatUpTo_zero N
        · intro t _
          change sumNatUpTo (2 * N + 1 - (N + 1 + t)) _ = 0
          rw [sumNatUpTo_congr _ _ (fun _ => 0)]
          · exact sumNatUpTo_zero _
          · intro j _
            rw [ite_neg (fun ⟨h1, _⟩ => by omega)]
      rw [htail, Nat.add_zero]
    rw [houter]
    apply sumNatUpTo_congr
    intro i hi
    have hsp2 : 2 * N + 1 - i = (N + 1) + (N - i) := by omega
    let H : Nat → Nat := fun j =>
      if i ≤ N ∧ (i + j) - i ≤ N then a i * b ((i + j) - i) * Bpow (i + j) else 0
    change sumNatUpTo (N + 1) (fun j => a i * b j * Bpow (i + j)) = sumNatUpTo (2 * N + 1 - i) H
    rw [hsp2, sumNatUpTo_split (N + 1) (N - i) H]
    have htail2 : sumNatUpTo (N - i) (fun t => H (N + 1 + t)) = 0 := by
      rw [sumNatUpTo_congr (N - i) _ (fun _ => 0)]
      · exact sumNatUpTo_zero (N - i)
      · intro t _
        change (if i ≤ N ∧ (i + (N + 1 + t)) - i ≤ N then _ else 0) = 0
        rw [ite_neg (fun ⟨_, h2⟩ => by omega)]
    rw [htail2, Nat.add_zero]
    apply sumNatUpTo_congr
    intro j hj
    change a i * b j * Bpow (i + j) = if i ≤ N ∧ (i + j) - i ≤ N then a i * b ((i + j) - i) * Bpow (i + j) else 0
    have hsub : (i + j) - i = j := by omega
    rw [hsub, ite_pos ⟨by omega, by omega⟩]
  intro k hk
  rw [hprod, lane_packNat (2 * N + 1) conv (fun r hr => hcarry r (by omega)) k, ite_pos (by omega)]
  apply sumNatUpTo_congr
  intro i hi
  rw [ite_pos ⟨by omega, by omega⟩]

/-- Packed multiplication soundness (ZERO inter-lane carry, exact Cauchy product mod `m`). -/
theorem packedMod_mul {N m x y : Nat} {f g : FPS}
    (hx : PackedMod N m x f) (hy : PackedMod N m y g)
    (hN : N < 512) (hm : 0 < m) (hmB : m ≤ B)
    (hcarry : (N + 1) * (m - 1) * (m - 1) < B) :
    PackedMod N m (mul512 (powB (N + 1)) m x y) (mulFPS f g) := by
  unfold mul512
  rw [powB_eq (N + 1) (by omega)]
  have hmod_lt : (x * y) % Bpow (N + 1) < Bpow (N + 1) := Nat.mod_lt _ (Bpow_pos (N + 1))
  refine ⟨red512_lt_of_lt m _ (N + 1) (by omega) hm hmB hmod_lt, fun k hk => ?_⟩
  rw [red512_eq_packNat,
      lane_packNat 512 _ (fun i _ => by have := Nat.mod_lt (lane ((x * y) % Bpow (N + 1)) i) hm; omega) k,
      ite_pos (by omega)]
  rw [lane_mod_Bpow, ite_pos (by omega)]
  have hconv_bound : ∀ r, r ≤ 2 * N →
      sumNatUpTo (r + 1) (fun i => if i ≤ N ∧ r - i ≤ N then lane x i * lane y (r - i) else 0) < B := by
    intro r hr
    have hle :
        sumNatUpTo (r + 1) (fun i => if i ≤ N ∧ r - i ≤ N then lane x i * lane y (r - i) else 0) ≤
        (N + 1) * ((m - 1) * (m - 1)) := by
      have hterm : ∀ i, (if i ≤ N ∧ r - i ≤ N then lane x i * lane y (r - i) else 0) ≤
          (if i ≤ N then (m - 1) * (m - 1) else 0) := by
        intro i
        by_cases hiN : i ≤ N
        · rw [ite_pos hiN]
          by_cases hriN : r - i ≤ N
          · rw [ite_pos ⟨hiN, hriN⟩]
            have h1 := (hx.2 i hiN).1
            have h2 := (hy.2 (r - i) hriN).1
            exact Nat.mul_le_mul (by omega) (by omega)
          · rw [ite_neg (fun h => hriN h.2)]; exact Nat.zero_le _
        · rw [ite_neg hiN, ite_neg (fun h => hiN h.1)]; exact Nat.le_refl 0
      have hsum_le : ∀ (M : Nat) (p q : Nat → Nat), (∀ i, p i ≤ q i) →
          sumNatUpTo M p ≤ sumNatUpTo M q := by
        intro M p q hpq
        induction M with
        | zero => exact Nat.le_refl 0
        | succ t ih => rw [sumNatUpTo_succ, sumNatUpTo_succ]; exact Nat.add_le_add ih (hpq t)
      have hite_le : ∀ i, (if i ≤ N then (m - 1) * (m - 1) else 0) ≤ (m - 1) * (m - 1) := by
        intro i
        by_cases h : i ≤ N
        · rw [ite_pos h]; exact Nat.le_refl _
        · rw [ite_neg h]; exact Nat.zero_le _
      have hstep1 := hsum_le (r + 1) _ (fun i => if i ≤ N then (m - 1) * (m - 1) else 0) hterm
      have hstep2 : sumNatUpTo (r + 1) (fun i => if i ≤ N then (m - 1) * (m - 1) else 0) ≤
          sumNatUpTo (N + 1) (fun _ => (m - 1) * (m - 1)) := by
        by_cases hrN : r ≤ N
        · have hsp : N + 1 = (r + 1) + (N - r) := by omega
          have hle1 := hsum_le (r + 1) _ (fun _ => (m - 1) * (m - 1)) hite_le
          have hle2 : sumNatUpTo (r + 1) (fun _ => (m - 1) * (m - 1)) ≤
              sumNatUpTo (N + 1) (fun _ => (m - 1) * (m - 1)) := by
            rw [hsp, sumNatUpTo_split (r + 1) (N - r)]
            exact Nat.le_add_right _ _
          exact Nat.le_trans hle1 hle2
        · have hsp : r + 1 = (N + 1) + (r - N) := by omega
          have hsplit_eq :
              sumNatUpTo (r + 1) (fun i => if i ≤ N then (m - 1) * (m - 1) else 0) =
              sumNatUpTo (N + 1) (fun i => if i ≤ N then (m - 1) * (m - 1) else 0) +
              sumNatUpTo (r - N) (fun t => if N + 1 + t ≤ N then (m - 1) * (m - 1) else 0) := by
            rw [hsp, sumNatUpTo_split]
          have htail : sumNatUpTo (r - N) (fun t => if N + 1 + t ≤ N then (m - 1) * (m - 1) else 0) = 0 := by
            rw [sumNatUpTo_congr (r - N) _ (fun _ => 0)]
            · exact sumNatUpTo_zero (r - N)
            · intro t _; rw [ite_neg (by omega)]
          rw [hsplit_eq, htail, Nat.add_zero]
          exact hsum_le (N + 1) _ _ hite_le
      have hconst : ∀ M v : Nat, sumNatUpTo M (fun _ => v) = M * v := by
        intro M v
        induction M with
        | zero => rw [sumNatUpTo_base, Nat.zero_mul]
        | succ t ih => rw [sumNatUpTo_succ, ih, Nat.succ_mul]
      rw [hconst] at hstep2
      omega
    rw [Nat.mul_assoc] at hcarry
    omega
  have hxy_lane : lane (x * y) k = sumNatUpTo (k + 1) (fun i => lane x i * lane y (k - i)) := by
    calc lane (x * y) k
        = lane (packNat (N + 1) (lane x) * packNat (N + 1) (lane y)) k := by
            rw [packNat_lane_eq (N + 1) x hx.1, packNat_lane_eq (N + 1) y hy.1]
      _ = sumNatUpTo (k + 1) (fun i => lane x i * lane y (k - i)) :=
            packNat_mul_lane N (lane x) (lane y) hconv_bound k hk
  rw [hxy_lane]
  refine ⟨Nat.mod_lt _ hm, ?_⟩
  rw [mulFPS_at]
  have hcast :
      (((sumNatUpTo (k + 1) (fun i => lane x i * lane y (k - i)) % m : Nat) : Int)) =
      sumInt (k + 1) (fun i => (lane x i : Int) * (lane y (k - i) : Int)) % (m : Int) := by
    have h1 :
        sumInt (k + 1) (fun i => (lane x i : Int) * (lane y (k - i) : Int)) =
        sumInt (k + 1) (fun i => ((lane x i * lane y (k - i) : Nat) : Int)) := by
      apply sumInt_congr
      intro i _
      rfl
    rw [h1, ← sumNatUpTo_ofNat_eq_sumInt (k + 1) (fun i => lane x i * lane y (k - i))]
    rfl
  rw [hcast]
  apply sumInt_emod_congr
  intro i hi
  have hfx := (hx.2 i (by omega)).2
  have hgy := (hy.2 (k - i) (by omega)).2
  rw [hfx, hgy, ← Int.mul_emod]

/-- Packed `V_p` stretching soundness for `p ≥ 2` and `N < 512`. -/
theorem packedMod_stretch {N m p x : Nat} {f : FPS}
    (hx : PackedMod N m x f)
    (hp : 2 ≤ p) (hpSmall : p < 64) (hN : N < 512) (hm : 0 < m) (_hmB : m ≤ B) :
    PackedMod N m (stretch512 (powB (N + 1)) p x) (stretchFPS p f) := by
  unfold stretch512
  rw [powB_eq (N + 1) (by omega), powB_eq p (by omega)]
  have h8 : ∀ y, stretch8 (Bpow p) y = sumNatUpTo 8 (fun r => lane y r * Bpow (p * r)) := by
    intro y
    have hbp := B_pows_eq
    unfold stretch8
    dsimp only
    rw [hbp.1, hbp.2.1, hbp.2.2.1, hbp.2.2.2.1, hbp.2.2.2.2.1, hbp.2.2.2.2.2.1]
    repeat rw [sumNatUpTo_succ]
    rw [sumNatUpTo_base, Nat.zero_add]
    change y % B + y / B % B * Bpow p + y / Bpow 2 % B * (Bpow p * Bpow p) +
           y / Bpow 3 % B * (Bpow p * Bpow p * Bpow p) +
           y / Bpow 4 % B * (Bpow p * Bpow p * (Bpow p * Bpow p)) +
           y / Bpow 5 % B * (Bpow p * Bpow p * (Bpow p * Bpow p) * Bpow p) +
           y / Bpow 6 % B * (Bpow p * Bpow p * (Bpow p * Bpow p) * (Bpow p * Bpow p)) +
           y / Bpow 7 % B * (Bpow p * Bpow p * (Bpow p * Bpow p) * (Bpow p * Bpow p) * Bpow p) =
           lane y 0 * Bpow (p * 0) + lane y 1 * Bpow (p * 1) + lane y 2 * Bpow (p * 2) +
           lane y 3 * Bpow (p * 3) + lane y 4 * Bpow (p * 4) + lane y 5 * Bpow (p * 5) +
           lane y 6 * Bpow (p * 6) + lane y 7 * Bpow (p * 7)
    unfold lane
    rw [Bpow_zero, Nat.div_one, Bpow_one, Nat.mul_zero, Bpow_zero, Nat.mul_one, Nat.mul_one]
    have hp2 : Bpow p * Bpow p = Bpow (p * 2) := by rw [← Bpow_add, show p + p = p * 2 by omega]
    have hp3 : Bpow (p * 2) * Bpow p = Bpow (p * 3) := by rw [← Bpow_add, show p * 2 + p = p * 3 by omega]
    have hp4 : Bpow (p * 2) * Bpow (p * 2) = Bpow (p * 4) := by rw [← Bpow_add, show p * 2 + p * 2 = p * 4 by omega]
    have hp5 : Bpow (p * 4) * Bpow p = Bpow (p * 5) := by rw [← Bpow_add, show p * 4 + p = p * 5 by omega]
    have hp6 : Bpow (p * 4) * Bpow (p * 2) = Bpow (p * 6) := by rw [← Bpow_add, show p * 4 + p * 2 = p * 6 by omega]
    have hp7 : Bpow (p * 6) * Bpow p = Bpow (p * 7) := by rw [← Bpow_add, show p * 6 + p = p * 7 by omega]
    rw [hp2, hp3, hp4, hp5, hp6, hp7]
  have hpow8 : powBinAux 12 (Bpow p) 8 1 = Bpow (p * 8) := by
    rw [powBinAux_spec 12 (Bpow p) 8 1 (by omega), Nat.one_mul]
    unfold Bpow
    rw [← Nat.pow_mul]
  have hpow64 : powBinAux 12 (Bpow p) 64 1 = Bpow (p * 64) := by
    rw [powBinAux_spec 12 (Bpow p) 64 1 (by omega), Nat.one_mul]
    unfold Bpow
    rw [← Nat.pow_mul]
  have h64 : ∀ y, stretch64 (Bpow p) (Bpow (N + 1)) y =
      (sumNatUpTo 64 (fun r => lane y r * Bpow (p * r))) % Bpow (N + 1) := by
    intro y
    have hbp := B_pows_eq
    let M := Bpow (N + 1)
    have hblk : ∀ q,
        (stretch8 (Bpow p) ((y / Bpow (8 * q)) % Bpow 8) * Bpow (p * (8 * q))) =
        sumNatUpTo 8 (fun r => lane y (8 * q + r) * Bpow (p * (8 * q + r))) := by
      intro q
      rw [h8, ← sumNatUpTo_mul_right]
      apply sumNatUpTo_congr
      intro r hr
      rw [lane_mod_Bpow, ite_pos hr, lane_div_Bpow, Nat.add_comm r (8 * q),
          Nat.mul_assoc, ← Bpow_add, Nat.mul_add, Nat.add_comm (p * r)]
    have hmod_eq : ∀ q c, c % M = Bpow (p * (8 * q)) % M →
        (stretch8 (Bpow p) ((y / Bpow (8 * q)) % Bpow 8) * c) % M =
        (sumNatUpTo 8 (fun r => lane y (8 * q + r) * Bpow (p * (8 * q + r)))) % M := by
      intro q c hc
      rw [Nat.mul_mod, hc, ← Nat.mul_mod, hblk q]
    unfold stretch64
    rw [hpow8]
    let bp8 := Bpow (p * 8) % M
    let bp16 := (bp8 * bp8) % M
    let bp24 := (bp16 * bp8) % M
    let bp32 := (bp16 * bp16) % M
    let bp40 := (bp32 * bp8) % M
    let bp48 := (bp32 * bp16) % M
    let bp56 := (bp48 * bp8) % M
    have hm1 : bp8 % M = Bpow (p * 8) % M := Nat.mod_mod _ _
    have hm2 : bp16 % M = Bpow (p * 16) % M := by
      change (bp8 * bp8) % M % M = _
      rw [Nat.mod_mod, Nat.mul_mod, hm1, ← Nat.mul_mod, ← Bpow_add, show p * 8 + p * 8 = p * 16 by omega]
    have hm3 : bp24 % M = Bpow (p * 24) % M := by
      change (bp16 * bp8) % M % M = _
      rw [Nat.mod_mod, Nat.mul_mod, hm2, hm1, ← Nat.mul_mod, ← Bpow_add, show p * 16 + p * 8 = p * 24 by omega]
    have hm4 : bp32 % M = Bpow (p * 32) % M := by
      change (bp16 * bp16) % M % M = _
      rw [Nat.mod_mod, Nat.mul_mod, hm2, ← Nat.mul_mod, ← Bpow_add, show p * 16 + p * 16 = p * 32 by omega]
    have hm5 : bp40 % M = Bpow (p * 40) % M := by
      change (bp32 * bp8) % M % M = _
      rw [Nat.mod_mod, Nat.mul_mod, hm4, hm1, ← Nat.mul_mod, ← Bpow_add, show p * 32 + p * 8 = p * 40 by omega]
    have hm6 : bp48 % M = Bpow (p * 48) % M := by
      change (bp32 * bp16) % M % M = _
      rw [Nat.mod_mod, Nat.mul_mod, hm4, hm2, ← Nat.mul_mod, ← Bpow_add, show p * 32 + p * 16 = p * 48 by omega]
    have hm7 : bp56 % M = Bpow (p * 56) % M := by
      change (bp48 * bp8) % M % M = _
      rw [Nat.mod_mod, Nat.mul_mod, hm6, hm1, ← Nat.mul_mod, ← Bpow_add, show p * 48 + p * 8 = p * 56 by omega]
    have h0 : stretch8 (Bpow p) (y % B8) = sumNatUpTo 8 (fun r => lane y r * Bpow (p * r)) := by
      have hb := hblk 0
      rw [Nat.mul_zero, Bpow_zero, Nat.div_one, Nat.mul_zero, Bpow_zero, Nat.mul_one] at hb
      rw [hbp.2.2.2.2.2.2.1, hb]
      apply sumNatUpTo_congr
      intro r _; rw [Nat.zero_add]
    have hsum_mod : ∀ a b a' b' : Nat, a % M = a' % M → b % M = b' % M → (a + b) % M = (a' + b') % M := by
      intro a b a' b' ha hb; rw [Nat.add_mod, ha, hb, ← Nat.add_mod]
    rw [h0, hbp.2.2.2.2.2.2.1, hbp.2.2.2.2.2.2.2.1, hbp.2.2.2.2.2.2.2.2.1,
        hbp.2.2.2.2.2.2.2.2.2.1, hbp.2.2.2.2.2.2.2.2.2.2.1,
        hbp.2.2.2.2.2.2.2.2.2.2.2.1, hbp.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have e0 : (sumNatUpTo 8 (fun r => lane y r * Bpow (p * r))) % M =
              (sumNatUpTo 8 (fun r => lane y r * Bpow (p * r))) % M := rfl
    have e1 := hmod_eq 1 bp8 hm1
    have e2 := hmod_eq 2 bp16 hm2
    have e3 := hmod_eq 3 bp24 hm3
    have e4 := hmod_eq 4 bp32 hm4
    have e5 := hmod_eq 5 bp40 hm5
    have e6 := hmod_eq 6 bp48 hm6
    have e7 := hmod_eq 7 bp56 hm7
    have htot :=
      hsum_mod _ _ _ _
        (hsum_mod _ _ _ _
          (hsum_mod _ _ _ _
            (hsum_mod _ _ _ _
              (hsum_mod _ _ _ _
                (hsum_mod _ _ _ _
                  (hsum_mod _ _ _ _ e0 e1) e2) e3) e4) e5) e6) e7
    rw [htot]
    congr 1
    rw [show (64 : Nat) = 56 + 8 by rfl, sumNatUpTo_split,
        show (56 : Nat) = 48 + 8 by rfl, sumNatUpTo_split,
        show (48 : Nat) = 40 + 8 by rfl, sumNatUpTo_split,
        show (40 : Nat) = 32 + 8 by rfl, sumNatUpTo_split,
        show (32 : Nat) = 24 + 8 by rfl, sumNatUpTo_split,
        show (24 : Nat) = 16 + 8 by rfl, sumNatUpTo_split,
        show (16 : Nat) = 8 + 8 by rfl, sumNatUpTo_split]
  have h512_eq :
      ((stretch64 (Bpow p) (Bpow (N + 1)) (x % B64)) +
       (stretch64 (Bpow p) (Bpow (N + 1)) ((x / B64) % B64)) * (powBinAux 12 (Bpow p) 64 1 % Bpow (N + 1)) +
       (stretch64 (Bpow p) (Bpow (N + 1)) ((x / B128) % B64)) * (((powBinAux 12 (Bpow p) 64 1 % Bpow (N + 1)) * (powBinAux 12 (Bpow p) 64 1 % Bpow (N + 1))) % Bpow (N + 1)) +
       (stretch64 (Bpow p) (Bpow (N + 1)) ((x / B192) % B64)) * (((((powBinAux 12 (Bpow p) 64 1 % Bpow (N + 1)) * (powBinAux 12 (Bpow p) 64 1 % Bpow (N + 1))) % Bpow (N + 1)) * (powBinAux 12 (Bpow p) 64 1 % Bpow (N + 1))) % Bpow (N + 1))) % Bpow (N + 1) =
      (sumNatUpTo 256 (fun r => lane x r * Bpow (p * r))) % Bpow (N + 1) := by
    have hbp := B_pows_eq
    let M := Bpow (N + 1)
    rw [hpow64]
    let bp64 := Bpow (p * 64) % M
    let bp128 := (bp64 * bp64) % M
    let bp192 := (bp128 * bp64) % M
    have hm1 : bp64 % M = Bpow (p * 64) % M := Nat.mod_mod _ _
    have hm2 : bp128 % M = Bpow (p * 128) % M := by
      change (bp64 * bp64) % M % M = _
      rw [Nat.mod_mod, Nat.mul_mod, hm1, ← Nat.mul_mod, ← Bpow_add, show p * 64 + p * 64 = p * 128 by omega]
    have hm3 : bp192 % M = Bpow (p * 192) % M := by
      change (bp128 * bp64) % M % M = _
      rw [Nat.mod_mod, Nat.mul_mod, hm2, hm1, ← Nat.mul_mod, ← Bpow_add, show p * 128 + p * 64 = p * 192 by omega]
    have hblk : ∀ q c, c % M = Bpow (p * (64 * q)) % M →
        (stretch64 (Bpow p) M ((x / Bpow (64 * q)) % Bpow 64) * c) % M =
        (sumNatUpTo 64 (fun r => lane x (64 * q + r) * Bpow (p * (64 * q + r)))) % M := by
      intro q c hc
      rw [h64, Nat.mul_mod, Nat.mod_mod, hc, ← Nat.mul_mod, ← sumNatUpTo_mul_right]
      congr 1
      apply sumNatUpTo_congr
      intro r hr
      rw [lane_mod_Bpow, ite_pos hr, lane_div_Bpow, Nat.add_comm r (64 * q),
          Nat.mul_assoc, ← Bpow_add, Nat.mul_add, Nat.add_comm (p * r)]
    have h0 : (stretch64 (Bpow p) M (x % Bpow 64)) % M =
        (sumNatUpTo 64 (fun r => lane x r * Bpow (p * r))) % M := by
      rw [h64, Nat.mod_mod]
      congr 1
      apply sumNatUpTo_congr
      intro r hr
      rw [lane_mod_Bpow, ite_pos hr]
    have hsum_mod : ∀ a b a' b' : Nat, a % M = a' % M → b % M = b' % M → (a + b) % M = (a' + b') % M := by
      intro a b a' b' ha hb; rw [Nat.add_mod, ha, hb, ← Nat.add_mod]
    rw [hbp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hbp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hbp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have e1 := hblk 1 bp64 hm1
    have e2 := hblk 2 bp128 hm2
    have e3 := hblk 3 bp192 hm3
    have htot := hsum_mod _ _ _ _ (hsum_mod _ _ _ _ (hsum_mod _ _ _ _ h0 e1) e2) e3
    rw [htot]
    congr 1
    rw [show (256 : Nat) = 192 + 64 by rfl, sumNatUpTo_split,
        show (192 : Nat) = 128 + 64 by rfl, sumNatUpTo_split,
        show (128 : Nat) = 64 + 64 by rfl, sumNatUpTo_split]
  rw [h512_eq]
  let st : Nat → Nat := fun k => if k % p == 0 then lane x (k / p) else 0
  have hst_lt : ∀ k, k < N + 1 → st k < B := by
    intro k _
    change (if k % p == 0 then lane x (k / p) else 0) < B
    cases (k % p == 0)
    · exact B_pos
    · exact Nat.mod_lt _ B_pos
  have hmatch :
      (sumNatUpTo 256 (fun r => lane x r * Bpow (p * r))) % Bpow (N + 1) =
      packNat (N + 1) st := by
    have hbound : N / p + 1 ≤ 256 := by
      have hdiv2 : N / p ≤ N / 2 := Nat.div_le_div_left hp (by omega)
      omega
    have hsp : 256 = (N / p + 1) + (256 - (N / p + 1)) := by omega
    rw [hsp, sumNatUpTo_split]
    have hhi_div :
        (sumNatUpTo (256 - (N / p + 1)) (fun t => lane x (N / p + 1 + t) * Bpow (p * (N / p + 1 + t)))) % Bpow (N + 1) = 0 := by
      have hfac : ∀ M (g : Nat → Nat),
          (∀ t, t < M → g t % Bpow (N + 1) = 0) → sumNatUpTo M g % Bpow (N + 1) = 0 := by
        intro M g hg
        induction M with
        | zero => rw [sumNatUpTo_base, Nat.zero_mod]
        | succ k ih =>
          rw [sumNatUpTo_succ, Nat.add_mod, ih (fun t ht => hg t (by omega)), hg k (by omega),
              Nat.add_zero, Nat.zero_mod]
      apply hfac
      intro t _
      have hge : N + 1 ≤ p * (N / p + 1 + t) := by
        have hdm := Nat.div_add_mod N p
        have hlt := Nat.mod_lt N (by omega : 0 < p)
        have hmul : p * (N / p + 1) ≤ p * (N / p + 1 + t) := Nat.mul_le_mul_left p (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      have hpow_sp : Bpow (p * (N / p + 1 + t)) = Bpow (p * (N / p + 1 + t) - (N + 1)) * Bpow (N + 1) := by
        rw [← Bpow_add, show p * (N / p + 1 + t) - (N + 1) + (N + 1) = p * (N / p + 1 + t) by omega]
      rw [hpow_sp, ← Nat.mul_assoc, Nat.mul_mod_left]
    rw [Nat.add_mod, hhi_div, Nat.add_zero, Nat.mod_mod]
    have heq_lo : sumNatUpTo (N / p + 1) (fun r => lane x r * Bpow (p * r)) = packNat (N + 1) st := by
      have hind : ∀ M : Nat,
          sumNatUpTo (M / p + 1) (fun r => lane x r * Bpow (p * r)) = packNat (M + 1) st := by
        intro M
        induction M with
        | zero =>
          have hz : 0 / p = 0 := Nat.zero_div p
          rw [hz]
          unfold packNat
          rw [sumNatUpTo_succ, sumNatUpTo_base, sumNatUpTo_succ, sumNatUpTo_base, Nat.zero_add, Nat.zero_add]
          change lane x 0 * Bpow (p * 0) = (if 0 % p == 0 then lane x (0 / p) else 0) * Bpow 0
          rw [Nat.mul_zero, Nat.zero_mod, hz, show ((0 : Nat) == 0) = true from rfl, if_true_eq]
        | succ m ih =>
          unfold packNat at ih ⊢
          by_cases hdiv : (m + 1) % p = 0
          · have hq : (m + 1) / p = m / p + 1 := nat_succ_div_of_mod_zero m p (by omega) hdiv
            have hmul : p * (m / p + 1) = m + 1 := by
              have h1 := Nat.div_add_mod (m + 1) p
              rw [hq, hdiv] at h1
              omega
            have hrhs :
                sumNatUpTo (m + 2) (fun i => st i * Bpow i) =
                sumNatUpTo (m + 1) (fun i => st i * Bpow i) + st (m + 1) * Bpow (m + 1) := sumNatUpTo_succ _ _
            rw [hq, sumNatUpTo_succ, ih, hrhs]
            have hst_val : st (m + 1) = lane x (m / p + 1) := by
              change (if (m + 1) % p == 0 then lane x ((m + 1) / p) else 0) = _
              rw [nat_beq_true hdiv, if_true_eq, hq]
            rw [hst_val, hmul]
          · have hq : (m + 1) / p = m / p := nat_succ_div_of_mod_ne_zero m p (by omega) hdiv
            have hrhs :
                sumNatUpTo (m + 2) (fun i => st i * Bpow i) =
                sumNatUpTo (m + 1) (fun i => st i * Bpow i) + st (m + 1) * Bpow (m + 1) := sumNatUpTo_succ _ _
            have hst_val : st (m + 1) = 0 := by
              change (if (m + 1) % p == 0 then lane x ((m + 1) / p) else 0) = 0
              rw [nat_beq_false hdiv, if_false_eq]
            rw [hq, ih, hrhs, hst_val, Nat.zero_mul, Nat.add_zero]
            rfl
      exact hind N
    rw [heq_lo, Nat.mod_eq_of_lt (packNat_lt (N + 1) st hst_lt)]
  rw [hmatch]
  refine ⟨packNat_lt (N + 1) st hst_lt, fun k hk => ?_⟩
  rw [lane_packNat (N + 1) st hst_lt k, ite_pos (by omega)]
  change (if k % p == 0 then lane x (k / p) else 0) < m ∧
         (((if k % p == 0 then lane x (k / p) else 0) : Nat) : Int) = stretchFPS p f k % (m : Int)
  rw [stretchFPS_at, nat_beq_false (by omega : p ≠ 0), if_false_eq]
  by_cases hdiv : k % p = 0
  · rw [nat_beq_true hdiv, if_true_eq, if_true_eq]
    exact hx.2 (k / p) (Nat.le_trans (Nat.div_le_self k p) hk)
  · rw [nat_beq_false hdiv, if_false_eq, if_false_eq]
    exact ⟨hm, (Int.zero_emod (m : Int)).symm⟩

end CooperConj112
