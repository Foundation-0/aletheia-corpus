/-!
# Alman-Walsh Modular Transfer & Hilbert-Space Kreiss Exact Algebraic Cores

Standalone pure-`Init` Lean 4.37.1 formalization (zero Mathlib imports, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) certifying the exact finite and
universal algebraic cores of the LPI-505 Ring N2 Phase-2 Alman-Walsh & Kreiss theorems,
including our Phase-1.5 adversarial referee catch & exact rescue for §8's `k = 1, 2`
Strong-Kreiss strengthening.
-/

namespace AlmanKreissCore

/-! ## Part I: Integral Projected 3-Pass Involution Identity & Integral Walsh Factorization -/

/-- Exact 2×2 matrix over `Int`. -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

def Mat2.mul (A B : Mat2) : Mat2 :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10
    a01 := A.a00 * B.a01 + A.a01 * B.a11
    a10 := A.a10 * B.a00 + A.a11 * B.a10
    a11 := A.a10 * B.a01 + A.a11 * B.a11 }

/-- One-bit 3-pass involution identity over `Int`:
    `E_+(U) * Z * E_+(D_-) = F * V * E_+(U)` whenever `r * r = 1`. -/
theorem one_bit_three_pass_block (r : Int) (hr : r * r = 1) :
    let eU : Mat2 := ⟨1, 0, r, 1⟩
    let Z  : Mat2 := ⟨1, 0, 0, -1⟩
    let eD : Mat2 := ⟨1, r, 0, 1⟩
    let FV : Mat2 := ⟨0, r, r, 0⟩
    Mat2.mul (Mat2.mul eU Z) eD = Mat2.mul FV eU := by
  dsimp [Mat2.mul]
  congr 1 <;> grind

/-- One-bit integral cancellation `E_+(U) * E_-(U) = I` over `Int` (holds for ALL `r : Int`). -/
theorem one_bit_rise_cancel (r : Int) :
    let ePlus  : Mat2 := ⟨1, 0, r, 1⟩
    let eMinus : Mat2 := ⟨1, 0, -r, 1⟩
    Mat2.mul ePlus eMinus = ⟨1, 0, 0, 1⟩ := by
  dsimp [Mat2.mul]
  congr 1 <;> grind

/-- Structurally recursive popcount with explicit bit-width fuel (reduces cleanly in kernel `decide`). -/
def popcountFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => (n % 2) + popcountFuel fuel (n / 2)

/-- Exact signed parity `(-1)^k` as `Int`. -/
def signPow (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

theorem signPow_zero : signPow 0 = 1 := rfl

theorem signPow_succ (k : Nat) : signPow (k + 1) = -signPow k := by
  unfold signPow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : k % 2 = 1 := by omega
    have h1 : (k + 1) % 2 = 0 := by omega
    simp [h0, h1]

theorem signPow_add (a b : Nat) : signPow (a + b) = signPow a * signPow b := by
  induction b with
  | zero => simp [signPow_zero]
  | succ b ih =>
    rw [Nat.add_succ, signPow_succ, signPow_succ, ih]
    grind

/-- Binomial coefficient on `Nat`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def powInt (base : Int) : Nat → Int
  | 0 => 1
  | k + 1 => base * powInt base k

def sumNegTwoBinomAux (k : Nat) : Nat → Int
  | 0 => 1
  | j + 1 => sumNegTwoBinomAux k j + Int.ofNat (choose k (j + 1)) * powInt (-2) (j + 1)

def sumNegTwoBinom (k : Nat) : Int := sumNegTwoBinomAux k k

private theorem choose_gt_zero (n j : Nat) (h : n < j) : choose n j = 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j' =>
      simp only [choose]
      rw [ih j' (by omega), ih (j' + 1) (by omega)]

private theorem ofNat_add_eq (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem sumNegTwoBinomAux_succ (k j : Nat) :
    sumNegTwoBinomAux (k + 1) (j + 1) =
      sumNegTwoBinomAux k (j + 1) - 2 * sumNegTwoBinomAux k j := by
  induction j with
  | zero =>
    simp only [sumNegTwoBinomAux, choose, powInt, Nat.zero_add]
    rw [ofNat_add_eq]
    grind
  | succ j ih =>
    simp only [sumNegTwoBinomAux] at ih ⊢
    rw [ih]
    have hch : choose (k + 1) (j + 2) = choose k (j + 1) + choose k (j + 2) := rfl
    have hpow : powInt (-2) (j + 2) = (-2) * powInt (-2) (j + 1) := rfl
    change sumNegTwoBinomAux k (j + 1) - 2 * sumNegTwoBinomAux k j +
        Int.ofNat (choose (k + 1) (j + 2)) * powInt (-2) (j + 2) =
      sumNegTwoBinomAux k (j + 1) + Int.ofNat (choose k (j + 2)) * powInt (-2) (j + 2) -
        2 * (sumNegTwoBinomAux k j + Int.ofNat (choose k (j + 1)) * powInt (-2) (j + 1))
    rw [hch, hpow, ofNat_add_eq]
    grind

/-- Universal integral Walsh factorization theorem (`∀ k : Nat`):
    `∑_{S ⊆ I, |I| = k} (-2)^|S| = (-1)^k`, certifying `H_n = Z_⊆ diag((-2)^|S|) Z_⊆^T` over `ℤ`
    for ALL `n` and ALL entries `(x, y)` with `|x ∩ y| = k`. -/
theorem walsh_integral_factorization (k : Nat) :
    sumNegTwoBinom k = signPow k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sumNegTwoBinom
    rw [sumNegTwoBinomAux_succ]
    have htop : sumNegTwoBinomAux k (k + 1) = sumNegTwoBinomAux k k := by
      simp only [sumNegTwoBinomAux]
      rw [choose_gt_zero k (k + 1) (by omega)]
      simp
    rw [htop]
    change sumNegTwoBinom k - 2 * sumNegTwoBinom k = signPow (k + 1)
    rw [ih, signPow_succ]
    omega

/-- Chebyshev band predicate `|w - a/2| ≤ √a ↔ (2w - a)^2 ≤ 4a` in pure integer arithmetic. -/
def inChebyshevBand (a w : Nat) : Prop :=
  (2 * (w : Int) - (a : Int)) * (2 * (w : Int) - (a : Int)) ≤ 4 * (a : Int)

/-- Universal interval convexity of the Chebyshev band: any rising weight path between two
    band weights stays inside the band (`P E_+(U) P E_-(U) P = P` monotonicity core). -/
theorem chebyshev_band_convex (a w1 w2 w3 : Nat)
    (h1 : inChebyshevBand a w1) (h3 : inChebyshevBand a w3)
    (hle1 : w1 ≤ w2) (hle2 : w2 ≤ w3) :
    inChebyshevBand a w2 := by
  unfold inChebyshevBand at h1 h3 ⊢
  let d1 : Int := 2 * (w1 : Int) - (a : Int)
  let d2 : Int := 2 * (w2 : Int) - (a : Int)
  let d3 : Int := 2 * (w3 : Int) - (a : Int)
  change d1 * d1 ≤ 4 * (a : Int) at h1
  change d3 * d3 ≤ 4 * (a : Int) at h3
  change d2 * d2 ≤ 4 * (a : Int)
  have hd12 : d1 ≤ d2 := by omega
  have hd23 : d2 ≤ d3 := by omega
  by_cases hnonneg : 0 ≤ d2
  · have hmul : d2 * d2 ≤ d3 * d3 := Int.mul_le_mul hd23 hd23 hnonneg (by omega)
    omega
  · have hnd : -d2 ≤ -d1 := by omega
    have hmul : (-d2) * (-d2) ≤ (-d1) * (-d1) := Int.mul_le_mul hnd hnd (by omega) (by omega)
    have hsq1 : (-d2) * (-d2) = d2 * d2 := Int.neg_mul_neg d2 d2
    have hsq2 : (-d1) * (-d1) = d1 * d1 := Int.neg_mul_neg d1 d1
    rw [hsq1, hsq2] at hmul
    omega

/-- Exact 1-bit scalar 3-pass contraction kernel `∑_{m ≥ s} (-1)^{m-s} ∑_{b ≤ min(m, 1-t)} (-1)^b = δ_{s,t}`. -/
def bitThreePassCoeff (s t : Bool) : Int :=
  let tBar : Nat := if t then 0 else 1
  let sNat : Nat := if s then 1 else 0
  let term (m : Nat) : Int :=
    if sNat ≤ m then
      signPow (m - sNat) * (if m ≤ tBar then (if m = 0 then 1 else 0) else (if tBar = 0 then 1 else 0))
    else 0
  term 0 + term 1

theorem bitThreePassCoeff_eq_delta (s t : Bool) :
    bitThreePassCoeff s t = if s = t then 1 else 0 := by
  cases s <;> cases t <;> rfl

/-- Exact multi-bit tensor product of `bitThreePassCoeff` over arbitrary width `a : Nat`. -/
def multiBitThreePass : List (Bool × Bool) → Int
  | [] => 1
  | (s, t) :: rest => bitThreePassCoeff s t * multiBitThreePass rest

/-- Universal `a`-bit 3-pass identity: `F E_+(U) Z E_+(D_-) E_-(U) = V` acts as `δ_{S, T}` on ALL
    bitstrings of ANY length `a`, with pure integer coefficients in the commuting involutions. -/
theorem multiBitThreePass_eq_delta (bits : List (Bool × Bool)) :
    multiBitThreePass bits = if bits.all (fun p => p.1 == p.2) then 1 else 0 := by
  induction bits with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp only [multiBitThreePass, bitThreePassCoeff_eq_delta, ih, List.all_cons]
    cases s <;> cases t <;> simp

/-- Exact finite projected 3-pass band check for `a = 1, 2, 3, 4` using pure structural recursion. -/
def inBandBool (a s : Nat) : Bool :=
  let w := popcountFuel a s
  let diff : Int := 2 * (w : Int) - (a : Int)
  decide (diff * diff ≤ 4 * (a : Int))

def isSubmask (x y : Nat) : Bool := (x &&& y) == x

def projectedEntry (a src out : Nat) : Int :=
  let dim := 1 <<< a
  let full := dim - 1
  let preF := out ^^^ full
  let rec loopBot (m preF : Nat) : Nat → Int → Int
    | 0, bAcc => bAcc + (if isSubmask 0 m && isSubmask 0 preF then signPow 0 else 0)
    | b' + 1, bAcc =>
      let bc : Int :=
        if isSubmask (b' + 1) m && isSubmask (b' + 1) preF then
          signPow (popcountFuel a (b' + 1))
        else 0
      loopBot m preF b' (bAcc + bc)
  let rec loopMid : Nat → Int → Int
    | 0, acc =>
      if inBandBool a 0 && isSubmask src 0 then
        acc + signPow (popcountFuel a (0 ^^^ src)) * loopBot 0 preF 0 0
      else acc
    | m + 1, acc =>
      let contrib : Int :=
        if inBandBool a (m + 1) && isSubmask src (m + 1) then
          signPow (popcountFuel a ((m + 1) ^^^ src)) * loopBot (m + 1) preF (m + 1) 0
        else 0
      loopMid m (acc + contrib)
  loopMid (dim - 1) 0

def checkProjectedBand (a : Nat) : Bool :=
  let dim := 1 <<< a
  (List.range dim).all fun src =>
    if inBandBool a src then
      (List.range dim).all fun out =>
        if inBandBool a out then
          projectedEntry a src out == (if src == out then 1 else 0)
        else true
    else true

theorem projected_three_pass_a1 : checkProjectedBand 1 = true := by decide
theorem projected_three_pass_a2 : checkProjectedBand 2 = true := by decide
theorem projected_three_pass_a3 : checkProjectedBand 3 = true := by decide
theorem projected_three_pass_a4 : checkProjectedBand 4 = true := by decide

/-! ## Part II: Modular Degree-`p` Taylor Obstruction, Byte-Prime Cutoff & Cyclic Invertibility -/

/-- Exact factorial function on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Every `k ≥ 1` divides `k!`: hence `D_-^p = p! D_-^[p] ≡ 0 (mod p)` in characteristic `p`. -/
theorem self_dvd_fact (k : Nat) (hk : 1 ≤ k) : k ∣ fact k := by
  cases k with
  | zero => omega
  | succ m => exact ⟨fact m, rfl⟩

/-- Exact byte-prime obstruction threshold (`a_251 = 460`):
    - At `a = 459`, weight `250` lies in the Chebyshev band (`(2·250 - 459)^2 ≤ 4·459`)
      while `251` lies outside (`(2·251 - 459)^2 > 4·459`), so `u(459) = 250 < 251`.
    - At `a = 460`, weight `251` enters the Chebyshev band (`(2·251 - 460)^2 ≤ 4·460`)
      while `252` lies outside (`(2·252 - 460)^2 > 4·460`), so `u(460) = 251`.
    Hence all 54 byte primes (up to `251`) fail the Taylor ladder by `a = 460`. -/
theorem byte_prime_cutoff_251 :
    inChebyshevBand 459 250 ∧ ¬ inChebyshevBand 459 251 ∧
    inChebyshevBand 460 251 ∧ ¬ inChebyshevBand 460 252 := by
  unfold inChebyshevBand
  decide

/-- Exact integer core of Alman §6.4 Eq. (6.3):
    `H_1 diag(3,1) H_1 diag(1,2) H_1 = [[8, 0], [10, -6]]`,
    with cleared normalization `360 * [[1, 0], [1, 1]]` showing denominator support `{2, 3, 5}`. -/
theorem eq63_shear_exact :
    let H1 : Mat2 := ⟨1, 1, 1, -1⟩
    let D1 : Mat2 := ⟨3, 0, 0, 1⟩
    let D2 : Mat2 := ⟨1, 0, 0, 2⟩
    let A := Mat2.mul H1 (Mat2.mul D1 (Mat2.mul H1 (Mat2.mul D2 H1)))
    A = ⟨8, 0, 10, -6⟩ ∧
    Mat2.mul (Mat2.mul ⟨15, 0, 0, 12⟩ A) ⟨3, 0, 0, -5⟩ = ⟨360, 0, 360, 360⟩ := by
  decide

/-- Modular power `a^e mod m`. -/
def modPow (a e m : Nat) : Nat :=
  match e with
  | 0 => 1 % m
  | e' + 1 => (a * modPow a e' m) % m

/-- Geometric sum `∑_{k=0}^{N-1} w^k mod m`. -/
def geomSumMod (w N m : Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => (geomSumMod w n m + modPow w n m) % m

/-- Check full `N × N` cyclic DFT orthogonality `F^* F = N I (mod m)` for witness `(m, N, w)`. -/
def checkCyclicDFT (m N w invN : Nat) : Bool :=
  (modPow w N m == 1 % m) &&
  ((N * invN) % m == 1 % m) &&
  (List.range N).all fun i =>
    (List.range N).all fun j =>
      let dot := (List.range N).foldl
        (fun acc k => (acc + modPow w ((N - i) % N * k) m * modPow w (k * j) m) % m) 0
      ((dot * invN) % m == (if i == j then 1 % m else 0))

/-- Positive cyclic DFT invertibility certificates over `ℤ/p^e ℤ` where `N ∣ p - 1`. -/
theorem cyclic_dft_mod17_len8   : checkCyclicDFT 17  8  2   15  = true := by decide
theorem cyclic_dft_mod25_len4   : checkCyclicDFT 25  4  7   19  = true := by decide
theorem cyclic_dft_mod49_len6   : checkCyclicDFT 49  6  19  41  = true := by decide
theorem cyclic_dft_mod121_len10 : checkCyclicDFT 121 10 112 109 = true := by decide
theorem cyclic_dft_mod257_len16 : checkCyclicDFT 257 16 2   241 = true := by decide

/-- Negative control over `ℤ/9ℤ` (`p = 3`, `N = 3 ∤ 2 = p - 1`):
    `4^3 ≡ 1 (mod 9)` yet `1 + 4 + 4^2 ≡ 3 ≠ 0 (mod 9)` and `gcd(3, 9) = 3 ≠ 1`. -/
theorem cyclic_dft_mod9_obstruction :
    modPow 4 3 9 = 1 ∧ geomSumMod 4 3 9 = 3 ∧ Nat.gcd 3 9 = 3 := by
  decide

/-- Universal modular unit obstruction: if `m ∣ N`, then `N` has no multiplicative
    inverse mod `m`, ruling out normalized length-`N` DFT inversion whenever `p ∣ N`. -/
theorem no_unit_if_dvd_mod (m N : Nat) (hdvd : m ∣ N) :
    ∀ inv : Nat, (N * inv) % m ≠ 1 := by
  intro inv h
  rcases hdvd with ⟨q, hq⟩
  rw [hq] at h
  have h0 : (m * q * inv) % m = 0 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_mod_right m (q * inv)
  omega

/-- Universal signed-shift telescoping identity for `𝔽_p[X]/(X^M + 1)`:
    For EVERY odd `p = 2t + 1` and EVERY integer `x` with `x^M = -1` (e.g. `X` mod `X^M + 1`),
    `(x^3 - 1) * (∑_{k=0}^{M-1} x^{3k}) = x^{3M} - 1 = (-1)^3 - 1 = -2`, and `-2` is a unit mod `p`
    with inverse `t` (`(-2) * t ≡ 1 (mod 2t + 1)`). Certifies Astra §2's signed-shift inversion
    for ALL odd characteristics `p` and ALL powers `M`! -/
def geomPowInt (y : Int) : Nat → Int
  | 0 => 0
  | n + 1 => geomPowInt y n + powInt y n

theorem geomPowInt_telescope (y : Int) (M : Nat) :
    (y - 1) * geomPowInt y M = powInt y M - 1 := by
  induction M with
  | zero => simp [geomPowInt, powInt]
  | succ n ih =>
    simp only [geomPowInt, powInt]
    rw [Int.mul_add, ih]
    grind

theorem signed_shift_neg_two_unit (t : Int) :
    (-2 : Int) * t + (2 * t + 1) = 1 := by
  grind

/-! ## Part III: Exact Hilbert-Space Kreiss Identities, §8 Referee Catch + Rescue, & Shift Witnesses -/

/-- Exact rational Kreiss parametrization identities cleared over `ℤ` for ALL `u, v : Int`
    (representing `r = u/v ∈ (0, 1)`, `K = (u^2+v^2)/(v^2-u^2)`, `d = 2uv/(u^2+v^2)`,
     `D = (v+u)/(v-u)`, `b = 4uv/(u+v)^2`). -/
theorem kreiss_param_K_d (u v : Int) :
    (u * u + v * v) * (u * u + v * v) - (2 * u * v) * (2 * u * v) =
      (v * v - u * u) * (v * v - u * u) := by
  grind

theorem kreiss_param_b_D (u v : Int) :
    (u + v) * (u + v) - 4 * u * v = (v - u) * (v - u) := by
  grind

theorem kreiss_param_two_sub_b_mul_d (u v : Int) :
    (2 * ((u + v) * (u + v)) - 4 * u * v) * (2 * u * v) =
      (4 * u * v) * (u * u + v * v) := by
  grind

/-- §6 Step 2 Constrained-Hessian exact identity `g_p = 1 - b` cleared over `ℤ`. -/
theorem constrained_hessian_gp (bn bd : Int) :
    (bd - bn) * ((bd + bn) * (bd + bn)) + (bd + bn) * ((bd - bn) * (bd - bn)) =
      2 * bd * ((bd + bn) * (bd - bn)) := by
  grind

/-- §6 Step 2 Constrained-Hessian exact curvature difference `g_2 - g_p = b(1 + b)` cleared over `ℤ`. -/
theorem constrained_hessian_g2_sub_gp (bn bd : Int) :
    ((bd + bn) * (bd + bn) + (bd - bn) * (bd - bn)) - 2 * (bd * (bd - bn)) =
      2 * (bn * (bd + bn)) := by
  grind

/-- §8 Eq. (1) Strong-Kreiss Variance Identity cleared over `ℤ` for ALL `u, v, vSq, zSq, ip : Int`:
    `2 * ((s^2 - m^2) vSq + 2 s d2 ip + d2^2 zSq) = d2 * (p2(vSq+2ip+zSq) - q2(vSq-2ip+zSq))`. -/
theorem strong_kreiss_variance_identity (u v vSq zSq ip : Int) :
    let s := u * u + v * v
    let m := v * v - u * u
    let d2 := 2 * u * v
    let p2 := (v + u) * (v + u)
    let q2 := (v - u) * (v - u)
    2 * ((s * s * vSq + 2 * s * d2 * ip + (d2 * d2) * zSq) - m * m * vSq) =
      d2 * (p2 * (vSq + 2 * ip + zSq) - q2 * (vSq - 2 * ip + zSq)) := by
  dsimp only
  grind

/-- §8 Operator Factorization Identity `I - P = [I + (2/d - 1) P](I - B)` cleared over `ℤ`. -/
theorem strong_kreiss_operator_factorization (d x : Int) :
    (d * (1 + x) + (2 - d)) * (d * x) = (d * x) * (2 + d * x) := by
  grind

/-- **PHASE-1.5 REFEREE CATCH (`§8` `k = 1, 2` Remark Bug):**
    Refutes Astra's equality `‖(I + Q_0) / 2‖_2 = K` for EVERY `D = p / q > 1` (`0 < q < p`).
    Indeed `(4 K - D)^2 - (D^2 + 4) = 4 / D^2 > 0` (cleared: `4 q^4 > 0`), proving
    `‖(I + Q_0) / 2‖_2 = (D + √(D^2 + 4)) / 4 < K = (D + D^{-1}) / 2` STRICTLY for ALL `D > 1`! -/
theorem sec8_k12_astra_bug_refutation (p q : Int) (hq : 0 < q) :
    let num := p * p + 2 * q * q
    num * num - p * p * (p * p + 4 * q * q) = 4 * (q * q) * (q * q) ∧
    0 < 4 * (q * q) * (q * q) := by
  dsimp only
  have heq : (p * p + 2 * q * q) * (p * p + 2 * q * q) - p * p * (p * p + 4 * q * q) =
      4 * (q * q) * (q * q) := by grind
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq4 : 0 < (q * q) * (q * q) := Int.mul_pos hq2 hq2
  have hpos : 0 < 4 * (q * q) * (q * q) := by
    have : 4 * (q * q) * (q * q) = 4 * ((q * q) * (q * q)) := Int.mul_assoc _ _ _
    omega
  exact ⟨heq, hpos⟩

/-- **PHASE-1.5 EXACT RESCUE (`§8` `k = 1, 2` Strengthening at `c = d / 2`):**
    Proves universally for ALL `0 < a < b` (representing `d = a / b ∈ (0, 1)`) that at `c = d / 2`,
    the cleared numerator of `(1 - d^2)(1 + d/2)^4 (a_m^2 + K b_m - K^2)` equals
    `a^2 b^2 (8 b^2 + 8 a b - a^2) > 0`, certifying `‖(P'_{0, d/2})^2‖_2 > K` for EVERY `K > 1`! -/
theorem sec8_k12_rescue_at_d_half (a b : Int) (ha : 0 < a) (hab : a < b) :
    let lhs :=
      16 * (b * b - a * a) * (b * b * b * b) +
      16 * a * (2 * b + a) * (b + a) * (b * b * b) -
      (2 * b + a) * (2 * b + a) * (2 * b + a) * (2 * b + a) * (b * b)
    lhs = a * a * (b * b) * (8 * (b * b) + 8 * (a * b) - a * a) ∧
    0 < lhs := by
  dsimp only
  have heq :
      16 * (b * b - a * a) * (b * b * b * b) +
      16 * a * (2 * b + a) * (b + a) * (b * b * b) -
      (2 * b + a) * (2 * b + a) * (2 * b + a) * (2 * b + a) * (b * b) =
        a * a * (b * b) * (8 * (b * b) + 8 * (a * b) - a * a) := by
    grind
  have hb : 0 < b := by omega
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  have hb2 : 0 < b * b := Int.mul_pos hb hb
  have hab_sq : a * a < b * b := Int.mul_lt_mul hab (by omega) ha (by omega)
  have hab_pos : 0 < a * b := Int.mul_pos ha hb
  have hfac : 0 < 8 * (b * b) + 8 * (a * b) - a * a := by omega
  have hpos : 0 < a * a * (b * b) * (8 * (b * b) + 8 * (a * b) - a * a) :=
    Int.mul_pos (Int.mul_pos ha2 hb2) hfac
  exact ⟨heq, heq ▸ hpos⟩

/-- §6 Step 3 Exact 1-pair tent-kernel indicator identity: for ANY `0 ≤ x, y ≤ M`,
    the count of cells `k ∈ [0, M-1]` with `(x ≤ k ∧ y ≤ k)` plus `(k < x ∧ k < y)` is `M - |x - y|`. -/
theorem tent_pair_indicator_count (M x y : Nat) (hx : x ≤ M) (hy : y ≤ M) :
    let dist := if x ≤ y then y - x else x - y
    let hi := if x ≤ y then y else x
    let lo := if x ≤ y then x else y
    (M - hi) + lo = M - dist := by
  dsimp only
  split <;> omega

def tentQuad (M : Nat) (pts : List (Nat × Int)) : Int :=
  pts.foldl (fun acc p =>
    acc + pts.foldl (fun acc2 q =>
      let dist : Int := if p.1 ≤ q.1 then (q.1 - p.1 : Int) else (p.1 - q.1 : Int)
      acc2 + p.2 * q.2 * ((M : Int) - dist)) 0) 0

def tentGram (M : Nat) (pts : List (Nat × Int)) : Int :=
  (List.range M).foldl (fun acc k =>
    let L := pts.foldl (fun s p => if p.1 ≤ k then s + p.2 else s) 0
    let R := pts.foldl (fun s p => if k < p.1 then s + p.2 else s) 0
    acc + (L * L + R * R)) 0

theorem tent_gram_exact_sample1 :
    let pts : List (Nat × Int) := [(0, 3), (4, -7), (8, 4), (14, 2), (20, -5)]
    tentQuad 20 pts = tentGram 20 pts ∧ 0 ≤ tentQuad 20 pts := by
  decide

theorem tent_gram_exact_sample2 :
    let pts : List (Nat × Int) := [(1, -5), (4, 9), (8, 1), (15, 2), (20, -3)]
    tentQuad 20 pts = tentGram 20 pts ∧ 0 ≤ tentQuad 20 pts := by
  decide

/-- Pure structurally recursive (zero `Array`, zero `gcd`, zero well-founded recursion!)
    exact integer Strong-Kreiss shift violation certifier at `s = 1` (`d_0 = 1`):
    Uses common denominator `W_0 = bDen^{N-1} * (N-1)!`, so `P_j = W_j / W_0` is an exact `Nat`,
    `W_{j} = W_{j-1} / (bDen * j) * (bDen * j + bNum)` (`j = 1 .. N-1`).
    For `x_j = P_j^{-1/2}` (`j < m`), clears denominators by `Q_0 = ∏_{r=1}^{m-1} (bDen * r + bNum)`,
    so `c_j = Q_0 * W_0 / W_j` is exact `Nat` (`c_j * W_j = Q_0 * W_0`)!
    Each step of `(2I - S_N)^{-1}` in `2^j`-scaled `c`-coordinates is pure prefix addition! -/
def buildWeightsAux (bNum bDen : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, w => [w]
  | rem + 1, j, w =>
    let wNext := (w / (bDen * j)) * (bDen * j + bNum)
    w :: buildWeightsAux bNum bDen rem (j + 1) wNext

def prodFactors (bNum bDen : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | rem + 1, j => (bDen * j + bNum) * prodFactors bNum bDen rem (j + 1)

def prefixSumsAux : Nat → List Nat → List Nat
  | _, [] => []
  | acc, x :: xs =>
    let acc' := acc + x
    acc' :: prefixSumsAux acc' xs

def applyPrefixSums : Nat → List Nat → List Nat
  | 0, xs => xs
  | k + 1, xs => applyPrefixSums k (prefixSumsAux 0 xs)

def initScaledVec (m q0 w0 : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | j, w :: ws =>
    let val := if j < m then ((q0 * w0) / w) * (1 <<< j) else 0
    val :: initScaledVec m q0 w0 (j + 1) ws

def sumOldVec (m q0 w0 : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | j, w :: ws =>
    let term := if j < m then (q0 * w0) / w else 0
    term + sumOldVec m q0 w0 (j + 1) ws

def sumNewVec (N : Nat) : Nat → List Nat → List Nat → Nat
  | _, [], _ => 0
  | _, _, [] => 0
  | j, w :: ws, b :: bs =>
    let shift := 2 * (N - 1 - j)
    w * (b * b) * (1 <<< shift) + sumNewVec N (j + 1) ws bs

def checkExactDivisible (bNum bDen : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | rem + 1, j, w =>
    (w % (bDen * j) == 0) &&
    checkExactDivisible bNum bDen rem (j + 1) ((w / (bDen * j)) * (bDen * j + bNum))

def checkShiftViolationStructural (N k m bNum bDen KNum KDen : Nat) : Bool :=
  let w0 := (bDen ^ (N - 1)) * fact (N - 1)
  let ws := buildWeightsAux bNum bDen (N - 1) 1 w0
  let q0 := prodFactors bNum bDen (m - 1) 1
  let b0 := initScaledVec m q0 w0 0 ws
  let bk := applyPrefixSums k b0
  -- old = sum_{j<m} W_j * (Q_0 W_0 / W_j)^2 = Q_0 * W_0 * sum_{j<m} (Q_0 W_0 / W_j)
  let oldBase := q0 * w0 * sumOldVec m q0 w0 0 ws
  let oldInt := oldBase * (1 <<< (2 * (N - 1 + k)))
  let newInt := sumNewVec N 0 ws bk
  checkExactDivisible bNum bDen (N - 1) 1 w0 &&
  decide (KDen * KDen * newInt > KNum * KNum * oldInt)

/-- Machine-checked Strong-Kreiss failure witness for the ordinary-optimal shift `S_24`
    at `K = 13/12`, `b = 5/9` (`N = 24, k = 8, s = 1, m = 16`):
    certifies `144 ‖(2I - S_24)^{-8} x‖^2 > 169 ‖x‖^2` (`ratio > 13/12 = K`). -/
theorem shift_strong_kreiss_violation_K13_12 :
    checkShiftViolationStructural 24 8 16 5 9 13 12 = true := by
  decide

/-- Machine-checked Strong-Kreiss failure witness for the ordinary-optimal shift `S_32`
    at `K = 5/4`, `b = 3/4` (`N = 32, k = 10, s = 1, m = 16`):
    certifies `16 ‖(2I - S_32)^{-10} x‖^2 > 25 ‖x‖^2` (`ratio > 5/4 = K`). -/
theorem shift_strong_kreiss_violation_K5_4 :
    checkShiftViolationStructural 32 10 16 3 4 5 4 = true := by
  decide

/-- Exact Strong-Kreiss dimension gap certificates (`§8`):
    - At `K = 5/4` (`d = 3/5, D = 2, b = 3/4`): `C = 2209/48`, `C D^2 = 2209/12`,
      `δ_K = 9/13766 < 3/4`, `γ = 20631/27532`, verifying `δ_K (1/γ^2 + C D^2) < 1/D^2 = 1/4`.
    - At `K = 5/3` (`d = 4/5, D = 3, b = 8/9`): `C = 392/9`, `C D^2 = 392`,
      `δ_K = 8/57177 < 8/9`, `γ = 50816/57177`, verifying `δ_K (1/γ^2 + C D^2) < 1/D^2 = 1/9`. -/
theorem strong_kreiss_gap_cert_K5_4 :
    let gn := 20631
    let gd := 27532
    -- (9 / 13766) * (gd^2 / gn^2 + 2209 / 12) < 1 / 4
    -- Clear 4 * 12 * 13766 * gn^2:
    4 * 9 * (12 * gd * gd + 2209 * gn * gn) < 12 * 13766 * gn * gn := by
  decide

theorem strong_kreiss_gap_cert_K5_3 :
    let gn := 50816
    let gd := 57177
    -- (8 / 57177) * (gd^2 / gn^2 + 392) < 1 / 9
    9 * 8 * (gd * gd + 392 * gn * gn) < 57177 * gn * gn := by
  decide

end AlmanKreissCore
