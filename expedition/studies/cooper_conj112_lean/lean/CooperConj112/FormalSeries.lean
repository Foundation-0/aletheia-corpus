/-
  CooperConj112/FormalSeries.lean
  Pure-Init Lean 4.36.0 Formal Power Series ring over Z and (Z/mZ)[[q]]:
    - Cauchy product, powers, V_p stretching, formal derivative, and composition
    - Exact ring laws & mod-m congruences
    - Unit cancellation in (Z/mZ)[[q]] (c_0 ≡ 1 mod m)
    - Substitution injectivity for X in q + q^2 Z[[q]]
    - Fermat power congruences A(q)^3 ≡ A(q^3) (mod 3) and A(q)^5 ≡ A(q^5) (mod 5)
    - Universal p-adic Taylor expansion Z(X) ≡ Z(Y) + (X - Y) Z'(Y) (mod p^2)
    - Formal derivative Leibniz rule & vanishing on V_p-stretched series mod p

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide, zero set_option.
-/

namespace CooperConj112

/-! ## 1. Core Definitions & Pure-Init Helpers -/

/-- Formal power series over `Int`, represented by its coefficient sequence `Nat → Int`. -/
abbrev FPS := Nat → Int

theorem ite_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem if_true_eq {α : Type} (a b : α) : (if (true = true) then a else b) = a := rfl
theorem if_false_eq {α : Type} (a b : α) : (if (false = true) then a else b) = b := rfl

theorem nat_beq_self (a : Nat) : (a == a) = true := by
  induction a with
  | zero => rfl
  | succ k ih => exact ih

theorem nat_beq_true {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h; exact nat_beq_self a

theorem nat_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (h rfl)
    | succ m => rfl
  | succ k ih =>
    cases b with
    | zero => rfl
    | succ m => exact ih (fun heq => h (congrArg Nat.succ heq))

theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : c * a < c * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hba : b ≤ a := by omega
    have hmul : c * b ≤ c * a := Nat.mul_le_mul_left c hba
    omega

theorem nat_pow_lt_pow_right {a m n : Nat} (ha : 1 < a) (hmn : m < n) : a ^ m < a ^ n := by
  have hstep : ∀ k : Nat, a ^ k < a ^ (k + 1) := fun k => by
    have hpos : 0 < a ^ k := Nat.pow_pos (by omega)
    rw [Nat.pow_succ]
    have h2 : a ^ k * 2 ≤ a ^ k * a := Nat.mul_le_mul_left (a ^ k) (by omega)
    omega
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m hmn)
  | succ k ih =>
    by_cases hmk : m < k
    · exact Nat.lt_trans (ih hmk) (hstep k)
    · have heq : m = k := by omega
      subst heq
      exact hstep m

theorem nat_div_lt_of_lt_mul {x a b : Nat} (h : x < a * b) : x / a < b := by
  by_cases hlt : x / a < b
  · exact hlt
  · have hge : b ≤ x / a := by omega
    have hmul : a * b ≤ a * (x / a) := Nat.mul_le_mul_left a hge
    have hdm := Nat.div_add_mod x a
    omega

theorem nat_succ_div_of_mod_zero (m p : Nat) (hp : 0 < p) (hdiv : (m + 1) % p = 0) :
    (m + 1) / p = m / p + 1 := by
  have h1 := Nat.div_add_mod (m + 1) p
  have h2 := Nat.div_add_mod m p
  have hm : m % p < p := Nat.mod_lt m hp
  have hlt1 : p * (m / p) < p * ((m + 1) / p) := by omega
  have hgt1 : m / p < (m + 1) / p := nat_lt_of_mul_lt_mul_left hlt1
  have hle2 : p * ((m + 1) / p) ≤ p * (m / p + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hle2' : (m + 1) / p ≤ m / p + 1 := Nat.le_of_mul_le_mul_left hle2 hp
  omega

theorem nat_succ_div_of_mod_ne_zero (m p : Nat) (hp : 0 < p) (hdiv : (m + 1) % p ≠ 0) :
    (m + 1) / p = m / p := by
  have h1 := Nat.div_add_mod (m + 1) p
  have h2 := Nat.div_add_mod m p
  have hm1 : (m + 1) % p < p := Nat.mod_lt (m + 1) hp
  have hm2 : m % p < p := Nat.mod_lt m hp
  have hle1 : m / p ≤ (m + 1) / p := Nat.div_le_div_right (by omega)
  have hlt2 : p * ((m + 1) / p) < p * (m / p + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hlt2' : (m + 1) / p < m / p + 1 := nat_lt_of_mul_lt_mul_left hlt2
  omega

/-- Finite integer sum `∑_{i=0}^{n-1} f i`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_base (f : Nat → Int) : sumInt 0 f = 0 := rfl
theorem sumInt_succ (n : Nat) (f : Nat → Int) : sumInt (n + 1) f = sumInt n f + f n := rfl

/-- Pointwise equality of formal power series (avoids requiring `funext`). -/
def EqFPS (a b : FPS) : Prop := ∀ n : Nat, a n = b n

/-- Coefficientwise congruence modulo `m`. -/
def ModEqFPS (m : Int) (a b : FPS) : Prop := ∀ n : Nat, a n % m = b n % m

/-- Truncated coefficientwise congruence modulo `m` for `0 ≤ n ≤ N`. -/
def ModEqUpTo (m : Int) (N : Nat) (a b : FPS) : Prop := ∀ n : Nat, n ≤ N → a n % m = b n % m

def zeroFPS : FPS := fun _ => 0
def oneFPS : FPS := fun n => if n == 0 then 1 else 0
def constFPS (c : Int) : FPS := fun n => if n == 0 then c else 0
def monoFPS (k : Nat) (c : Int) : FPS := fun n => if n == k then c else 0
def varFPS : FPS := monoFPS 1 1

def addFPS (a b : FPS) : FPS := fun n => a n + b n
def subFPS (a b : FPS) : FPS := fun n => a n - b n
def negFPS (a : FPS) : FPS := fun n => -a n
def scaleFPS (c : Int) (a : FPS) : FPS := fun n => c * a n

/-- Cauchy product `(a * b)_n = ∑_{i=0}^{n} a_i * b_{n-i}`. -/
def mulFPS (a b : FPS) : FPS :=
  fun n => sumInt (n + 1) (fun i => a i * b (n - i))

/-- Natural-number power of a formal power series. -/
def powFPS (a : FPS) : Nat → FPS
  | 0 => oneFPS
  | k + 1 => mulFPS (powFPS a k) a

/-- Operator `V_p`: `(V_p a)(q) = a(q^p)` (for `p > 0`). -/
def stretchFPS (p : Nat) (a : FPS) : FPS :=
  fun n => if p == 0 then 0 else if n % p == 0 then a (n / p) else 0

/-- Formal derivative `(D a)_n = (n + 1) * a_{n + 1}`. -/
def derivFPS (a : FPS) : FPS :=
  fun n => ((n + 1 : Nat) : Int) * a (n + 1)

/-- Truncation `∑_{k=0}^{N} a_k q^k`. -/
def truncFPS (N : Nat) (a : FPS) : FPS :=
  fun n => if n ≤ N then a n else 0

/-- Formal power series composition `(A ∘ X)_n = ∑_{k=0}^{n} A_k * (X^k)_n`
    (exact whenever `X 0 = 0`, since `(X^k)_n = 0` for all `k > n`). -/
def composeFPS (A X : FPS) : FPS :=
  fun n => sumInt (n + 1) (fun k => A k * powFPS X k n)

/-- Evaluate a polynomial `∑_{i} c_i X^i` given as a `List Int` as an FPS. -/
def polyListFPSAux : Nat → List Int → FPS
  | _, [] => zeroFPS
  | i, c :: rest => addFPS (monoFPS i c) (polyListFPSAux (i + 1) rest)

def polyListFPS (coeffs : List Int) : FPS := polyListFPSAux 0 coeffs

/-- Homogeneous evaluation `∑_{i} c_i V^i U^{deg - i}`. -/
def evalHomogFPSAux (deg : Nat) (V U : FPS) : Nat → List Int → FPS
  | _, [] => zeroFPS
  | i, c :: rest =>
    addFPS
      (scaleFPS c (mulFPS (powFPS V i) (powFPS U (deg - i))))
      (evalHomogFPSAux deg V U (i + 1) rest)

def evalHomogFPS (coeffs : List Int) (deg : Nat) (V U : FPS) : FPS :=
  evalHomogFPSAux deg V U 0 coeffs

theorem zeroFPS_at (n : Nat) : zeroFPS n = 0 := rfl
theorem oneFPS_at (n : Nat) : oneFPS n = if n == 0 then 1 else 0 := rfl
theorem monoFPS_at (k : Nat) (c : Int) (n : Nat) : monoFPS k c n = if n == k then c else 0 := rfl
theorem addFPS_at (a b : FPS) (n : Nat) : addFPS a b n = a n + b n := rfl
theorem subFPS_at (a b : FPS) (n : Nat) : subFPS a b n = a n - b n := rfl
theorem scaleFPS_at (c : Int) (a : FPS) (n : Nat) : scaleFPS c a n = c * a n := rfl
theorem mulFPS_at (a b : FPS) (n : Nat) :
    mulFPS a b n = sumInt (n + 1) (fun i => a i * b (n - i)) := rfl
theorem powFPS_zero_at (a : FPS) (n : Nat) : powFPS a 0 n = oneFPS n := rfl
theorem powFPS_succ_at (a : FPS) (k n : Nat) :
    powFPS a (k + 1) n = mulFPS (powFPS a k) a n := rfl
theorem stretchFPS_at (p : Nat) (a : FPS) (n : Nat) :
    stretchFPS p a n = if p == 0 then 0 else if n % p == 0 then a (n / p) else 0 := rfl
theorem derivFPS_at (a : FPS) (n : Nat) :
    derivFPS a n = ((n + 1 : Nat) : Int) * a (n + 1) := rfl
theorem truncFPS_at (N : Nat) (a : FPS) (n : Nat) :
    truncFPS N a n = if n ≤ N then a n else 0 := rfl
theorem composeFPS_at (A X : FPS) (n : Nat) :
    composeFPS A X n = sumInt (n + 1) (fun k => A k * powFPS X k n) := rfl

/-! ## 2. Finite Sum Identities (`sumInt`) -/

theorem sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumInt_succ, ih]
    omega

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]
    omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]
    omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero =>
    rw [sumInt_base, sumInt_base, Int.mul_zero]
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ, ih, Int.mul_add]

theorem sumInt_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero =>
    rw [sumInt_base, sumInt_base, Int.zero_mul]
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ, ih, Int.add_mul]

theorem sumInt_shift_one (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero =>
    rw [sumInt_succ, sumInt_base, sumInt_base]
    omega
  | succ k ih =>
    rw [sumInt_succ, ih, sumInt_succ]
    omega

theorem sumInt_rev (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => f (n - 1 - i)) = sumInt n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumInt_shift_one]
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0]
    have htail :
        sumInt k (fun i => f (k + 1 - 1 - (i + 1))) = sumInt k (fun i => f (k - 1 - i)) := by
      apply sumInt_congr
      intro i _
      have heq : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
      rw [heq]
    rw [htail, ih, sumInt_succ]
    omega

theorem sumInt_delta (n k : Nat) (f : Nat → Int) (hk : k < n) :
    sumInt n (fun i => if i == k then f i else 0) = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sumInt_succ]
    by_cases hkm : k = m
    · subst hkm
      have hzero : sumInt k (fun i => if i == k then f i else 0) = 0 := by
        rw [sumInt_congr k _ (fun _ => 0)]
        · exact sumInt_zero k
        · intro i hi
          have hne : (i == k) = false := nat_beq_false (by omega)
          rw [hne]
          rfl
      have hself : (k == k) = true := nat_beq_self k
      rw [hzero, hself, if_true_eq]
      omega
    · have hklt : k < m := by omega
      have hne : (m == k) = false := nat_beq_false (by omega)
      rw [ih hklt, hne, if_false_eq]
      omega

theorem sumInt_delta_out (n k : Nat) (f : Nat → Int) (hk : n ≤ k) :
    sumInt n (fun i => if i == k then f i else 0) = 0 := by
  rw [sumInt_congr n _ (fun _ => 0)]
  · exact sumInt_zero n
  · intro i hi
    have hne : (i == k) = false := nat_beq_false (by omega)
    rw [hne]
    rfl

theorem sumInt_emod_congr (m : Int) (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i % m = g i % m) :
    sumInt n f % m = sumInt n g % m := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ, Int.add_emod, ih (fun i hi => h i (by omega)), h k (by omega),
        ← Int.add_emod]

/-- Swap order of summation in a triangular double sum `∑_{i=0}^n ∑_{j=0}^i F i j`. -/
theorem sumInt_triangle_swap (n : Nat) (F : Nat → Nat → Int) :
    sumInt (n + 1) (fun i => sumInt (i + 1) (fun j => F i j)) =
    sumInt (n + 1) (fun j => sumInt (n + 1 - j) (fun t => F (j + t) j)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hlhs :
        sumInt (k + 2) (fun i => sumInt (i + 1) (fun j => F i j)) =
        sumInt (k + 1) (fun i => sumInt (i + 1) (fun j => F i j)) +
        sumInt (k + 2) (fun j => F (k + 1) j) := sumInt_succ _ _
    have hrhs :
        sumInt (k + 2) (fun j => sumInt (k + 2 - j) (fun t => F (j + t) j)) =
        sumInt (k + 1) (fun j => sumInt (k + 2 - j) (fun t => F (j + t) j)) +
        sumInt (k + 2 - (k + 1)) (fun t => F ((k + 1) + t) (k + 1)) := sumInt_succ _ _
    rw [hlhs, hrhs, ih]
    have hlast : sumInt (k + 2 - (k + 1)) (fun t => F ((k + 1) + t) (k + 1)) = F (k + 1) (k + 1) := by
      have h1 : k + 2 - (k + 1) = 1 := by omega
      rw [h1, sumInt_succ, sumInt_base]
      have h0 : k + 1 + 0 = k + 1 := by omega
      rw [h0]
      omega
    have hmid :
        sumInt (k + 2) (fun j => F (k + 1) j) =
        sumInt (k + 1) (fun j => F (k + 1) j) + F (k + 1) (k + 1) := sumInt_succ _ _
    rw [hlast, hmid]
    have hcomb :
        sumInt (k + 1) (fun j => sumInt (k + 1 - j) (fun t => F (j + t) j)) +
        sumInt (k + 1) (fun j => F (k + 1) j) =
        sumInt (k + 1) (fun j => sumInt (k + 2 - j) (fun t => F (j + t) j)) := by
      rw [← sumInt_add]
      apply sumInt_congr
      intro j hj
      have hlen : k + 2 - j = (k + 1 - j) + 1 := by omega
      rw [hlen, sumInt_succ]
      have hidx : j + (k + 1 - j) = k + 1 := by omega
      rw [hidx]
    omega

/-! ## 3. Exact Ring Laws for `FPS` -/

theorem eqFPS_refl (a : FPS) : EqFPS a a := fun _ => rfl
theorem eqFPS_symm {a b : FPS} (h : EqFPS a b) : EqFPS b a := fun n => (h n).symm
theorem eqFPS_trans {a b c : FPS} (h1 : EqFPS a b) (h2 : EqFPS b c) : EqFPS a c :=
  fun n => (h1 n).trans (h2 n)

theorem eqFPS_add {a1 a2 b1 b2 : FPS} (ha : EqFPS a1 a2) (hb : EqFPS b1 b2) :
    EqFPS (addFPS a1 b1) (addFPS a2 b2) := fun n => by
  rw [addFPS_at, addFPS_at, ha n, hb n]

theorem eqFPS_sub {a1 a2 b1 b2 : FPS} (ha : EqFPS a1 a2) (hb : EqFPS b1 b2) :
    EqFPS (subFPS a1 b1) (subFPS a2 b2) := fun n => by
  rw [subFPS_at, subFPS_at, ha n, hb n]

theorem eqFPS_scale (c : Int) {a b : FPS} (h : EqFPS a b) :
    EqFPS (scaleFPS c a) (scaleFPS c b) := fun n => by
  rw [scaleFPS_at, scaleFPS_at, h n]

theorem eqFPS_mul {a1 a2 b1 b2 : FPS} (ha : EqFPS a1 a2) (hb : EqFPS b1 b2) :
    EqFPS (mulFPS a1 b1) (mulFPS a2 b2) := fun n => by
  rw [mulFPS_at, mulFPS_at]
  apply sumInt_congr
  intro i _
  rw [ha i, hb (n - i)]

theorem eqFPS_pow {a b : FPS} (h : EqFPS a b) (k : Nat) :
    EqFPS (powFPS a k) (powFPS b k) := by
  induction k with
  | zero => exact eqFPS_refl oneFPS
  | succ k ih => exact eqFPS_mul ih h

theorem mulFPS_comm (a b : FPS) : EqFPS (mulFPS a b) (mulFPS b a) := by
  intro n
  rw [mulFPS_at, mulFPS_at, ← sumInt_rev (n + 1) (fun i => b i * a (n - i))]
  apply sumInt_congr
  intro i hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, Int.mul_comm]

theorem mulFPS_assoc (a b c : FPS) :
    EqFPS (mulFPS (mulFPS a b) c) (mulFPS a (mulFPS b c)) := by
  intro n
  rw [mulFPS_at, mulFPS_at]
  have hlhs :
      sumInt (n + 1) (fun i => mulFPS a b i * c (n - i)) =
      sumInt (n + 1) (fun i => sumInt (i + 1) (fun j => a j * b (i - j) * c (n - i))) := by
    apply sumInt_congr
    intro i _
    rw [mulFPS_at, ← sumInt_mul_right]
  rw [hlhs, sumInt_triangle_swap]
  apply sumInt_congr
  intro j hj
  rw [mulFPS_at, ← sumInt_mul_left]
  have hlen : n + 1 - j = (n - j) + 1 := by omega
  rw [hlen]
  apply sumInt_congr
  intro t _
  have hsub1 : j + t - j = t := by omega
  have hsub2 : n - (j + t) = n - j - t := by omega
  rw [hsub1, hsub2, Int.mul_assoc]

theorem mulFPS_one_left (a : FPS) : EqFPS (mulFPS oneFPS a) a := by
  intro n
  rw [mulFPS_at]
  have hEq :
      sumInt (n + 1) (fun i => oneFPS i * a (n - i)) =
      sumInt (n + 1) (fun i => if i == 0 then 1 * a (n - i) else 0) := by
    apply sumInt_congr
    intro i _
    rw [oneFPS_at]
    cases (i == 0)
    · exact Int.zero_mul _
    · rfl
  rw [hEq, sumInt_delta (n + 1) 0 (fun i => 1 * a (n - i)) (by omega)]
  have hsub : n - 0 = n := by omega
  rw [hsub, Int.one_mul]

theorem mulFPS_one_right (a : FPS) : EqFPS (mulFPS a oneFPS) a :=
  eqFPS_trans (mulFPS_comm a oneFPS) (mulFPS_one_left a)

theorem mulFPS_zero_left (a : FPS) : EqFPS (mulFPS zeroFPS a) zeroFPS := by
  intro n
  rw [mulFPS_at, zeroFPS_at]
  rw [sumInt_congr (n + 1) _ (fun _ => 0)]
  · exact sumInt_zero (n + 1)
  · intro i _; exact Int.zero_mul _

theorem mulFPS_zero_right (a : FPS) : EqFPS (mulFPS a zeroFPS) zeroFPS :=
  eqFPS_trans (mulFPS_comm a zeroFPS) (mulFPS_zero_left a)

theorem mulFPS_add_left (a b c : FPS) :
    EqFPS (mulFPS (addFPS a b) c) (addFPS (mulFPS a c) (mulFPS b c)) := by
  intro n
  rw [mulFPS_at, addFPS_at, mulFPS_at, mulFPS_at, ← sumInt_add]
  apply sumInt_congr
  intro i _
  rw [addFPS_at, Int.add_mul]

theorem mulFPS_add_right (a b c : FPS) :
    EqFPS (mulFPS a (addFPS b c)) (addFPS (mulFPS a b) (mulFPS a c)) := by
  intro n
  rw [mulFPS_at, addFPS_at, mulFPS_at, mulFPS_at, ← sumInt_add]
  apply sumInt_congr
  intro i _
  rw [addFPS_at, Int.mul_add]

theorem mulFPS_sub_left (a b c : FPS) :
    EqFPS (mulFPS (subFPS a b) c) (subFPS (mulFPS a c) (mulFPS b c)) := by
  intro n
  rw [mulFPS_at, subFPS_at, mulFPS_at, mulFPS_at, ← sumInt_sub]
  apply sumInt_congr
  intro i _
  rw [subFPS_at, Int.sub_mul]

theorem mulFPS_sub_right (a b c : FPS) :
    EqFPS (mulFPS a (subFPS b c)) (subFPS (mulFPS a b) (mulFPS a c)) := by
  intro n
  rw [mulFPS_at, subFPS_at, mulFPS_at, mulFPS_at, ← sumInt_sub]
  apply sumInt_congr
  intro i _
  rw [subFPS_at, Int.mul_sub]

theorem mulFPS_scale_left (c : Int) (a b : FPS) :
    EqFPS (mulFPS (scaleFPS c a) b) (scaleFPS c (mulFPS a b)) := by
  intro n
  rw [mulFPS_at, scaleFPS_at, mulFPS_at, ← sumInt_mul_left]
  apply sumInt_congr
  intro i _
  rw [scaleFPS_at, Int.mul_assoc]

theorem mulFPS_scale_right (c : Int) (a b : FPS) :
    EqFPS (mulFPS a (scaleFPS c b)) (scaleFPS c (mulFPS a b)) :=
  eqFPS_trans (mulFPS_comm a (scaleFPS c b))
    (eqFPS_trans (mulFPS_scale_left c b a) (eqFPS_scale c (mulFPS_comm b a)))

theorem powFPS_add (a : FPS) (r s : Nat) :
    EqFPS (powFPS a (r + s)) (mulFPS (powFPS a r) (powFPS a s)) := by
  induction s with
  | zero =>
    exact eqFPS_symm (mulFPS_one_right (powFPS a r))
  | succ s ih =>
    change EqFPS (mulFPS (powFPS a (r + s)) a) (mulFPS (powFPS a r) (mulFPS (powFPS a s) a))
    exact eqFPS_trans (eqFPS_mul ih (eqFPS_refl a)) (mulFPS_assoc (powFPS a r) (powFPS a s) a)

theorem powFPS_mul (a : FPS) (r s : Nat) :
    EqFPS (powFPS a (r * s)) (powFPS (powFPS a r) s) := by
  induction s with
  | zero =>
    have h0 : r * 0 = 0 := Nat.mul_zero r
    rw [h0]
    exact eqFPS_refl oneFPS
  | succ s ih =>
    have hmul : r * (s + 1) = r * s + r := Nat.mul_succ r s
    rw [hmul]
    exact eqFPS_trans (powFPS_add a (r * s) r) (eqFPS_mul ih (eqFPS_refl (powFPS a r)))

theorem powFPS_mul_base (a b : FPS) (k : Nat) :
    EqFPS (powFPS (mulFPS a b) k) (mulFPS (powFPS a k) (powFPS b k)) := by
  induction k with
  | zero =>
    exact eqFPS_symm (mulFPS_one_left oneFPS)
  | succ k ih =>
    change EqFPS (mulFPS (powFPS (mulFPS a b) k) (mulFPS a b))
                 (mulFPS (mulFPS (powFPS a k) a) (mulFPS (powFPS b k) b))
    refine eqFPS_trans (eqFPS_mul ih (eqFPS_refl (mulFPS a b))) ?_
    refine eqFPS_trans (mulFPS_assoc (powFPS a k) (powFPS b k) (mulFPS a b)) ?_
    refine eqFPS_trans (eqFPS_mul (eqFPS_refl (powFPS a k))
      (eqFPS_trans (eqFPS_symm (mulFPS_assoc (powFPS b k) a b))
        (eqFPS_trans (eqFPS_mul (mulFPS_comm (powFPS b k) a) (eqFPS_refl b))
          (mulFPS_assoc a (powFPS b k) b)))) ?_
    exact eqFPS_symm (mulFPS_assoc (powFPS a k) a (mulFPS (powFPS b k) b))

theorem mulFPS_mono_left (k : Nat) (c : Int) (a : FPS) (n : Nat) :
    mulFPS (monoFPS k c) a n = if k ≤ n then c * a (n - k) else 0 := by
  rw [mulFPS_at]
  have hEq :
      sumInt (n + 1) (fun i => monoFPS k c i * a (n - i)) =
      sumInt (n + 1) (fun i => if i == k then c * a (n - i) else 0) := by
    apply sumInt_congr
    intro i _
    rw [monoFPS_at]
    cases (i == k)
    · exact Int.zero_mul _
    · rfl
  rw [hEq]
  by_cases hkn : k ≤ n
  · rw [sumInt_delta (n + 1) k (fun i => c * a (n - i)) (by omega), ite_pos hkn]
  · rw [sumInt_delta_out (n + 1) k (fun i => c * a (n - i)) (by omega), ite_neg hkn]

theorem powFPS_mono (k : Nat) (c : Int) (e : Nat) :
    EqFPS (powFPS (monoFPS k c) e) (monoFPS (k * e) (c ^ e)) := by
  induction e with
  | zero =>
    intro n
    have h0 : k * 0 = 0 := Nat.mul_zero k
    rw [h0, powFPS_zero_at, oneFPS_at, monoFPS_at, Int.pow_zero]
  | succ e ih =>
    intro n
    rw [powFPS_succ_at, mulFPS_comm, mulFPS_mono_left]
    rw [monoFPS_at]
    by_cases hkn : k ≤ n
    · rw [ite_pos hkn, ih, monoFPS_at]
      by_cases hmatch : n - k = k * e
      · have hbeq1 : (n - k == k * e) = true := nat_beq_true hmatch
        have hEqn : n = k * (e + 1) := by rw [Nat.mul_succ]; omega
        have hbeq2 : (n == k * (e + 1)) = true := nat_beq_true hEqn
        rw [hbeq1, hbeq2]
        change c * c ^ e = c ^ (e + 1)
        rw [Int.pow_succ, Int.mul_comm]
      · have hbeq1 : (n - k == k * e) = false := nat_beq_false hmatch
        have hNeq : n ≠ k * (e + 1) := by rw [Nat.mul_succ]; omega
        have hbeq2 : (n == k * (e + 1)) = false := nat_beq_false hNeq
        rw [hbeq1, hbeq2]
        exact Int.mul_zero c
    · rw [ite_neg hkn]
      have hNeq : n ≠ k * (e + 1) := by rw [Nat.mul_succ]; omega
      have hbeq2 : (n == k * (e + 1)) = false := nat_beq_false hNeq
      rw [hbeq2]
      rfl

/-! ## 4. Congruence Modulo `m` and Unit Cancellation -/

theorem modEqFPS_refl (m : Int) (a : FPS) : ModEqFPS m a a := fun _ => rfl
theorem modEqFPS_symm {m : Int} {a b : FPS} (h : ModEqFPS m a b) : ModEqFPS m b a :=
  fun n => (h n).symm
theorem modEqFPS_trans {m : Int} {a b c : FPS} (h1 : ModEqFPS m a b) (h2 : ModEqFPS m b c) :
    ModEqFPS m a c := fun n => (h1 n).trans (h2 n)

theorem modEqFPS_of_eqFPS (m : Int) {a b : FPS} (h : EqFPS a b) : ModEqFPS m a b :=
  fun n => by rw [h n]

theorem modEqFPS_add {m : Int} {a1 a2 b1 b2 : FPS}
    (ha : ModEqFPS m a1 a2) (hb : ModEqFPS m b1 b2) :
    ModEqFPS m (addFPS a1 b1) (addFPS a2 b2) := fun n => by
  rw [addFPS_at, addFPS_at, Int.add_emod, ha n, hb n, ← Int.add_emod]

theorem modEqFPS_sub {m : Int} {a1 a2 b1 b2 : FPS}
    (ha : ModEqFPS m a1 a2) (hb : ModEqFPS m b1 b2) :
    ModEqFPS m (subFPS a1 b1) (subFPS a2 b2) := fun n => by
  rw [subFPS_at, subFPS_at, Int.sub_emod, ha n, hb n, ← Int.sub_emod]

theorem modEqFPS_scale {m : Int} (c : Int) {a b : FPS} (h : ModEqFPS m a b) :
    ModEqFPS m (scaleFPS c a) (scaleFPS c b) := fun n => by
  rw [scaleFPS_at, scaleFPS_at, Int.mul_emod, h n, ← Int.mul_emod]

theorem modEqFPS_mul {m : Int} {a1 a2 b1 b2 : FPS}
    (ha : ModEqFPS m a1 a2) (hb : ModEqFPS m b1 b2) :
    ModEqFPS m (mulFPS a1 b1) (mulFPS a2 b2) := fun n => by
  rw [mulFPS_at, mulFPS_at]
  apply sumInt_emod_congr
  intro i _
  rw [Int.mul_emod, ha i, hb (n - i), ← Int.mul_emod]

theorem modEqFPS_pow {m : Int} {a b : FPS} (h : ModEqFPS m a b) (k : Nat) :
    ModEqFPS m (powFPS a k) (powFPS b k) := by
  induction k with
  | zero => exact modEqFPS_refl m oneFPS
  | succ k ih => exact modEqFPS_mul ih h

theorem modEqFPS_stretch {m : Int} (p : Nat) {a b : FPS} (h : ModEqFPS m a b) :
    ModEqFPS m (stretchFPS p a) (stretchFPS p b) := fun n => by
  rw [stretchFPS_at, stretchFPS_at]
  cases (p == 0)
  · cases (n % p == 0)
    · rfl
    · exact h (n / p)
  · rfl

theorem modEqFPS_deriv {m : Int} {a b : FPS} (h : ModEqFPS m a b) :
    ModEqFPS m (derivFPS a) (derivFPS b) := fun n => by
  rw [derivFPS_at, derivFPS_at, Int.mul_emod, h (n + 1), ← Int.mul_emod]

theorem modEqFPS_iff_sub_zero {m : Int} (_hm : 0 < m) (a b : FPS) :
    ModEqFPS m a b ↔ ModEqFPS m (subFPS a b) zeroFPS := by
  constructor
  · intro h n
    rw [subFPS_at, zeroFPS_at, Int.sub_emod, h n, Int.sub_self, Int.zero_emod]
  · intro h n
    have h0 : (a n - b n) % m = 0 := by
      have hn := h n
      rw [subFPS_at, zeroFPS_at, Int.zero_emod] at hn
      exact hn
    have h1 := Int.mul_ediv_add_emod (a n - b n) m
    have h2 : a n = b n + m * ((a n - b n) / m) := by omega
    rw [h2, Int.add_mul_emod_self_left]

/-- Strong induction helper on `Nat` (Pure-Init, zero Classical.choice). -/
theorem nat_strong_ind {P : Nat → Prop} (hstep : ∀ n, (∀ i, i < n → P i) → P n) :
    ∀ n, P n := by
  have hall : ∀ k, ∀ i, i < k → P i := by
    intro k
    induction k with
    | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
    | succ k ih =>
      intro i hi
      by_cases hilt : i < k
      · exact ih i hilt
      · have hik : i = k := by omega
        subst hik
        exact hstep i ih
  intro n
  exact hall (n + 1) n (by omega)

/-- Unit cancellation in `(Z/mZ)[[q]]`: if `u 0 % m = 1 % m` and `u * a ≡ u * b (mod m)`,
    then `a ≡ b (mod m)`. -/
theorem modEqFPS_cancel_unit (m : Int) (_hm : 0 < m) (u a b : FPS)
    (hu : u 0 % m = 1 % m)
    (h : ModEqFPS m (mulFPS u a) (mulFPS u b)) : ModEqFPS m a b := by
  apply nat_strong_ind
  intro n ih
  have hn : mulFPS u a n % m = mulFPS u b n % m := h n
  rw [mulFPS_at, mulFPS_at, sumInt_shift_one, sumInt_shift_one] at hn
  have hsub0 : n - 0 = n := by omega
  rw [hsub0] at hn
  have htail :
      sumInt n (fun i => u (i + 1) * a (n - (i + 1))) % m =
      sumInt n (fun i => u (i + 1) * b (n - (i + 1))) % m := by
    apply sumInt_emod_congr
    intro i hi
    rw [Int.mul_emod, ih (n - (i + 1)) (by omega), ← Int.mul_emod]
  have hhead : (u 0 * a n) % m = (u 0 * b n) % m := by
    have hdiff : ((u 0 * a n + sumInt n (fun i => u (i + 1) * a (n - (i + 1)))) -
                  (u 0 * b n + sumInt n (fun i => u (i + 1) * b (n - (i + 1))))) % m = 0 := by
      rw [Int.sub_emod, hn, Int.sub_self, Int.zero_emod]
    have htdiff : (sumInt n (fun i => u (i + 1) * a (n - (i + 1))) -
                   sumInt n (fun i => u (i + 1) * b (n - (i + 1)))) % m = 0 := by
      rw [Int.sub_emod, htail, Int.sub_self, Int.zero_emod]
    have hsplit : (u 0 * a n - u 0 * b n) % m = 0 := by
      have hrearr :
          u 0 * a n - u 0 * b n =
          ((u 0 * a n + sumInt n (fun i => u (i + 1) * a (n - (i + 1)))) -
           (u 0 * b n + sumInt n (fun i => u (i + 1) * b (n - (i + 1))))) -
          (sumInt n (fun i => u (i + 1) * a (n - (i + 1))) -
           sumInt n (fun i => u (i + 1) * b (n - (i + 1)))) := by omega
      rw [hrearr, Int.sub_emod, hdiff, htdiff, Int.sub_self, Int.zero_emod]
    have hq := Int.mul_ediv_add_emod (u 0 * a n - u 0 * b n) m
    have heq : u 0 * a n = u 0 * b n + m * ((u 0 * a n - u 0 * b n) / m) := by omega
    rw [heq, Int.add_mul_emod_self_left]
  calc a n % m
      = (1 * a n) % m := by rw [Int.one_mul]
    _ = ((1 % m) * (a n % m)) % m := by rw [Int.mul_emod]
    _ = ((u 0 % m) * (a n % m)) % m := by rw [hu]
    _ = (u 0 * a n) % m := by rw [← Int.mul_emod]
    _ = (u 0 * b n) % m := hhead
    _ = ((u 0 % m) * (b n % m)) % m := by rw [Int.mul_emod]
    _ = ((1 % m) * (b n % m)) % m := by rw [hu]
    _ = (1 * b n) % m := by rw [← Int.mul_emod]
    _ = b n % m := by rw [Int.one_mul]

/-- If `a ≡ b (mod p)` and `c ≡ d (mod p)`, then `(a - b) * (c - d) ≡ 0 (mod p * p)`. -/
theorem modEqFPS_mul_of_div_p (p : Int) (a b c d : FPS)
    (h1 : ModEqFPS p a b) (h2 : ModEqFPS p c d) :
    ModEqFPS (p * p) (mulFPS (subFPS a b) (subFPS c d)) zeroFPS := by
  intro n
  rw [mulFPS_at, zeroFPS_at, Int.zero_emod]
  have hterm : ∀ i, i < n + 1 → (subFPS a b i * subFPS c d (n - i)) % (p * p) = 0 := by
    intro i _
    rw [subFPS_at, subFPS_at]
    have hp1 : (a i - b i) % p = 0 := by
      rw [Int.sub_emod, h1 i, Int.sub_self, Int.zero_emod]
    have hp2 : (c (n - i) - d (n - i)) % p = 0 := by
      rw [Int.sub_emod, h2 (n - i), Int.sub_self, Int.zero_emod]
    have hq1 := Int.mul_ediv_add_emod (a i - b i) p
    have hq2 := Int.mul_ediv_add_emod (c (n - i) - d (n - i)) p
    let q1 := (a i - b i) / p
    let q2 := (c (n - i) - d (n - i)) / p
    have he1 : a i - b i = p * q1 := by change a i - b i = p * ((a i - b i) / p); omega
    have he2 : c (n - i) - d (n - i) = p * q2 := by
      change c (n - i) - d (n - i) = p * ((c (n - i) - d (n - i)) / p); omega
    have hprod : (a i - b i) * (c (n - i) - d (n - i)) = (p * p) * (q1 * q2) := by
      calc (a i - b i) * (c (n - i) - d (n - i))
          = (p * q1) * (p * q2) := by rw [he1, he2]
        _ = p * (q1 * (p * q2)) := Int.mul_assoc _ _ _
        _ = p * (p * (q1 * q2)) := by rw [Int.mul_left_comm q1 p q2]
        _ = (p * p) * (q1 * q2) := (Int.mul_assoc p p _).symm
    rw [hprod, Int.mul_emod_right]
  have hz : sumInt (n + 1) (fun i => subFPS a b i * subFPS c d (n - i)) % (p * p) =
            sumInt (n + 1) (fun _ => (0 : Int)) % (p * p) := by
    apply sumInt_emod_congr
    intro i hi
    rw [hterm i hi, Int.zero_emod]
  rw [hz, sumInt_zero, Int.zero_emod]

/-- If `a ≡ 0 (mod p)` and `b ≡ c (mod p)`, then `a * b ≡ a * c (mod p * p)`. -/
theorem modEqFPS_mul_mod_p2_of_div_p (p : Int) (hp : 0 < p) (a b c : FPS)
    (ha : ModEqFPS p a zeroFPS) (hbc : ModEqFPS p b c) :
    ModEqFPS (p * p) (mulFPS a b) (mulFPS a c) := by
  have hp2 : 0 < p * p := Int.mul_pos hp hp
  rw [modEqFPS_iff_sub_zero hp2]
  have hsub : EqFPS (subFPS (mulFPS a b) (mulFPS a c)) (mulFPS (subFPS a zeroFPS) (subFPS b c)) := by
    intro n
    have h1 := mulFPS_sub_right a b c n
    have h2 : EqFPS (subFPS a zeroFPS) a := fun k => by rw [subFPS_at, zeroFPS_at]; omega
    have h3 := eqFPS_mul h2 (eqFPS_refl (subFPS b c)) n
    rw [← h1, h3]
  exact modEqFPS_trans (modEqFPS_of_eqFPS (p * p) hsub) (modEqFPS_mul_of_div_p p a zeroFPS b c ha hbc)

/-- Multiplying both sides of a mod-`p` congruence by `p` yields a mod-`p^2` congruence. -/
theorem modEqFPS_scale_p_lift (p : Int) (hp : 0 < p) {a b : FPS} (h : ModEqFPS p a b) :
    ModEqFPS (p * p) (scaleFPS p a) (scaleFPS p b) := by
  have hp2 : 0 < p * p := Int.mul_pos hp hp
  rw [modEqFPS_iff_sub_zero hp2]
  intro n
  rw [subFPS_at, scaleFPS_at, scaleFPS_at, zeroFPS_at, Int.zero_emod]
  have hdiff : (a n - b n) % p = 0 := by
    rw [Int.sub_emod, h n, Int.sub_self, Int.zero_emod]
  have hq := Int.mul_ediv_add_emod (a n - b n) p
  let q := (a n - b n) / p
  have he : a n - b n = p * q := by change a n - b n = p * ((a n - b n) / p); omega
  have hfac : p * a n - p * b n = (p * p) * q := by
    rw [← Int.mul_sub, he, Int.mul_assoc]
  rw [hfac, Int.mul_emod_right]

/-! ## 5. Substitution (`composeFPS`), Valuation, and Injectivity (`Lemma 1(3)`) -/

/-- If `X 0 = 0`, then `(X^k)_n = 0` for all `n < k`. -/
theorem powFPS_vanish_of_lt (X : FPS) (hX0 : X 0 = 0) :
    ∀ k n : Nat, n < k → powFPS X k n = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [powFPS_succ_at, mulFPS_at]
    rw [sumInt_congr (n + 1) _ (fun _ => 0)]
    · exact sumInt_zero (n + 1)
    · intro i _
      by_cases hik : i < k
      · rw [ih i hik, Int.zero_mul]
      · have hin : n - i = 0 := by omega
        rw [hin, hX0, Int.mul_zero]

/-- If `X 0 = 0`, then the diagonal coefficient `(X^k)_k = (X 1)^k`. -/
theorem powFPS_diag (X : FPS) (hX0 : X 0 = 0) :
    ∀ k : Nat, powFPS X k k = (X 1) ^ k := by
  intro k
  induction k with
  | zero =>
    rw [powFPS_zero_at, oneFPS_at, Int.pow_zero]
    rfl
  | succ k ih =>
    rw [powFPS_succ_at, mulFPS_at, sumInt_succ]
    have htop : k + 1 - (k + 1) = 0 := by omega
    rw [htop, hX0, Int.mul_zero, Int.add_zero, sumInt_succ]
    have hrest : sumInt k (fun i => powFPS X k i * X (k + 1 - i)) = 0 := by
      rw [sumInt_congr k _ (fun _ => 0)]
      · exact sumInt_zero k
      · intro i hi
        rw [powFPS_vanish_of_lt X hX0 k i hi, Int.zero_mul]
    rw [hrest, Int.zero_add]
    have h1 : k + 1 - k = 1 := by omega
    rw [h1, ih, Int.pow_succ]

/-- Extended sum lemma for `composeFPS` when `X 0 = 0`: summing up to any `M ≥ n` gives the same value. -/
theorem composeFPS_sum_extend (A X : FPS) (hX0 : X 0 = 0) (n M : Nat) (hM : n ≤ M) :
    sumInt (M + 1) (fun k => A k * powFPS X k n) = composeFPS A X n := by
  induction M with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    rfl
  | succ m ih =>
    by_cases hnm : n ≤ m
    · rw [sumInt_succ, ih hnm, powFPS_vanish_of_lt X hX0 (m + 1) n (by omega),
          Int.mul_zero, Int.add_zero]
    · have hEq : n = m + 1 := by omega
      subst hEq
      rfl

/-- Substitution injectivity (`Lemma 1(3)`): if `X ∈ q + q^2 Z[[q]]` (i.e. `X 0 = 0` and `X 1 = 1`),
    then `A(X(q)) ≡ B(X(q)) (mod m)` implies `A ≡ B (mod m)`. -/
theorem composeFPS_mod_injective (m : Int) (_hm : 0 < m) (X A B : FPS)
    (hX0 : X 0 = 0) (hX1 : X 1 = 1)
    (h : ModEqFPS m (composeFPS A X) (composeFPS B X)) : ModEqFPS m A B := by
  apply nat_strong_ind
  intro n ih
  have hn : composeFPS A X n % m = composeFPS B X n % m := h n
  rw [composeFPS_at, composeFPS_at, sumInt_succ, sumInt_succ] at hn
  have hdiag : powFPS X n n = 1 := by
    rw [powFPS_diag X hX0 n, hX1]
    exact Int.one_pow
  rw [hdiag, Int.mul_one, Int.mul_one] at hn
  have hpref :
      sumInt n (fun k => A k * powFPS X k n) % m =
      sumInt n (fun k => B k * powFPS X k n) % m := by
    apply sumInt_emod_congr
    intro k hk
    rw [Int.mul_emod, ih k hk, ← Int.mul_emod]
  have hdiff :
      ((sumInt n (fun k => A k * powFPS X k n) + A n) -
       (sumInt n (fun k => B k * powFPS X k n) + B n)) % m = 0 := by
    rw [Int.sub_emod, hn, Int.sub_self, Int.zero_emod]
  have hpdiff :
      (sumInt n (fun k => A k * powFPS X k n) -
       sumInt n (fun k => B k * powFPS X k n)) % m = 0 := by
    rw [Int.sub_emod, hpref, Int.sub_self, Int.zero_emod]
  have hAB : (A n - B n) % m = 0 := by
    have hr :
        A n - B n =
        ((sumInt n (fun k => A k * powFPS X k n) + A n) -
         (sumInt n (fun k => B k * powFPS X k n) + B n)) -
        (sumInt n (fun k => A k * powFPS X k n) -
         sumInt n (fun k => B k * powFPS X k n)) := by omega
    rw [hr, Int.sub_emod, hdiff, hpdiff, Int.sub_self, Int.zero_emod]
  have hq := Int.mul_ediv_add_emod (A n - B n) m
  have heq : A n = B n + m * ((A n - B n) / m) := by omega
  rw [heq, Int.add_mul_emod_self_left]

theorem modEqFPS_compose_left {m : Int} {A B : FPS} (X : FPS) (h : ModEqFPS m A B) :
    ModEqFPS m (composeFPS A X) (composeFPS B X) := fun n => by
  rw [composeFPS_at, composeFPS_at]
  apply sumInt_emod_congr
  intro k _
  rw [Int.mul_emod, h k, ← Int.mul_emod]

theorem modEqFPS_compose_right {m : Int} (A : FPS) {X Y : FPS} (h : ModEqFPS m X Y) :
    ModEqFPS m (composeFPS A X) (composeFPS A Y) := fun n => by
  rw [composeFPS_at, composeFPS_at]
  apply sumInt_emod_congr
  intro k _
  rw [Int.mul_emod, modEqFPS_pow h k n, ← Int.mul_emod]

theorem composeFPS_add (A B X : FPS) :
    EqFPS (composeFPS (addFPS A B) X) (addFPS (composeFPS A X) (composeFPS B X)) := fun n => by
  rw [composeFPS_at, addFPS_at, composeFPS_at, composeFPS_at, ← sumInt_add]
  apply sumInt_congr
  intro k _
  rw [addFPS_at, Int.add_mul]

theorem composeFPS_sub (A B X : FPS) :
    EqFPS (composeFPS (subFPS A B) X) (subFPS (composeFPS A X) (composeFPS B X)) := fun n => by
  rw [composeFPS_at, subFPS_at, composeFPS_at, composeFPS_at, ← sumInt_sub]
  apply sumInt_congr
  intro k _
  rw [subFPS_at, Int.sub_mul]

theorem composeFPS_scale (c : Int) (A X : FPS) :
    EqFPS (composeFPS (scaleFPS c A) X) (scaleFPS c (composeFPS A X)) := fun n => by
  rw [composeFPS_at, scaleFPS_at, composeFPS_at, ← sumInt_mul_left]
  apply sumInt_congr
  intro k _
  rw [scaleFPS_at, Int.mul_assoc]

theorem composeFPS_one (X : FPS) : EqFPS (composeFPS oneFPS X) oneFPS := fun n => by
  rw [composeFPS_at]
  have hEq :
      sumInt (n + 1) (fun k => oneFPS k * powFPS X k n) =
      sumInt (n + 1) (fun k => if k == 0 then 1 * powFPS X k n else 0) := by
    apply sumInt_congr
    intro k _
    rw [oneFPS_at]
    cases (k == 0)
    · exact Int.zero_mul _
    · rfl
  rw [hEq, sumInt_delta (n + 1) 0 (fun k => 1 * powFPS X k n) (by omega), Int.one_mul]
  rfl

theorem composeFPS_mono (k : Nat) (c : Int) (X : FPS) (hX0 : X 0 = 0) :
    EqFPS (composeFPS (monoFPS k c) X) (scaleFPS c (powFPS X k)) := fun n => by
  rw [composeFPS_at, scaleFPS_at]
  have hEq :
      sumInt (n + 1) (fun i => monoFPS k c i * powFPS X i n) =
      sumInt (n + 1) (fun i => if i == k then c * powFPS X i n else 0) := by
    apply sumInt_congr
    intro i _
    rw [monoFPS_at]
    cases (i == k)
    · exact Int.zero_mul _
    · rfl
  rw [hEq]
  by_cases hkn : k ≤ n
  · exact sumInt_delta (n + 1) k (fun i => c * powFPS X i n) (by omega)
  · rw [sumInt_delta_out (n + 1) k (fun i => c * powFPS X i n) (by omega),
        powFPS_vanish_of_lt X hX0 k n (by omega), Int.mul_zero]

theorem composeFPS_var (X : FPS) (hX0 : X 0 = 0) :
    EqFPS (composeFPS varFPS X) X := by
  intro n
  unfold varFPS
  rw [composeFPS_mono 1 1 X hX0 n, scaleFPS_at, Int.one_mul, powFPS_succ_at]
  exact mulFPS_one_left X n

/-- Substitution is multiplicative for `X 0 = 0`: `(A * B)(X) = A(X) * B(X)`. -/
theorem composeFPS_mul (A B X : FPS) (hX0 : X 0 = 0) :
    EqFPS (composeFPS (mulFPS A B) X) (mulFPS (composeFPS A X) (composeFPS B X)) := by
  intro n
  have hlhs :
      composeFPS (mulFPS A B) X n =
      sumInt (n + 1) (fun k => sumInt (k + 1) (fun r => A r * B (k - r) * powFPS X k n)) := by
    rw [composeFPS_at]
    apply sumInt_congr
    intro k _
    rw [mulFPS_at, ← sumInt_mul_right]
  rw [hlhs, sumInt_triangle_swap]
  have hrhs1 :
      mulFPS (composeFPS A X) (composeFPS B X) n =
      sumInt (n + 1) (fun j =>
        sumInt (n + 1) (fun r => A r * powFPS X r j) *
        sumInt (n + 1) (fun s => B s * powFPS X s (n - j))) := by
    rw [mulFPS_at]
    apply sumInt_congr
    intro j hj
    rw [composeFPS_sum_extend A X hX0 j n (by omega),
        composeFPS_sum_extend B X hX0 (n - j) n (by omega)]
  have hsum_swap : ∀ (m1 m2 : Nat) (F : Nat → Nat → Int),
      sumInt m1 (fun i => sumInt m2 (fun j => F i j)) =
      sumInt m2 (fun j => sumInt m1 (fun i => F i j)) := by
    intro m1 m2 F
    induction m1 with
    | zero =>
      rw [sumInt_base]
      exact (sumInt_zero m2).symm
    | succ k ih =>
      rw [sumInt_succ, ih, ← sumInt_add]
      rfl
  have hrhs2 :
      sumInt (n + 1) (fun j =>
        sumInt (n + 1) (fun r => A r * powFPS X r j) *
        sumInt (n + 1) (fun s => B s * powFPS X s (n - j))) =
      sumInt (n + 1) (fun r =>
        sumInt (n + 1) (fun s => A r * B s * powFPS X (r + s) n)) := by
    have step1 :
        sumInt (n + 1) (fun j =>
          sumInt (n + 1) (fun r => A r * powFPS X r j) *
          sumInt (n + 1) (fun s => B s * powFPS X s (n - j))) =
        sumInt (n + 1) (fun j =>
          sumInt (n + 1) (fun r =>
            sumInt (n + 1) (fun s => (A r * B s) * (powFPS X r j * powFPS X s (n - j))))) := by
      apply sumInt_congr
      intro j _
      rw [← sumInt_mul_right]
      apply sumInt_congr
      intro r _
      rw [← sumInt_mul_left]
      apply sumInt_congr
      intro s _
      calc (A r * powFPS X r j) * (B s * powFPS X s (n - j))
          = A r * (powFPS X r j * (B s * powFPS X s (n - j))) := Int.mul_assoc _ _ _
        _ = A r * (B s * (powFPS X r j * powFPS X s (n - j))) := by
              rw [Int.mul_left_comm (powFPS X r j) (B s)]
        _ = (A r * B s) * (powFPS X r j * powFPS X s (n - j)) := (Int.mul_assoc _ _ _).symm
    rw [step1, hsum_swap (n + 1) (n + 1)]
    apply sumInt_congr
    intro r _
    rw [hsum_swap (n + 1) (n + 1)]
    apply sumInt_congr
    intro s _
    rw [sumInt_mul_left]
    have hpow := powFPS_add X r s n
    rw [mulFPS_at] at hpow
    rw [hpow]
  rw [hrhs1, hrhs2]
  apply sumInt_congr
  intro r hr
  have hdrop :
      ∀ M : Nat, n - r ≤ M →
        sumInt (M + 1) (fun s => A r * B s * powFPS X (r + s) n) =
        sumInt (n + 1 - r) (fun s => A r * B s * powFPS X (r + s) n) := by
    intro M hM
    induction M with
    | zero =>
      have hlen : n + 1 - r = 1 := by omega
      rw [hlen]
    | succ m ih =>
      by_cases hm : n - r ≤ m
      · rw [sumInt_succ, ih hm, powFPS_vanish_of_lt X hX0 (r + (m + 1)) n (by omega),
            Int.mul_zero, Int.add_zero]
      · have hlen : n + 1 - r = m + 2 := by omega
        rw [hlen]
  have hlhs_inner :
      sumInt (n + 1 - r) (fun t => A r * B (r + t - r) * powFPS X (r + t) n) =
      sumInt (n + 1 - r) (fun s => A r * B s * powFPS X (r + s) n) := by
    apply sumInt_congr
    intro t _
    have hsub : r + t - r = t := by omega
    rw [hsub]
  rw [hlhs_inner, ← hdrop n (by omega)]

/-- `A(X^p) = (V_p A)(X)` whenever `p > 0` and `X 0 = 0`. -/
theorem composeFPS_stretch_eq_pow (p : Nat) (hp : 0 < p) (A X : FPS) (hX0 : X 0 = 0) :
    EqFPS (composeFPS (stretchFPS p A) X) (composeFPS A (powFPS X p)) := by
  intro n
  rw [composeFPS_at, composeFPS_at]
  have hp0 : (p == 0) = false := nat_beq_false (by omega)
  have hmain : ∀ M : Nat,
      sumInt (M + 1) (fun k => stretchFPS p A k * powFPS X k n) =
      sumInt (M / p + 1) (fun j => A j * powFPS (powFPS X p) j n) := by
    intro M
    induction M with
    | zero =>
      have hz : 0 / p = 0 := Nat.zero_div p
      rw [hz, sumInt_succ, sumInt_base, sumInt_succ, sumInt_base, stretchFPS_at]
      have h0mod : (0 % p == 0) = true := by rw [Nat.zero_mod]; rfl
      rw [hp0, h0mod, hz]
      rfl
    | succ m ih =>
      rw [sumInt_succ, ih]
      by_cases hdiv : (m + 1) % p = 0
      · have hq : (m + 1) / p = m / p + 1 := nat_succ_div_of_mod_zero m p hp hdiv
        rw [hq]
        have hst : stretchFPS p A (m + 1) = A (m / p + 1) := by
          rw [stretchFPS_at]
          have hbeq : ((m + 1) % p == 0) = true := nat_beq_true hdiv
          rw [hp0, hbeq, hq, if_false_eq, if_true_eq]
        have hmul : p * (m / p + 1) = m + 1 := by
          have h1 := Nat.div_add_mod (m + 1) p
          rw [hq, hdiv] at h1
          omega
        have hpow : powFPS (powFPS X p) (m / p + 1) n = powFPS X (m + 1) n := by
          rw [← powFPS_mul X p (m / p + 1) n, hmul]
        rw [hst, ← hpow]
        rfl
      · have hq : (m + 1) / p = m / p := nat_succ_div_of_mod_ne_zero m p hp hdiv
        rw [hq]
        have hst : stretchFPS p A (m + 1) = 0 := by
          rw [stretchFPS_at]
          have hbeq : ((m + 1) % p == 0) = false := nat_beq_false hdiv
          rw [hp0, hbeq, if_false_eq, if_false_eq]
        rw [hst, Int.zero_mul, Int.add_zero]
  rw [hmain n]
  have hle : n / p ≤ n := Nat.div_le_self n p
  have hext : ∀ M : Nat, n / p ≤ M →
      sumInt (M + 1) (fun j => A j * powFPS (powFPS X p) j n) =
      sumInt (n / p + 1) (fun j => A j * powFPS (powFPS X p) j n) := by
    intro M hM
    induction M with
    | zero =>
      have h0 : n / p = 0 := Nat.eq_zero_of_le_zero hM
      rw [h0]
    | succ m ih =>
      by_cases hm : n / p ≤ m
      · rw [sumInt_succ, ih hm]
        have hgt : n < p * (m + 1) := by
          have hdm := Nat.div_add_mod n p
          have hlt := Nat.mod_lt n hp
          have hle1 : n / p + 1 ≤ m + 1 := by omega
          have hmul : p * (n / p + 1) ≤ p * (m + 1) := Nat.mul_le_mul_left p hle1
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        rw [← powFPS_mul X p (m + 1) n, powFPS_vanish_of_lt X hX0 (p * (m + 1)) n hgt,
            Int.mul_zero, Int.add_zero]
      · have heq : n / p = m + 1 := by omega
        rw [heq]
  exact (hext n hle).symm

/-! ## 6. `V_p` Stretching Homomorphism Laws -/

theorem stretchFPS_add (p : Nat) (a b : FPS) :
    EqFPS (stretchFPS p (addFPS a b)) (addFPS (stretchFPS p a) (stretchFPS p b)) := fun n => by
  rw [addFPS_at, stretchFPS_at, stretchFPS_at, stretchFPS_at]
  cases (p == 0)
  · cases (n % p == 0)
    · rfl
    · rfl
  · rfl

theorem stretchFPS_sub (p : Nat) (a b : FPS) :
    EqFPS (stretchFPS p (subFPS a b)) (subFPS (stretchFPS p a) (stretchFPS p b)) := fun n => by
  rw [subFPS_at, stretchFPS_at, stretchFPS_at, stretchFPS_at]
  cases (p == 0)
  · cases (n % p == 0)
    · rfl
    · rfl
  · rfl

theorem stretchFPS_one (p : Nat) (hp : 0 < p) :
    EqFPS (stretchFPS p oneFPS) oneFPS := fun n => by
  rw [stretchFPS_at]
  have hp0 : (p == 0) = false := nat_beq_false (by omega)
  rw [hp0, if_false_eq]
  by_cases hn0 : n = 0
  · subst hn0
    have hmod : (0 % p == 0) = true := by rw [Nat.zero_mod]; rfl
    have hdiv : 0 / p = 0 := Nat.zero_div p
    rw [hmod, hdiv]
    rfl
  · rw [oneFPS_at, oneFPS_at]
    have hbeq0 : (n == 0) = false := nat_beq_false hn0
    rw [hbeq0, if_false_eq]
    by_cases hmod : n % p = 0
    · have hbm : (n % p == 0) = true := nat_beq_true hmod
      have hdivne : n / p ≠ 0 := by
        intro hc
        have hdm := Nat.div_add_mod n p
        rw [hc, hmod, Nat.mul_zero] at hdm
        omega
      have hbd : (n / p == 0) = false := nat_beq_false hdivne
      rw [hbm, if_true_eq, hbd, if_false_eq]
    · have hbm : (n % p == 0) = false := nat_beq_false hmod
      rw [hbm, if_false_eq]

theorem stretchFPS_mul (p : Nat) (hp : 0 < p) (a b : FPS) :
    EqFPS (stretchFPS p (mulFPS a b)) (mulFPS (stretchFPS p a) (stretchFPS p b)) := by
  intro n
  have hp0 : (p == 0) = false := nat_beq_false (by omega)
  by_cases hdiv : n % p = 0
  · have hbm : (n % p == 0) = true := nat_beq_true hdiv
    have hnq : n = p * (n / p) := by
      have hdm := Nat.div_add_mod n p
      omega
    rw [stretchFPS_at, hp0, hbm, if_false_eq, if_true_eq]
    have hmain : ∀ M : Nat,
        sumInt (M + 1) (fun i => stretchFPS p a i * stretchFPS p b (n - i)) =
        sumInt (M / p + 1) (fun j => a j * b (n / p - j)) := by
      intro M
      induction M with
      | zero =>
        have hz : 0 / p = 0 := Nat.zero_div p
        rw [hz, sumInt_succ, sumInt_base, sumInt_succ, sumInt_base, stretchFPS_at, stretchFPS_at]
        have h0m : (0 % p == 0) = true := by rw [Nat.zero_mod]; rfl
        have hsub0 : n - 0 = n := Nat.sub_zero n
        have hsub0' : n / p - 0 = n / p := Nat.sub_zero (n / p)
        rw [hp0, h0m, hz, hsub0, hbm, hsub0', if_false_eq, if_true_eq, if_false_eq, if_true_eq]
      | succ m ih =>
        rw [sumInt_succ, ih]
        by_cases hmdiv : (m + 1) % p = 0
        · have hq : (m + 1) / p = m / p + 1 := nat_succ_div_of_mod_zero m p hp hmdiv
          rw [hq]
          have hst1 : stretchFPS p a (m + 1) = a (m / p + 1) := by
            rw [stretchFPS_at]
            have hbm1 : ((m + 1) % p == 0) = true := nat_beq_true hmdiv
            rw [hp0, hbm1, hq, if_false_eq, if_true_eq]
          have hm1 : m + 1 = p * (m / p + 1) := by
            have h1 := Nat.div_add_mod (m + 1) p
            rw [hq, hmdiv] at h1
            omega
          by_cases hle : m + 1 ≤ n
          · have hsubmul : n - (m + 1) = p * (n / p - (m / p + 1)) := by
              have hsub1 : p * (n / p) - p * (m / p + 1) = p * (n / p - (m / p + 1)) :=
                (Nat.mul_sub p (n / p) (m / p + 1)).symm
              omega
            have hst2 : stretchFPS p b (n - (m + 1)) = b (n / p - (m / p + 1)) := by
              rw [stretchFPS_at, hsubmul]
              have hmod0 : (p * (n / p - (m / p + 1))) % p = 0 := Nat.mul_mod_right p _
              have hbm2 : ((p * (n / p - (m / p + 1))) % p == 0) = true := nat_beq_true hmod0
              have hdiv2 : (p * (n / p - (m / p + 1))) / p = n / p - (m / p + 1) :=
                Nat.mul_div_cancel_left _ hp
              rw [hp0, hbm2, hdiv2, if_false_eq, if_true_eq]
            rw [hst1, hst2]
            rfl
          · have hsub0 : n - (m + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
            have hsub0' : n / p - (m / p + 1) = 0 := by
              have hlt : n / p < m / p + 1 := by
                by_cases hge : m / p + 1 ≤ n / p
                · have hmul := Nat.mul_le_mul_left p hge
                  omega
                · omega
              omega
            have hst2 : stretchFPS p b 0 = b 0 := by
              rw [stretchFPS_at]
              have h0m : (0 % p == 0) = true := by rw [Nat.zero_mod]; rfl
              have hz : 0 / p = 0 := Nat.zero_div p
              rw [hp0, h0m, hz, if_false_eq, if_true_eq]
            rw [hsub0, hst1, hst2]
            have hgoal :
                sumInt (m / p + 1 + 1) (fun j => a j * b (n / p - j)) =
                sumInt (m / p + 1) (fun j => a j * b (n / p - j)) + a (m / p + 1) * b (n / p - (m / p + 1)) := rfl
            rw [hgoal, hsub0']
        · have hq : (m + 1) / p = m / p := nat_succ_div_of_mod_ne_zero m p hp hmdiv
          rw [hq]
          have hst1 : stretchFPS p a (m + 1) = 0 := by
            rw [stretchFPS_at]
            have hbm1 : ((m + 1) % p == 0) = false := nat_beq_false hmdiv
            rw [hp0, hbm1, if_false_eq, if_false_eq]
          rw [hst1, Int.zero_mul, Int.add_zero]
    rw [mulFPS_at, mulFPS_at, hmain n]
  · rw [stretchFPS_at, hp0]
    have hbm : (n % p == 0) = false := nat_beq_false hdiv
    rw [hbm, if_false_eq, if_false_eq, mulFPS_at]
    symm
    rw [sumInt_congr (n + 1) _ (fun _ => 0)]
    · exact sumInt_zero (n + 1)
    · intro i hi
      by_cases hid : i % p = 0
      · have hnid : (n - i) % p ≠ 0 := by
          intro hcontra
          have h1 := Nat.div_add_mod i p
          have h2 := Nat.div_add_mod (n - i) p
          have hsum : n = p * (i / p + (n - i) / p) := by
            rw [Nat.mul_add]
            omega
          have hmod0 : n % p = 0 := by rw [hsum, Nat.mul_mod_right]
          exact hdiv hmod0
        have hst2 : stretchFPS p b (n - i) = 0 := by
          rw [stretchFPS_at]
          have hbm2 : ((n - i) % p == 0) = false := nat_beq_false hnid
          rw [hp0, hbm2, if_false_eq, if_false_eq]
        rw [hst2, Int.mul_zero]
      · have hst1 : stretchFPS p a i = 0 := by
          rw [stretchFPS_at]
          have hbm1 : (i % p == 0) = false := nat_beq_false hid
          rw [hp0, hbm1, if_false_eq, if_false_eq]
        rw [hst1, Int.zero_mul]

theorem stretchFPS_pow (p : Nat) (hp : 0 < p) (a : FPS) (k : Nat) :
    EqFPS (stretchFPS p (powFPS a k)) (powFPS (stretchFPS p a) k) := by
  induction k with
  | zero => exact stretchFPS_one p hp
  | succ k ih =>
    exact eqFPS_trans (stretchFPS_mul p hp (powFPS a k) a)
      (eqFPS_mul ih (eqFPS_refl (stretchFPS p a)))

theorem stretchFPS_compose (p : Nat) (hp : 0 < p) (A X : FPS) (hX0 : X 0 = 0) :
    EqFPS (stretchFPS p (composeFPS A X)) (composeFPS A (stretchFPS p X)) := by
  intro n
  have hp0 : (p == 0) = false := nat_beq_false (by omega)
  have hpow : ∀ k, powFPS (stretchFPS p X) k n = stretchFPS p (powFPS X k) n := fun k =>
    (stretchFPS_pow p hp X k n).symm
  by_cases hdiv : n % p = 0
  · rw [stretchFPS_at, hp0]
    have hbm : (n % p == 0) = true := nat_beq_true hdiv
    rw [hbm, if_false_eq, if_true_eq]
    have hrew :
        sumInt (n + 1) (fun k => A k * powFPS (stretchFPS p X) k n) =
        sumInt (n + 1) (fun k => A k * powFPS X k (n / p)) := by
      apply sumInt_congr
      intro k _
      rw [hpow k, stretchFPS_at, hp0, hbm, if_false_eq, if_true_eq]
    rw [composeFPS_at, composeFPS_at, hrew, composeFPS_sum_extend A X hX0 (n / p) n (Nat.div_le_self n p)]
    rfl
  · rw [stretchFPS_at, hp0]
    have hbm : (n % p == 0) = false := nat_beq_false hdiv
    rw [hbm, if_false_eq, if_false_eq, composeFPS_at]
    symm
    rw [sumInt_congr (n + 1) _ (fun _ => 0)]
    · exact sumInt_zero (n + 1)
    · intro k _
      rw [hpow k, stretchFPS_at, hp0, hbm, if_false_eq, if_false_eq]
      exact Int.mul_zero (A k)

/-! ## 7. Formal Derivative Laws & Leibniz Rule -/

theorem derivFPS_add (a b : FPS) :
    EqFPS (derivFPS (addFPS a b)) (addFPS (derivFPS a) (derivFPS b)) := fun n => by
  rw [derivFPS_at, addFPS_at, addFPS_at, derivFPS_at, derivFPS_at]
  exact Int.mul_add _ _ _

theorem derivFPS_sub (a b : FPS) :
    EqFPS (derivFPS (subFPS a b)) (subFPS (derivFPS a) (derivFPS b)) := fun n => by
  rw [derivFPS_at, subFPS_at, subFPS_at, derivFPS_at, derivFPS_at]
  exact Int.mul_sub _ _ _

theorem derivFPS_scale (c : Int) (a : FPS) :
    EqFPS (derivFPS (scaleFPS c a)) (scaleFPS c (derivFPS a)) := fun n => by
  rw [derivFPS_at, scaleFPS_at, scaleFPS_at, derivFPS_at]
  rw [Int.mul_left_comm]

theorem derivFPS_one : EqFPS (derivFPS oneFPS) zeroFPS := fun n => by
  rw [derivFPS_at, oneFPS_at, zeroFPS_at]
  have hne : (n + 1 == 0) = false := nat_beq_false (by omega)
  rw [hne, if_false_eq, Int.mul_zero]

/-- Formal derivative of a `V_p`-stretched series vanishes modulo `p`. -/
theorem derivFPS_stretch_mod_zero (p : Nat) (hp : 0 < p) (a : FPS) :
    ModEqFPS (p : Int) (derivFPS (stretchFPS p a)) zeroFPS := fun n => by
  rw [derivFPS_at, stretchFPS_at, zeroFPS_at]
  have hp0 : (p == 0) = false := nat_beq_false (by omega)
  rw [hp0, if_false_eq, Int.zero_emod]
  by_cases hdiv : (n + 1) % p = 0
  · have hbm : ((n + 1) % p == 0) = true := nat_beq_true hdiv
    rw [hbm, if_true_eq]
    have hmul : (((n + 1) : Nat) : Int) % (p : Int) = 0 := by
      have : ((n + 1 : Nat) : Int) % (p : Int) = (((n + 1) % p : Nat) : Int) := rfl
      rw [this, hdiv]
      rfl
    rw [Int.mul_emod, hmul, Int.zero_mul, Int.zero_emod]
  · have hbm : ((n + 1) % p == 0) = false := nat_beq_false hdiv
    rw [hbm, if_false_eq, Int.mul_zero, Int.zero_emod]

/-- Product (Leibniz) rule for formal derivatives: `D(a * b) = (D a) * b + a * (D b)`. -/
theorem derivFPS_mul (a b : FPS) :
    EqFPS (derivFPS (mulFPS a b)) (addFPS (mulFPS (derivFPS a) b) (mulFPS a (derivFPS b))) := by
  intro n
  rw [derivFPS_at, mulFPS_at, addFPS_at, mulFPS_at, mulFPS_at, ← sumInt_mul_left]
  have hsplit :
      sumInt (n + 2) (fun i => ((n + 1 : Nat) : Int) * (a i * b (n + 1 - i))) =
      sumInt (n + 2) (fun i => (i : Int) * a i * b (n + 1 - i)) +
      sumInt (n + 2) (fun i => a i * (((n + 1 - i : Nat) : Int) * b (n + 1 - i))) := by
    rw [← sumInt_add]
    apply sumInt_congr
    intro i hi
    have hni : ((n + 1 : Nat) : Int) = (i : Int) + ((n + 1 - i : Nat) : Int) := by omega
    rw [hni, Int.add_mul]
    have h1 : (i : Int) * (a i * b (n + 1 - i)) = (i : Int) * a i * b (n + 1 - i) :=
      (Int.mul_assoc _ _ _).symm
    have h2 :
        ((n + 1 - i : Nat) : Int) * (a i * b (n + 1 - i)) =
        a i * (((n + 1 - i : Nat) : Int) * b (n + 1 - i)) := by
      rw [Int.mul_left_comm]
    rw [h1, h2]
  rw [hsplit]
  have hpart1 :
      sumInt (n + 2) (fun i => (i : Int) * a i * b (n + 1 - i)) =
      sumInt (n + 1) (fun i => derivFPS a i * b (n - i)) := by
    rw [sumInt_shift_one]
    have h0 : ((0 : Nat) : Int) * a 0 * b (n + 1 - 0) = 0 := by
      change (0 : Int) * a 0 * b (n + 1 - 0) = 0
      rw [Int.zero_mul, Int.zero_mul]
    rw [h0, Int.zero_add]
    apply sumInt_congr
    intro i _
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub, derivFPS_at]
  have hpart2 :
      sumInt (n + 2) (fun i => a i * (((n + 1 - i : Nat) : Int) * b (n + 1 - i))) =
      sumInt (n + 1) (fun i => a i * derivFPS b (n - i)) := by
    rw [sumInt_succ]
    have hlast : n + 1 - (n + 1) = 0 := by omega
    rw [hlast]
    have hzero : a (n + 1) * (((0 : Nat) : Int) * b 0) = 0 := by
      change a (n + 1) * ((0 : Int) * b 0) = 0
      rw [Int.zero_mul, Int.mul_zero]
    rw [hzero, Int.add_zero]
    apply sumInt_congr
    intro i hi
    have hsub : n + 1 - i = n - i + 1 := by omega
    rw [hsub, derivFPS_at]
  rw [hpart1, hpart2]

/-! ## 8. Fermat Power Congruences (`p = 3` and `p = 5`) -/

theorem int_pow3_mod3 (c : Int) : (c ^ 3) % 3 = c % 3 := by
  have h3 : c ^ 3 = c * c * c := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
  have hred : (c * c * c) % 3 = ((c % 3) * (c % 3) * (c % 3)) % 3 := by
    calc (c * c * c) % 3
        = ((c * c) % 3 * (c % 3)) % 3 := Int.mul_emod (c * c) c 3
      _ = (((c % 3) * (c % 3) % 3) * (c % 3)) % 3 := by rw [Int.mul_emod c c 3]
      _ = (((c % 3) * (c % 3) % 3) * ((c % 3) % 3)) % 3 := by rw [Int.emod_emod]
      _ = ((c % 3) * (c % 3) * (c % 3)) % 3 := (Int.mul_emod ((c % 3) * (c % 3)) (c % 3) 3).symm
  rw [h3, hred]
  have hlt : 0 ≤ c % 3 ∧ c % 3 < 3 := ⟨Int.emod_nonneg c (by omega), Int.emod_lt_of_pos c (by omega)⟩
  have hcases : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases hcases with h | h | h <;> rw [h] <;> rfl

theorem int_pow5_mod5 (c : Int) : (c ^ 5) % 5 = c % 5 := by
  have h5 : c ^ 5 = ((c * c) * (c * c)) * c := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one, Int.mul_assoc (c * c) c c]
  let r := c % 5
  have hsq : (c * c) % 5 = (r * r) % 5 := Int.mul_emod c c 5
  have h4 : ((c * c) * (c * c)) % 5 = ((r * r) * (r * r)) % 5 := by
    calc ((c * c) * (c * c)) % 5
        = ((c * c) % 5 * ((c * c) % 5)) % 5 := Int.mul_emod (c * c) (c * c) 5
      _ = ((r * r) % 5 * ((r * r) % 5)) % 5 := by rw [hsq]
      _ = ((r * r) * (r * r)) % 5 := (Int.mul_emod (r * r) (r * r) 5).symm
  have hred : (((c * c) * (c * c)) * c) % 5 = (((r * r) * (r * r)) * r) % 5 := by
    calc (((c * c) * (c * c)) * c) % 5
        = (((c * c) * (c * c)) % 5 * r) % 5 := Int.mul_emod ((c * c) * (c * c)) c 5
      _ = ((((r * r) * (r * r)) % 5) * r) % 5 := by rw [h4]
      _ = ((((r * r) * (r * r)) % 5) * (r % 5)) % 5 := by rw [Int.emod_emod]
      _ = (((r * r) * (r * r)) * r) % 5 := (Int.mul_emod ((r * r) * (r * r)) r 5).symm
  rw [h5, hred]
  change (r * r * (r * r) * r) % 5 = r
  have hlt : 0 ≤ r ∧ r < 5 := ⟨Int.emod_nonneg c (by omega), Int.emod_lt_of_pos c (by omega)⟩
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] <;> rfl

/-- `(u + v)^3 ≡ u^3 + v^3 (mod 3)` in `FPS`. -/
theorem powFPS_add_3_mod3 (u v : FPS) :
    ModEqFPS 3 (powFPS (addFPS u v) 3) (addFPS (powFPS u 3) (powFPS v 3)) := by
  have hexp : EqFPS (powFPS (addFPS u v) 3)
      (addFPS (addFPS (powFPS u 3) (powFPS v 3))
        (scaleFPS 3 (addFPS (mulFPS (powFPS u 2) v) (mulFPS u (powFPS v 2))))) := by
    intro n
    have hp1 : EqFPS (powFPS (addFPS u v) 1) (addFPS u v) := mulFPS_one_left (addFPS u v)
    have hu2 : EqFPS (powFPS u 2) (mulFPS u u) := eqFPS_mul (mulFPS_one_left u) (eqFPS_refl u)
    have hv2 : EqFPS (powFPS v 2) (mulFPS v v) := eqFPS_mul (mulFPS_one_left v) (eqFPS_refl v)
    have hp2 : EqFPS (powFPS (addFPS u v) 2)
        (addFPS (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2)) := by
      intro k
      have huv2 : powFPS (addFPS u v) 2 k = mulFPS (addFPS u v) (addFPS u v) k :=
        eqFPS_mul hp1 (eqFPS_refl (addFPS u v)) k
      have h1 := mulFPS_add_left u v (addFPS u v) k
      have h2 := mulFPS_add_right u u v k
      have h3 := mulFPS_add_right v u v k
      have hc := mulFPS_comm v u k
      have huk := hu2 k
      have hvk := hv2 k
      rw [addFPS_at, addFPS_at, scaleFPS_at] at *
      omega
    have hmul := eqFPS_mul hp2 (eqFPS_refl (addFPS u v)) n
    have h2 := mulFPS_add_left (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2) (addFPS u v) n
    have h3 := mulFPS_add_left (powFPS u 2) (scaleFPS 2 (mulFPS u v)) (addFPS u v) n
    have h4 := mulFPS_add_right (powFPS u 2) u v n
    have h5 := mulFPS_add_right (scaleFPS 2 (mulFPS u v)) u v n
    have h6 := mulFPS_add_right (powFPS v 2) u v n
    have h7 := mulFPS_scale_left 2 (mulFPS u v) u n
    have h8 := mulFPS_scale_left 2 (mulFPS u v) v n
    have h9 : mulFPS (mulFPS u v) u n = mulFPS (powFPS u 2) v n := by
      have ha : EqFPS (mulFPS (mulFPS u v) u) (mulFPS (mulFPS u u) v) :=
        eqFPS_trans (mulFPS_comm (mulFPS u v) u)
          (eqFPS_symm (mulFPS_assoc u u v))
      exact eqFPS_trans ha (eqFPS_mul (eqFPS_symm hu2) (eqFPS_refl v)) n
    have h10 : mulFPS (mulFPS u v) v n = mulFPS u (powFPS v 2) n :=
      eqFPS_trans (mulFPS_assoc u v v) (eqFPS_mul (eqFPS_refl u) (eqFPS_symm hv2)) n
    have h11 : mulFPS (powFPS v 2) u n = mulFPS u (powFPS v 2) n := mulFPS_comm (powFPS v 2) u n
    rw [powFPS_succ_at, addFPS_at, addFPS_at, powFPS_succ_at, powFPS_succ_at, scaleFPS_at, addFPS_at]
    rw [addFPS_at] at h2 h3 h4 h5 h6
    rw [scaleFPS_at] at h7 h8
    omega
  intro n
  rw [hexp n, addFPS_at, scaleFPS_at, Int.add_mul_emod_self_left]

/-- `(u + v)^5 ≡ u^5 + v^5 (mod 5)` in `FPS`. -/
theorem powFPS_add_5_mod5 (u v : FPS) :
    ModEqFPS 5 (powFPS (addFPS u v) 5) (addFPS (powFPS u 5) (powFPS v 5)) := by
  have hu2 : EqFPS (powFPS u 2) (mulFPS u u) := eqFPS_mul (mulFPS_one_left u) (eqFPS_refl u)
  have hv2 : EqFPS (powFPS v 2) (mulFPS v v) := eqFPS_mul (mulFPS_one_left v) (eqFPS_refl v)
  have hsq : EqFPS (powFPS (addFPS u v) 2)
      (addFPS (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2)) := by
    have hp1 : EqFPS (powFPS (addFPS u v) 1) (addFPS u v) := mulFPS_one_left (addFPS u v)
    intro k
    have h0 : powFPS (addFPS u v) 2 k = mulFPS (addFPS u v) (addFPS u v) k :=
      eqFPS_mul hp1 (eqFPS_refl (addFPS u v)) k
    have h1 := mulFPS_add_left u v (addFPS u v) k
    have h2 := mulFPS_add_right u u v k
    have h3 := mulFPS_add_right v u v k
    have hc := mulFPS_comm v u k
    have hu := hu2 k
    have hv := hv2 k
    rw [addFPS_at, addFPS_at, scaleFPS_at] at *
    omega
  let m40 := powFPS u 4
  let m31 := mulFPS (powFPS u 3) v
  let m22 := mulFPS (powFPS u 2) (powFPS v 2)
  let m13 := mulFPS u (powFPS v 3)
  let m04 := powFPS v 4
  have hpow4 : EqFPS (powFPS (addFPS u v) 4)
      (addFPS (addFPS (addFPS (addFPS m40 (scaleFPS 4 m31)) (scaleFPS 6 m22)) (scaleFPS 4 m13)) m04) := by
    have h4eq : EqFPS (powFPS (addFPS u v) 4)
        (mulFPS (powFPS (addFPS u v) 2) (powFPS (addFPS u v) 2)) := powFPS_add (addFPS u v) 2 2
    let S := addFPS (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2)
    have hmulS : EqFPS (powFPS (addFPS u v) 4) (mulFPS S S) :=
      eqFPS_trans h4eq (eqFPS_mul hsq hsq)
    have h_u2_u2 : EqFPS (mulFPS (powFPS u 2) (powFPS u 2)) m40 := eqFPS_symm (powFPS_add u 2 2)
    have h_v2_v2 : EqFPS (mulFPS (powFPS v 2) (powFPS v 2)) m04 := eqFPS_symm (powFPS_add v 2 2)
    have h_u2_uv : EqFPS (mulFPS (powFPS u 2) (mulFPS u v)) m31 :=
      eqFPS_symm (mulFPS_assoc (powFPS u 2) u v)
    have h_uv_u2 : EqFPS (mulFPS (mulFPS u v) (powFPS u 2)) m31 :=
      eqFPS_trans (mulFPS_comm (mulFPS u v) (powFPS u 2)) h_u2_uv
    have h_uv_uv : EqFPS (mulFPS (mulFPS u v) (mulFPS u v)) m22 := by
      have h2 := eqFPS_mul (mulFPS_one_left (mulFPS u v)) (eqFPS_refl (mulFPS u v))
      exact eqFPS_trans (eqFPS_symm h2) (powFPS_mul_base u v 2)
    have h_v2_u2 : EqFPS (mulFPS (powFPS v 2) (powFPS u 2)) m22 := mulFPS_comm (powFPS v 2) (powFPS u 2)
    have h_uv_v2 : EqFPS (mulFPS (mulFPS u v) (powFPS v 2)) m13 := by
      have hv3 : EqFPS (powFPS v 3) (mulFPS v (powFPS v 2)) :=
        eqFPS_trans (powFPS_add v 1 2) (eqFPS_mul (mulFPS_one_left v) (eqFPS_refl (powFPS v 2)))
      exact eqFPS_trans (mulFPS_assoc u v (powFPS v 2)) (eqFPS_mul (eqFPS_refl u) (eqFPS_symm hv3))
    have h_v2_uv : EqFPS (mulFPS (powFPS v 2) (mulFPS u v)) m13 :=
      eqFPS_trans (mulFPS_comm (powFPS v 2) (mulFPS u v)) h_uv_v2
    intro k
    have hk0 := hmulS k
    have hL1 := mulFPS_add_left (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2) S k
    have hL2 := mulFPS_add_left (powFPS u 2) (scaleFPS 2 (mulFPS u v)) S k
    have hR1a := mulFPS_add_right (powFPS u 2) (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2) k
    have hR1b := mulFPS_add_right (powFPS u 2) (powFPS u 2) (scaleFPS 2 (mulFPS u v)) k
    have hR1s := mulFPS_scale_right 2 (powFPS u 2) (mulFPS u v) k
    have hR2a := mulFPS_add_right (scaleFPS 2 (mulFPS u v)) (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2) k
    have hR2b := mulFPS_add_right (scaleFPS 2 (mulFPS u v)) (powFPS u 2) (scaleFPS 2 (mulFPS u v)) k
    have hR2s1 := mulFPS_scale_left 2 (mulFPS u v) (powFPS u 2) k
    have hR2s2 := mulFPS_scale_left 2 (mulFPS u v) (scaleFPS 2 (mulFPS u v)) k
    have hR2s3 := mulFPS_scale_right 2 (mulFPS u v) (mulFPS u v) k
    have hR2s4 := mulFPS_scale_left 2 (mulFPS u v) (powFPS v 2) k
    have hR3a := mulFPS_add_right (powFPS v 2) (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2) k
    have hR3b := mulFPS_add_right (powFPS v 2) (powFPS u 2) (scaleFPS 2 (mulFPS u v)) k
    have hR3s := mulFPS_scale_right 2 (powFPS v 2) (mulFPS u v) k
    have p1 := h_u2_u2 k
    have p2 := h_v2_v2 k
    have p3 := h_u2_uv k
    have p4 := h_uv_u2 k
    have p5 := h_uv_uv k
    have p6 := h_v2_u2 k
    have p7 := h_uv_v2 k
    have p8 := h_v2_uv k
    rw [addFPS_at, addFPS_at, addFPS_at, addFPS_at, scaleFPS_at, scaleFPS_at, scaleFPS_at]
    rw [addFPS_at] at hL1 hL2 hR1a hR1b hR2a hR2b hR3a hR3b
    rw [scaleFPS_at] at hR1s hR2s1 hR2s2 hR2s3 hR2s4 hR3s
    have hS0 : mulFPS S S k =
        mulFPS (addFPS (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2)) S k := rfl
    have hS1 : mulFPS (powFPS u 2) S k =
        mulFPS (powFPS u 2) (addFPS (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2)) k := rfl
    have hS2 : mulFPS (scaleFPS 2 (mulFPS u v)) S k =
        mulFPS (scaleFPS 2 (mulFPS u v)) (addFPS (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2)) k := rfl
    have hS3 : mulFPS (powFPS v 2) S k =
        mulFPS (powFPS v 2) (addFPS (addFPS (powFPS u 2) (scaleFPS 2 (mulFPS u v))) (powFPS v 2)) k := rfl
    have hm22 : m22 k = mulFPS (powFPS u 2) (powFPS v 2) k := rfl
    omega
  let m41 := mulFPS m40 v
  let m32 := mulFPS (powFPS u 3) (powFPS v 2)
  let m23 := mulFPS (powFPS u 2) (powFPS v 3)
  let m14 := mulFPS u m04
  have h_m31_u : EqFPS (mulFPS m31 u) m41 :=
    eqFPS_trans (mulFPS_comm m31 u)
      (eqFPS_trans (eqFPS_symm (mulFPS_assoc u (powFPS u 3) v))
        (eqFPS_mul (mulFPS_comm u (powFPS u 3)) (eqFPS_refl v)))
  have h_m31_v : EqFPS (mulFPS m31 v) m32 :=
    eqFPS_trans (mulFPS_assoc (powFPS u 3) v v) (eqFPS_mul (eqFPS_refl (powFPS u 3)) (eqFPS_symm hv2))
  have h_m22_u : EqFPS (mulFPS m22 u) m32 :=
    eqFPS_trans (mulFPS_comm m22 u)
      (eqFPS_trans (eqFPS_symm (mulFPS_assoc u (powFPS u 2) (powFPS v 2)))
        (eqFPS_mul (mulFPS_comm u (powFPS u 2)) (eqFPS_refl (powFPS v 2))))
  have h_m22_v : EqFPS (mulFPS m22 v) m23 := mulFPS_assoc (powFPS u 2) (powFPS v 2) v
  have h_m13_u : EqFPS (mulFPS m13 u) m23 :=
    eqFPS_trans (mulFPS_comm m13 u)
      (eqFPS_trans (eqFPS_symm (mulFPS_assoc u u (powFPS v 3)))
        (eqFPS_mul (eqFPS_symm hu2) (eqFPS_refl (powFPS v 3))))
  have h_m13_v : EqFPS (mulFPS m13 v) m14 := mulFPS_assoc u (powFPS v 3) v
  have h_m04_u : EqFPS (mulFPS m04 u) m14 := mulFPS_comm m04 u
  intro n
  have h5 := eqFPS_mul hpow4 (eqFPS_refl (addFPS u v)) n
  have hA1 := mulFPS_add_left (addFPS (addFPS (addFPS m40 (scaleFPS 4 m31)) (scaleFPS 6 m22)) (scaleFPS 4 m13)) m04 (addFPS u v) n
  have hA2 := mulFPS_add_left (addFPS (addFPS m40 (scaleFPS 4 m31)) (scaleFPS 6 m22)) (scaleFPS 4 m13) (addFPS u v) n
  have hA3 := mulFPS_add_left (addFPS m40 (scaleFPS 4 m31)) (scaleFPS 6 m22) (addFPS u v) n
  have hA4 := mulFPS_add_left m40 (scaleFPS 4 m31) (addFPS u v) n
  have hB0 := mulFPS_add_right m40 u v n
  have hB1 := mulFPS_add_right (scaleFPS 4 m31) u v n
  have hB1u := mulFPS_scale_left 4 m31 u n
  have hB1v := mulFPS_scale_left 4 m31 v n
  have hB2 := mulFPS_add_right (scaleFPS 6 m22) u v n
  have hB2u := mulFPS_scale_left 6 m22 u n
  have hB2v := mulFPS_scale_left 6 m22 v n
  have hB3 := mulFPS_add_right (scaleFPS 4 m13) u v n
  have hB3u := mulFPS_scale_left 4 m13 u n
  have hB3v := mulFPS_scale_left 4 m13 v n
  have hB4 := mulFPS_add_right m04 u v n
  have q1 := h_m31_u n
  have q2 := h_m31_v n
  have q3 := h_m22_u n
  have q4 := h_m22_v n
  have q5 := h_m13_u n
  have q6 := h_m13_v n
  have q7 := h_m04_u n
  have htotal :
      powFPS (addFPS u v) 5 n =
      (powFPS u 5 n + powFPS v 5 n) +
      5 * (m41 n + 2 * m32 n + 2 * m23 n + m14 n) := by
    have h5' : powFPS (addFPS u v) 5 n =
        mulFPS (addFPS (addFPS (addFPS (addFPS m40 (scaleFPS 4 m31)) (scaleFPS 6 m22)) (scaleFPS 4 m13)) m04) (addFPS u v) n := h5
    have hu5 : powFPS u 5 n = mulFPS m40 u n := rfl
    have hv5 : powFPS v 5 n = mulFPS m04 v n := rfl
    have hm41 : m41 n = mulFPS m40 v n := rfl
    rw [addFPS_at] at hA1 hA2 hA3 hA4 hB0 hB1 hB2 hB3 hB4
    rw [scaleFPS_at] at hB1u hB1v hB2u hB2v hB3u hB3v
    omega
  rw [htotal, addFPS_at, Int.add_mul_emod_self_left]

/-- Truncation agreement lemma: `(A^k)_n = ((truncFPS N A)^k)_n` for all `n ≤ N`. -/
theorem powFPS_trunc_eq (N : Nat) (A : FPS) :
    ∀ k n : Nat, n ≤ N → powFPS A k n = powFPS (truncFPS N A) k n := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro n hn
    rw [powFPS_succ_at, powFPS_succ_at, mulFPS_at, mulFPS_at]
    apply sumInt_congr
    intro i hi
    rw [ih i (by omega), truncFPS_at, ite_pos (by omega)]

/-- Fermat's Little Theorem for formal power series at `p = 3`: `A(q)^3 ≡ A(q^3) (mod 3)`. -/
theorem powFPS_3_mod3_eq_stretch (A : FPS) :
    ModEqFPS 3 (powFPS A 3) (stretchFPS 3 A) := by
  have htrunc : ∀ N : Nat, ModEqFPS 3 (powFPS (truncFPS N A) 3) (stretchFPS 3 (truncFPS N A)) := by
    intro N
    induction N with
    | zero =>
      have h0 : EqFPS (truncFPS 0 A) (monoFPS 0 (A 0)) := fun n => by
        rw [truncFPS_at, monoFPS_at]
        cases n <;> rfl
      have hlhs : EqFPS (powFPS (truncFPS 0 A) 3) (monoFPS 0 (A 0 ^ 3)) :=
        eqFPS_trans (eqFPS_pow h0 3) (powFPS_mono 0 (A 0) 3)
      intro n
      rw [hlhs n, monoFPS_at, stretchFPS_at]
      cases n with
      | zero => exact int_pow3_mod3 (A 0)
      | succ k =>
        rw [show ((3 : Nat) == 0) = false from rfl]
        by_cases hmod : (k + 1) % 3 = 0
        · have hbm : ((k + 1) % 3 == 0) = true := nat_beq_true hmod
          have hdivne : ¬ ((k + 1) / 3 ≤ 0) := by
            have hdm := Nat.div_add_mod (k + 1) 3
            omega
          rw [hbm, truncFPS_at, ite_neg hdivne]
          rfl
        · have hbm : ((k + 1) % 3 == 0) = false := nat_beq_false hmod
          rw [hbm]
          rfl
    | succ N ih =>
      have hsplit : EqFPS (truncFPS (N + 1) A) (addFPS (truncFPS N A) (monoFPS (N + 1) (A (N + 1)))) := by
        intro n
        rw [truncFPS_at, addFPS_at, truncFPS_at, monoFPS_at]
        by_cases hle : n ≤ N
        · have hle1 : n ≤ N + 1 := by omega
          have hne : (n == N + 1) = false := nat_beq_false (by omega)
          rw [ite_pos hle1, ite_pos hle, hne, if_false_eq]
          omega
        · by_cases heq : n = N + 1
          · subst heq
            have hbeq : (N + 1 == N + 1) = true := nat_beq_self (N + 1)
            rw [ite_pos (by omega), ite_neg hle, hbeq, if_true_eq]
            omega
          · have hgt : ¬ (n ≤ N + 1) := by omega
            have hne : (n == N + 1) = false := nat_beq_false heq
            rw [ite_neg hgt, ite_neg hle, hne, if_false_eq]
            omega
      have hmono : ModEqFPS 3 (powFPS (monoFPS (N + 1) (A (N + 1))) 3)
                              (stretchFPS 3 (monoFPS (N + 1) (A (N + 1)))) := by
        intro n
        rw [powFPS_mono (N + 1) (A (N + 1)) 3 n, monoFPS_at, stretchFPS_at]
        rw [show ((3 : Nat) == 0) = false from rfl]
        by_cases hmatch : n = (N + 1) * 3
        · subst hmatch
          have hbm : (((N + 1) * 3) % 3 == 0) = true := by
            rw [Nat.mul_mod_left]; rfl
          have hdiv : ((N + 1) * 3) / 3 = N + 1 := Nat.mul_div_left (N + 1) (by omega)
          have hbeq1 : ((N + 1) * 3 == (N + 1) * 3) = true := nat_beq_self _
          have hbeq2 : (N + 1 == N + 1) = true := nat_beq_self _
          rw [hbeq1, hbm, hdiv, monoFPS_at, hbeq2]
          exact int_pow3_mod3 (A (N + 1))
        · have hbeq1 : (n == (N + 1) * 3) = false := nat_beq_false hmatch
          rw [hbeq1]
          by_cases hmod : n % 3 = 0
          · have hbm : (n % 3 == 0) = true := nat_beq_true hmod
            have hdivne : n / 3 ≠ N + 1 := by
              intro hcontra
              have hdm := Nat.div_add_mod n 3
              omega
            have hbeq2 : (n / 3 == N + 1) = false := nat_beq_false hdivne
            rw [hbm, monoFPS_at, hbeq2]
            rfl
          · have hbm : (n % 3 == 0) = false := nat_beq_false hmod
            rw [hbm]
            rfl
      have h1 := modEqFPS_of_eqFPS 3 (eqFPS_pow hsplit 3)
      have h2 := powFPS_add_3_mod3 (truncFPS N A) (monoFPS (N + 1) (A (N + 1)))
      have h3 := modEqFPS_add ih hmono
      have h4 := modEqFPS_of_eqFPS 3 (eqFPS_symm (stretchFPS_add 3 (truncFPS N A) (monoFPS (N + 1) (A (N + 1)))))
      have h5 : EqFPS (stretchFPS 3 (addFPS (truncFPS N A) (monoFPS (N + 1) (A (N + 1)))))
                      (stretchFPS 3 (truncFPS (N + 1) A)) := fun n => by
        rw [stretchFPS_at, stretchFPS_at, show ((3 : Nat) == 0) = false from rfl]
        cases (n % 3 == 0)
        · rfl
        · exact (hsplit (n / 3)).symm
      exact modEqFPS_trans h1 (modEqFPS_trans h2 (modEqFPS_trans h3 (modEqFPS_trans h4 (modEqFPS_of_eqFPS 3 h5))))
  intro n
  rw [powFPS_trunc_eq n A 3 n (by omega), htrunc n n, stretchFPS_at, stretchFPS_at]
  rw [show ((3 : Nat) == 0) = false from rfl]
  cases (n % 3 == 0)
  · rfl
  · rw [truncFPS_at, ite_pos (Nat.div_le_self n 3)]

/-- Fermat's Little Theorem for formal power series at `p = 5`: `A(q)^5 ≡ A(q^5) (mod 5)`. -/
theorem powFPS_5_mod5_eq_stretch (A : FPS) :
    ModEqFPS 5 (powFPS A 5) (stretchFPS 5 A) := by
  have htrunc : ∀ N : Nat, ModEqFPS 5 (powFPS (truncFPS N A) 5) (stretchFPS 5 (truncFPS N A)) := by
    intro N
    induction N with
    | zero =>
      have h0 : EqFPS (truncFPS 0 A) (monoFPS 0 (A 0)) := fun n => by
        rw [truncFPS_at, monoFPS_at]
        cases n <;> rfl
      have hlhs : EqFPS (powFPS (truncFPS 0 A) 5) (monoFPS 0 (A 0 ^ 5)) :=
        eqFPS_trans (eqFPS_pow h0 5) (powFPS_mono 0 (A 0) 5)
      intro n
      rw [hlhs n, monoFPS_at, stretchFPS_at]
      cases n with
      | zero => exact int_pow5_mod5 (A 0)
      | succ k =>
        rw [show ((5 : Nat) == 0) = false from rfl]
        by_cases hmod : (k + 1) % 5 = 0
        · have hbm : ((k + 1) % 5 == 0) = true := nat_beq_true hmod
          have hdivne : ¬ ((k + 1) / 5 ≤ 0) := by
            have hdm := Nat.div_add_mod (k + 1) 5
            omega
          rw [hbm, truncFPS_at, ite_neg hdivne]
          rfl
        · have hbm : ((k + 1) % 5 == 0) = false := nat_beq_false hmod
          rw [hbm]
          rfl
    | succ N ih =>
      have hsplit : EqFPS (truncFPS (N + 1) A) (addFPS (truncFPS N A) (monoFPS (N + 1) (A (N + 1)))) := by
        intro n
        rw [truncFPS_at, addFPS_at, truncFPS_at, monoFPS_at]
        by_cases hle : n ≤ N
        · have hle1 : n ≤ N + 1 := by omega
          have hne : (n == N + 1) = false := nat_beq_false (by omega)
          rw [ite_pos hle1, ite_pos hle, hne, if_false_eq]
          omega
        · by_cases heq : n = N + 1
          · subst heq
            have hbeq : (N + 1 == N + 1) = true := nat_beq_self (N + 1)
            rw [ite_pos (by omega), ite_neg hle, hbeq, if_true_eq]
            omega
          · have hgt : ¬ (n ≤ N + 1) := by omega
            have hne : (n == N + 1) = false := nat_beq_false heq
            rw [ite_neg hgt, ite_neg hle, hne, if_false_eq]
            omega
      have hmono : ModEqFPS 5 (powFPS (monoFPS (N + 1) (A (N + 1))) 5)
                              (stretchFPS 5 (monoFPS (N + 1) (A (N + 1)))) := by
        intro n
        rw [powFPS_mono (N + 1) (A (N + 1)) 5 n, monoFPS_at, stretchFPS_at]
        rw [show ((5 : Nat) == 0) = false from rfl]
        by_cases hmatch : n = (N + 1) * 5
        · subst hmatch
          have hbm : (((N + 1) * 5) % 5 == 0) = true := by
            rw [Nat.mul_mod_left]; rfl
          have hdiv : ((N + 1) * 5) / 5 = N + 1 := Nat.mul_div_left (N + 1) (by omega)
          have hbeq1 : ((N + 1) * 5 == (N + 1) * 5) = true := nat_beq_self _
          have hbeq2 : (N + 1 == N + 1) = true := nat_beq_self _
          rw [hbeq1, hbm, hdiv, monoFPS_at, hbeq2]
          exact int_pow5_mod5 (A (N + 1))
        · have hbeq1 : (n == (N + 1) * 5) = false := nat_beq_false hmatch
          rw [hbeq1]
          by_cases hmod : n % 5 = 0
          · have hbm : (n % 5 == 0) = true := nat_beq_true hmod
            have hdivne : n / 5 ≠ N + 1 := by
              intro hcontra
              have hdm := Nat.div_add_mod n 5
              omega
            have hbeq2 : (n / 5 == N + 1) = false := nat_beq_false hdivne
            rw [hbm, monoFPS_at, hbeq2]
            rfl
          · have hbm : (n % 5 == 0) = false := nat_beq_false hmod
            rw [hbm]
            rfl
      have h1 := modEqFPS_of_eqFPS 5 (eqFPS_pow hsplit 5)
      have h2 := powFPS_add_5_mod5 (truncFPS N A) (monoFPS (N + 1) (A (N + 1)))
      have h3 := modEqFPS_add ih hmono
      have h4 := modEqFPS_of_eqFPS 5 (eqFPS_symm (stretchFPS_add 5 (truncFPS N A) (monoFPS (N + 1) (A (N + 1)))))
      have h5 : EqFPS (stretchFPS 5 (addFPS (truncFPS N A) (monoFPS (N + 1) (A (N + 1)))))
                      (stretchFPS 5 (truncFPS (N + 1) A)) := fun n => by
        rw [stretchFPS_at, stretchFPS_at, show ((5 : Nat) == 0) = false from rfl]
        cases (n % 5 == 0)
        · rfl
        · exact (hsplit (n / 5)).symm
      exact modEqFPS_trans h1 (modEqFPS_trans h2 (modEqFPS_trans h3 (modEqFPS_trans h4 (modEqFPS_of_eqFPS 5 h5))))
  intro n
  rw [powFPS_trunc_eq n A 5 n (by omega), htrunc n n, stretchFPS_at, stretchFPS_at]
  rw [show ((5 : Nat) == 0) = false from rfl]
  cases (n % 5 == 0)
  · rfl
  · rw [truncFPS_at, ite_pos (Nat.div_le_self n 5)]

/-! ## 9. Universal `p`-adic Taylor Expansion Modulo `p^2` -/

/-- Monomial `p`-adic Taylor expansion: if `X ≡ Y (mod p)`, then for all `k : Nat`,
    `X^(k + 1) ≡ Y^(k + 1) + (k + 1) * (X - Y) * Y^k (mod p^2)`. -/
theorem powFPS_taylor_mod_p2 (p : Int) (_hp : 0 < p) (X Y : FPS) (hXY : ModEqFPS p X Y) :
    ∀ k : Nat,
      ModEqFPS (p * p)
        (powFPS X (k + 1))
        (addFPS (powFPS Y (k + 1))
          (scaleFPS ((k + 1 : Nat) : Int) (mulFPS (subFPS X Y) (powFPS Y k)))) := by
  intro k
  induction k with
  | zero =>
    intro n
    rw [addFPS_at, scaleFPS_at]
    have h1 : powFPS X 1 n = X n := mulFPS_one_left X n
    have h2 : powFPS Y 1 n = Y n := mulFPS_one_left Y n
    have h3 : mulFPS (subFPS X Y) (powFPS Y 0) n = subFPS X Y n := mulFPS_one_right (subFPS X Y) n
    rw [h1, h2, h3, subFPS_at]
    have heq : Y n + ((1 : Nat) : Int) * (X n - Y n) = X n := by omega
    rw [heq]
  | succ k ih =>
    let D := subFPS X Y
    have hXeq : EqFPS X (addFPS Y D) := fun n => by rw [addFPS_at]; change X n = Y n + (X n - Y n); omega
    have hstep1 : ModEqFPS (p * p) (powFPS X (k + 2))
        (mulFPS
          (addFPS (powFPS Y (k + 1)) (scaleFPS ((k + 1 : Nat) : Int) (mulFPS D (powFPS Y k))))
          (addFPS Y D)) :=
      modEqFPS_mul ih (modEqFPS_of_eqFPS (p * p) hXeq)
    have hDsq : ModEqFPS (p * p) (mulFPS D D) zeroFPS := modEqFPS_mul_of_div_p p X Y X Y hXY hXY
    have hDsqTerm : ModEqFPS (p * p)
        (scaleFPS ((k + 1 : Nat) : Int) (mulFPS (mulFPS D D) (powFPS Y k)))
        zeroFPS := by
      have h1 := modEqFPS_mul hDsq (modEqFPS_refl (p * p) (powFPS Y k))
      have h2 := modEqFPS_trans h1 (modEqFPS_of_eqFPS (p * p) (mulFPS_zero_left (powFPS Y k)))
      have h3 := modEqFPS_scale ((k + 1 : Nat) : Int) h2
      refine modEqFPS_trans h3 (fun n => by rw [scaleFPS_at, zeroFPS_at, Int.mul_zero])
    have hexp : EqFPS
        (mulFPS
          (addFPS (powFPS Y (k + 1)) (scaleFPS ((k + 1 : Nat) : Int) (mulFPS D (powFPS Y k))))
          (addFPS Y D))
        (addFPS
          (addFPS (powFPS Y (k + 2))
            (scaleFPS ((k + 2 : Nat) : Int) (mulFPS D (powFPS Y (k + 1)))))
          (scaleFPS ((k + 1 : Nat) : Int) (mulFPS (mulFPS D D) (powFPS Y k)))) := by
      intro n
      have hL := mulFPS_add_left (powFPS Y (k + 1)) (scaleFPS ((k + 1 : Nat) : Int) (mulFPS D (powFPS Y k))) (addFPS Y D) n
      have hR1 := mulFPS_add_right (powFPS Y (k + 1)) Y D n
      have hR2 := mulFPS_add_right (scaleFPS ((k + 1 : Nat) : Int) (mulFPS D (powFPS Y k))) Y D n
      have hs1 := mulFPS_scale_left ((k + 1 : Nat) : Int) (mulFPS D (powFPS Y k)) Y n
      have hs2 := mulFPS_scale_left ((k + 1 : Nat) : Int) (mulFPS D (powFPS Y k)) D n
      have ha1 : mulFPS (powFPS Y (k + 1)) D n = mulFPS D (powFPS Y (k + 1)) n :=
        mulFPS_comm (powFPS Y (k + 1)) D n
      have ha2 : mulFPS (mulFPS D (powFPS Y k)) Y n = mulFPS D (powFPS Y (k + 1)) n :=
        mulFPS_assoc D (powFPS Y k) Y n
      have ha3 : mulFPS (mulFPS D (powFPS Y k)) D n = mulFPS (mulFPS D D) (powFPS Y k) n :=
        eqFPS_trans (mulFPS_comm (mulFPS D (powFPS Y k)) D)
          (eqFPS_symm (mulFPS_assoc D D (powFPS Y k))) n
      rw [addFPS_at, addFPS_at, powFPS_succ_at, scaleFPS_at, scaleFPS_at]
      rw [addFPS_at] at hL hR1 hR2
      rw [scaleFPS_at] at hs1 hs2
      have hkcast : ((k + 2 : Nat) : Int) = 1 + ((k + 1 : Nat) : Int) := by omega
      rw [hkcast, Int.add_mul, Int.one_mul]
      rw [ha1] at hR1
      rw [ha2] at hs1
      rw [ha3] at hs2
      omega
    refine modEqFPS_trans hstep1 (modEqFPS_trans (modEqFPS_of_eqFPS (p * p) hexp) ?_)
    intro n
    rw [addFPS_at, Int.add_emod, hDsqTerm n, zeroFPS_at, Int.zero_emod, Int.add_zero, Int.emod_emod]

/-- Universal `p`-adic Taylor expansion for formal power series composition modulo `p^2`:
    if `X 0 = 0`, `Y 0 = 0`, and `X ≡ Y (mod p)`, then
    `A(X) ≡ A(Y) + (X - Y) * A'(Y) (mod p^2)`. -/
theorem composeFPS_taylor_mod_p2 (p : Int) (hp : 0 < p) (A X Y : FPS)
    (hX0 : X 0 = 0) (hY0 : Y 0 = 0) (hXY : ModEqFPS p X Y) :
    ModEqFPS (p * p)
      (composeFPS A X)
      (addFPS (composeFPS A Y) (mulFPS (subFPS X Y) (composeFPS (derivFPS A) Y))) := by
  intro n
  rw [composeFPS_at, addFPS_at, composeFPS_at, sumInt_shift_one, sumInt_shift_one]
  have htail :
      sumInt n (fun k => A (k + 1) * powFPS X (k + 1) n) % (p * p) =
      sumInt n (fun k => A (k + 1) * (powFPS Y (k + 1) n +
        ((k + 1 : Nat) : Int) * mulFPS (subFPS X Y) (powFPS Y k) n)) % (p * p) := by
    apply sumInt_emod_congr
    intro k _
    have ht := powFPS_taylor_mod_p2 p hp X Y hXY k n
    rw [addFPS_at, scaleFPS_at] at ht
    rw [Int.mul_emod, ht, ← Int.mul_emod]
  have hsplit_sum :
      sumInt n (fun k => A (k + 1) * (powFPS Y (k + 1) n +
        ((k + 1 : Nat) : Int) * mulFPS (subFPS X Y) (powFPS Y k) n)) =
      sumInt n (fun k => A (k + 1) * powFPS Y (k + 1) n) +
      sumInt n (fun k => derivFPS A k * mulFPS (subFPS X Y) (powFPS Y k) n) := by
    rw [← sumInt_add]
    apply sumInt_congr
    intro k _
    rw [Int.mul_add, derivFPS_at]
    have hcomm :
        A (k + 1) * (((k + 1 : Nat) : Int) * mulFPS (subFPS X Y) (powFPS Y k) n) =
        (((k + 1 : Nat) : Int) * A (k + 1)) * mulFPS (subFPS X Y) (powFPS Y k) n := by
      rw [← Int.mul_assoc, Int.mul_comm (A (k + 1)) ((k + 1 : Nat) : Int)]
    rw [hcomm]
  have hderiv_eq :
      sumInt n (fun k => derivFPS A k * mulFPS (subFPS X Y) (powFPS Y k) n) =
      mulFPS (subFPS X Y) (composeFPS (derivFPS A) Y) n := by
    have hD0 : subFPS X Y 0 = 0 := by rw [subFPS_at, hX0, hY0]; rfl
    have hlast_zero : mulFPS (subFPS X Y) (powFPS Y n) n = 0 := by
      rw [mulFPS_at]
      rw [sumInt_congr (n + 1) _ (fun _ => 0)]
      · exact sumInt_zero (n + 1)
      · intro i hi
        by_cases hi0 : i = 0
        · subst hi0; rw [hD0, Int.zero_mul]
        · rw [powFPS_vanish_of_lt Y hY0 n (n - i) (by omega), Int.mul_zero]
    have hext :
        sumInt n (fun k => derivFPS A k * mulFPS (subFPS X Y) (powFPS Y k) n) =
        sumInt (n + 1) (fun k => derivFPS A k * mulFPS (subFPS X Y) (powFPS Y k) n) := by
      rw [sumInt_succ, hlast_zero, Int.mul_zero, Int.add_zero]
    rw [hext]
    have hswap : ∀ (m1 m2 : Nat) (F : Nat → Nat → Int),
        sumInt m1 (fun i => sumInt m2 (fun j => F i j)) =
        sumInt m2 (fun j => sumInt m1 (fun i => F i j)) := by
      intro m1 m2 F
      induction m1 with
      | zero => rw [sumInt_base]; exact (sumInt_zero m2).symm
      | succ k ih => rw [sumInt_succ, ih, ← sumInt_add]; rfl
    have hstep1 :
        sumInt (n + 1) (fun k => derivFPS A k * mulFPS (subFPS X Y) (powFPS Y k) n) =
        sumInt (n + 1) (fun k => sumInt (n + 1) (fun i => subFPS X Y i * (derivFPS A k * powFPS Y k (n - i)))) := by
      apply sumInt_congr
      intro k _
      rw [mulFPS_at, ← sumInt_mul_left]
      apply sumInt_congr
      intro i _
      rw [Int.mul_left_comm]
    rw [hstep1, hswap (n + 1) (n + 1), mulFPS_at]
    apply sumInt_congr
    intro i hi
    rw [sumInt_mul_left, composeFPS_sum_extend (derivFPS A) Y hY0 (n - i) n (by omega)]
  have hzeroTerm : powFPS X 0 n = powFPS Y 0 n := rfl
  rw [Int.add_emod, htail, hsplit_sum, hderiv_eq, hzeroTerm, ← Int.add_emod, Int.add_assoc]

end CooperConj112
