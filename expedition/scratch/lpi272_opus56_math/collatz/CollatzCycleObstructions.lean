/-!
# Collatz cycle obstructions (LPI-272E)

Standalone, pure `Init`: ZERO imports, ZERO proof holes, and every theorem below is guarded by
`#guard_msgs in #print axioms` with the expected answer "does not depend on any axioms".
No `omega`, `simp`, `ac_rfl` or `Classical` is used: core lemmas such as `Nat.mul_assoc`,
`Nat.add_left_cancel`, `Nat.pow_add`, `Nat.pow_one` depend on `propext`, so we reprove the
few we need by structural induction. Finite checks use `decide +kernel` (axiom-free).

Model: the accelerated odd-to-odd (Syracuse) map. `Chain x as z` means
`3 x_i + 1 = 2^(a_i) x_(i+1)` with every `x_i` odd, so each `a_i` is exactly the 2-adic
valuation of `3 x_i + 1`. `cycle_periodic` proves every `Chain` cycle is a genuine periodic
orbit of the standard Collatz map `col`. A cycle with `k` odd steps is `Chain x as x` with
`as.length = k`; `S as` is the total number of halvings.

Scope (Law 4): this file does NOT prove the Collatz conjecture. It proves exact identities
for all `k`, Steiner 1-circuit uniqueness for `1 <= k <= 64`, and full non-existence of
non-trivial positive odd cycles for `1 <= k <= 8`.
-/
set_option linter.deprecated false

namespace CollatzCycle

/-! ## 0. Axiom-free arithmetic helpers (core `Nat.mul_assoc`, `Nat.add_left_cancel`,
`Nat.pow_add`, ... depend on `propext`, so we reprove what we need). -/

theorem mulAssoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.left_distrib]

theorem addMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mulLeftComm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mulAssoc, Nat.mul_comm a b, mulAssoc]

theorem powAdd (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ n ih => rw [← Nat.add_assoc, Nat.pow_succ, ih, Nat.pow_succ, mulAssoc]

theorem powMul (a m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, powAdd, ih, Nat.pow_succ]

theorem addLeftCancel : ∀ {n m k : Nat}, n + m = n + k → m = k
  | 0, m, k, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | n + 1, m, k, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact addLeftCancel (Nat.succ.inj h)

theorem addSubSelf (a b : Nat) : a + b - a = b := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]

theorem addSubOfLe {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd, addSubSelf]

/-- truncated subtraction is exact when `a ≤ b`: from `b*c = a*c + d` get `(b-a)*c = d` -/
theorem subMul {a b c d : Nat} (h : b * c = a * c + d) (hab : a ≤ b) : (b - a) * c = d := by
  have e : b * c = a * c + (b - a) * c := by rw [← addMul, addSubOfLe hab]
  exact addLeftCancel (e.symm.trans h)

theorem subEqOfEqAdd {a b d : Nat} (h : b = a + d) : b - a = d := by rw [h, addSubSelf]

theorem powLtPowRight {a m n : Nat} (ha : 1 < a) (h : m < n) : a ^ m < a ^ n :=
  Nat.lt_of_lt_of_le (Nat.pow_lt_pow_succ ha) (Nat.pow_le_pow_right (Nat.lt_trans Nat.zero_lt_one ha) h)

theorem leOfPowLe {m n : Nat} (h : 2 ^ m ≤ 2 ^ n) : m ≤ n :=
  Nat.le_of_not_lt fun hnm => Nat.not_le_of_lt (powLtPowRight (by decide) hnm) h

/-- `2m ≠ 2r+1` -/
theorem twoMulNeOdd : ∀ (m r : Nat), 2 * m ≠ 2 * r + 1
  | 0, _, h => Nat.noConfusion h
  | _ + 1, 0, h => by rw [Nat.mul_succ] at h; exact Nat.noConfusion (Nat.succ.inj h)
  | m + 1, r + 1, h => by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.add_right_comm] at h
    exact twoMulNeOdd m r (Nat.succ.inj (Nat.succ.inj h))

/-- `3m ≠ 3r+1` and `3m ≠ 3r+2` -/
theorem threeMulNe : ∀ (m r : Nat), 3 * m ≠ 3 * r + 1 ∧ 3 * m ≠ 3 * r + 2
  | 0, _ => ⟨fun h => Nat.noConfusion h, fun h => Nat.noConfusion h⟩
  | _ + 1, 0 => ⟨fun h => by rw [Nat.mul_succ] at h; exact Nat.noConfusion (Nat.succ.inj h),
                fun h => by rw [Nat.mul_succ] at h; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))⟩
  | m + 1, r + 1 =>
    ⟨fun h => by
      rw [Nat.mul_succ, Nat.mul_succ, Nat.add_right_comm] at h
      exact (threeMulNe m r).1 (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))),
     fun h => by
      rw [Nat.mul_succ, Nat.mul_succ, Nat.add_right_comm] at h
      exact (threeMulNe m r).2 (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))⟩

/-! ### Division with remainder (axiom-free) -/
theorem goSpec (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    x = y * Nat.div.go y hy fuel x h + Nat.modCore.go y hy fuel x h
  | 0, x, h => absurd h (Nat.not_lt_zero x)
  | fuel + 1, x, h => by
    rw [Nat.div.go.eq_1, Nat.modCore.go.eq_1]
    by_cases hyx : y ≤ x
    · rw [dif_pos hyx, dif_pos hyx, Nat.mul_succ, Nat.add_right_comm, ← goSpec y hy fuel (x - y)]
      rw [Nat.add_comm, addSubOfLe hyx]
    · rw [dif_neg hyx, dif_neg hyx, Nat.mul_zero, Nat.zero_add]

theorem divModEq (n m : Nat) (hm : 0 < m) : n = m * (n / m) + n % m := by
  show n = m * Nat.div n m + Nat.mod n m
  match n with
  | 0 =>
     unfold Nat.div
     rw [dif_pos hm, Nat.div.go.eq_1, dif_neg (Nat.not_le_of_lt hm)]; rfl
  | n + 1 =>
    rw [Nat.mod.eq_2]
    unfold Nat.div Nat.modCore
    rw [dif_pos hm, dif_pos hm]
    by_cases h : m ≤ n + 1
    · rw [if_pos h]; exact goSpec m hm _ _ _
    · rw [if_neg h, Nat.div.go.eq_1, dif_neg h, Nat.mul_zero, Nat.zero_add]

/-- if `D * x = C` then `C % D = 0` (axiom-free) -/
theorem modZeroOfMulEq {D x C : Nat} (hD : 0 < D) (h : D * x = C) : C % D = 0 := by
  have e := divModEq C D hD
  have hr : C % D < D := Nat.mod_lt C hD
  generalize C % D = r at e hr
  generalize C / D = q at e
  rw [← h] at e
  cases Nat.lt_or_ge q x with
  | inl hq =>
    have h1 : D * q + r < D * (q + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hr _
    have h2 : D * (q + 1) ≤ D * x := Nat.mul_le_mul_left D hq
    rw [← e] at h1
    exact absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl _)
  | inr hq =>
    have h1 : D * x ≤ D * q := Nat.mul_le_mul_left D hq
    have h2 : D * q ≤ D * x := by rw [e]; exact Nat.le_add_right _ _
    have h3 : D * q + 0 = D * q + r := by rw [Nat.add_zero, ← e]; exact Nat.le_antisymm h2 h1
    exact (addLeftCancel h3).symm


/-! ## 1. The accelerated (Syracuse) odd-to-odd model of a Collatz trajectory -/

/-- `n` is odd, as an explicit witness `n = 2q+1` -/
def IsOdd (n : Nat) : Prop := ∃ q, n = 2 * q + 1

/-- `Chain x as z`: starting at odd `x`, each step `3x+1 = 2^a * y` with `y` odd
(so `a` is exactly the 2-adic valuation of `3x+1`), ending at `z`. -/
inductive Chain : Nat → List Nat → Nat → Prop
  | nil (x : Nat) : Chain x [] x
  | cons {x y z a : Nat} {as : List Nat} :
      IsOdd x → IsOdd y → 3 * x + 1 = 2 ^ a * y → Chain y as z → Chain x (a :: as) z

/-- total number of halvings `S = a_0 + ... + a_{k-1}` -/
def S : List Nat → Nat
  | [] => 0
  | a :: as => a + S as

/-- Horner form of the Bohm-Sontacchi numerator
`C(a) = sum_{i<k} 3^(k-1-i) * 2^(A_i)`, `A_i = a_0 + ... + a_{i-1}`. -/
def C : List Nat → Nat
  | [] => 0
  | a :: as => 3 ^ as.length + 2 ^ a * C as

/-- all exponents are at least 1 -/
def AllPos : List Nat → Prop
  | [] => True
  | a :: as => 1 ≤ a ∧ AllPos as

theorem one_le_of_isOdd {n : Nat} (h : IsOdd n) : 1 ≤ n := by
  obtain ⟨q, rfl⟩ := h; exact Nat.succ_le_succ (Nat.zero_le _)

/-- every halving count of a genuine odd step is `≥ 1` -/
theorem step_exp_pos {x y a : Nat} (hx : IsOdd x) (hy : IsOdd y) (h : 3 * x + 1 = 2 ^ a * y) :
    1 ≤ a := by
  cases a with
  | succ a => exact Nat.succ_le_succ (Nat.zero_le _)
  | zero =>
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := hy
    apply absurd _ (twoMulNeOdd (3 * q + 2) r)
    rw [← Nat.one_mul (2 * r + 1), ← h]
    show 2 * (3 * q + 2) = 3 * (2 * q + 1) + 1
    rw [Nat.left_distrib, Nat.left_distrib, mulLeftComm]

theorem chain_allPos {x z : Nat} {as : List Nat} (h : Chain x as z) : AllPos as := by
  induction h with
  | nil => trivial
  | cons hx hy hs _ ih => exact ⟨step_exp_pos hx hy hs, ih⟩

/-! ## 2. Exact Bohm-Sontacchi identity -/

/-- **Bohm-Sontacchi path identity** (exact, additive `Nat` form):
`2^S * z = 3^k * x + C(a)` along any accelerated trajectory. -/
theorem chain_identity {x z : Nat} {as : List Nat} (h : Chain x as z) :
    2 ^ S as * z = 3 ^ as.length * x + C as := by
  induction h with
  | nil x => show 1 * x = 1 * x + 0; rfl
  | @cons x y z a as _ _ hs _ ih =>
    show 2 ^ (a + S as) * z = 3 ^ (as.length + 1) * x + (3 ^ as.length + 2 ^ a * C as)
    rw [powAdd, mulAssoc, ih, Nat.left_distrib, mulLeftComm (2 ^ a), ← hs, Nat.left_distrib,
      Nat.mul_one, Nat.pow_succ, mulAssoc, Nat.add_assoc]

theorem chain_x_pos {x z : Nat} {as : List Nat} (h : Chain x as z) (hne : as ≠ []) : 1 ≤ x := by
  cases h with
  | nil => exact absurd rfl hne
  | cons hx _ _ _ => exact one_le_of_isOdd hx

theorem C_pos_of_ne_nil {as : List Nat} (h : as ≠ []) : 1 ≤ C as := by
  cases as with
  | nil => exact absurd rfl h
  | cons a as => exact Nat.le_trans ((Nat.pow_pos (show 0 < 3 by decide) : 0 < 3 ^ as.length)) (Nat.le_add_right _ _)

/-- **Positivity**: a positive odd cycle with `k ≥ 1` odd steps has `3^k < 2^S`. -/
theorem cycle_pow_lt {x : Nat} {as : List Nat} (h : Chain x as x) (hne : as ≠ []) :
    3 ^ as.length < 2 ^ S as := by
  have e := chain_identity h
  have hx : 1 ≤ x := by cases h with | nil => exact absurd rfl hne | cons hx _ _ _ => exact one_le_of_isOdd hx
  apply Nat.lt_of_not_le
  intro hle
  have h1 : 2 ^ S as * x ≤ 3 ^ as.length * x := Nat.mul_le_mul_right x hle
  rw [e] at h1
  have h2 : 3 ^ as.length * x + 1 ≤ 3 ^ as.length * x + C as := Nat.add_le_add_left (C_pos_of_ne_nil hne) _
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_refl _)) (Nat.le_trans h2 h1))

/-- **Exact Bohm-Sontacchi cycle equation** `(2^S - 3^k) * x_0 = C(a)`, where the
truncated subtraction is exact because `3^k < 2^S` (`cycle_pow_lt`). -/
theorem bohm_sontacchi {x : Nat} {as : List Nat} (h : Chain x as x) (hne : as ≠ []) :
    (2 ^ S as - 3 ^ as.length) * x = C as :=
  subMul (chain_identity h) (Nat.le_of_lt (cycle_pow_lt h hne))

/-! ## 3. Growth bound: `2^S ≤ 4^k`, hence `S ≤ 2k` -/

theorem chain_growth {x z : Nat} {as : List Nat} (h : Chain x as z) :
    2 ^ S as * z ≤ 4 ^ as.length * x := by
  induction h with
  | nil x => exact Nat.le_refl _
  | @cons x y z a as hx _ hs _ ih =>
    show 2 ^ (a + S as) * z ≤ 4 ^ (as.length + 1) * x
    have h4 : 3 * x + 1 ≤ 4 * x := by
      rw [show 4 * x = 3 * x + x from (addMul 3 1 x).trans (by rw [Nat.one_mul])]
      exact Nat.add_le_add_left (one_le_of_isOdd hx) _
    rw [powAdd, mulAssoc, Nat.pow_succ, mulAssoc]
    calc 2 ^ a * (2 ^ S as * z) ≤ 2 ^ a * (4 ^ as.length * y) := Nat.mul_le_mul_left _ ih
      _ = 4 ^ as.length * (3 * x + 1) := by rw [mulLeftComm, hs]
      _ ≤ 4 ^ as.length * (4 * x) := Nat.mul_le_mul_left _ h4

/-- any positive odd cycle satisfies `S ≤ 2k` -/
theorem cycle_S_le {x : Nat} {as : List Nat} (h : Chain x as x) (hne : as ≠ []) :
    S as ≤ 2 * as.length := by
  have hx : 1 ≤ x := by cases h with | nil => exact absurd rfl hne | cons hx _ _ _ => exact one_le_of_isOdd hx
  have g := chain_growth h
  rw [Nat.mul_comm (2 ^ S as), Nat.mul_comm (4 ^ as.length)] at g
  have g2 := Nat.le_of_mul_le_mul_left g hx
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← powMul] at g2
  exact leOfPowLe g2

/-! ## 4. Sharp lower sandwich `3^k ≤ C(a) + 2^k`, equality at the 1-circuit -/

theorem C_lower : ∀ {as : List Nat}, AllPos as → 3 ^ as.length ≤ C as + 2 ^ as.length
  | [], _ => Nat.le_refl _
  | a :: as, ⟨ha, hp⟩ => by
    show 3 ^ (as.length + 1) ≤ 3 ^ as.length + 2 ^ a * C as + 2 ^ (as.length + 1)
    have ih := C_lower hp
    have h2 : 2 ≤ 2 ^ a := Nat.pow_le_pow_right (show 2 > 0 by decide) ha
    rw [Nat.pow_succ, Nat.pow_succ, show 3 ^ as.length * 3 = 3 ^ as.length + 3 ^ as.length * 2 from
      by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_one, Nat.add_assoc], Nat.add_assoc]
    apply Nat.add_le_add_left
    calc 3 ^ as.length * 2 ≤ (C as + 2 ^ as.length) * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 * C as + 2 ^ as.length * 2 := by rw [addMul, Nat.mul_comm (C as)]
      _ ≤ 2 ^ a * C as + 2 ^ as.length * 2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) _

/-- **Sandwich lower bound on cycles**: `3^k - 2^k ≤ (2^S - 3^k) * x_0`, additive form. -/
theorem cycle_lower {x : Nat} {as : List Nat} (h : Chain x as x) (hne : as ≠ []) :
    3 ^ as.length ≤ (2 ^ S as - 3 ^ as.length) * x + 2 ^ as.length := by
  rw [bohm_sontacchi h hne]; exact C_lower (chain_allPos h)


/-! ## 5. Small Bool toolkit (axiom-free soundness lemmas) -/

theorem andTrue {b c : Bool} (h : (b && c) = true) : b = true ∧ c = true := by
  cases b with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

theorem orTrue {b c : Bool} (h : (b || c) = true) : b = true ∨ c = true := by
  cases b with
  | false => exact Or.inr h
  | true => exact Or.inl rfl

theorem subPos {a b : Nat} (h : a < b) : 0 < b - a := by
  cases hd : b - a with
  | succ d => exact Nat.succ_pos d
  | zero =>
    have e := addSubOfLe (Nat.le_of_lt h)
    rw [hd, Nat.add_zero] at e
    rw [e] at h; exact absurd h (Nat.lt_irrefl _)

theorem leSubOfAddLe {a s B : Nat} (h : a + s ≤ B) : s ≤ B - a := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd, Nat.add_assoc, addSubSelf]; exact Nat.le_add_right _ _

/-- `allUpTo n f = f n && ... && f 1` -/
def allUpTo (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f (n + 1) && allUpTo f n

theorem allUpTo_sound {f : Nat → Bool} : ∀ {n a : Nat}, allUpTo f n = true → 1 ≤ a → a ≤ n → f a = true
  | 0, _, _, ha, hn => absurd (Nat.le_trans ha hn) (by decide)
  | n + 1, a, h, ha, hn => by
    have h' := andTrue h
    cases Nat.eq_or_lt_of_le hn with
    | inl e => rw [e]; exact h'.1
    | inr l => exact allUpTo_sound h'.2 ha (Nat.le_of_lt_succ l)

/-- check `P` on every list of length `k` with entries `≥ 1` and total `≤ B` -/
def forallComp : (List Nat → Bool) → Nat → Nat → Bool
  | P, 0, _ => P []
  | P, k + 1, B => allUpTo (fun a => forallComp (fun as => P (a :: as)) k (B - a)) B

theorem forallComp_sound : ∀ {k : Nat} {P : List Nat → Bool} {B : Nat} {as : List Nat},
    forallComp P k B = true → as.length = k → AllPos as → S as ≤ B → P as = true
  | 0, _, _, [], h, _, _, _ => h
  | k + 1, P, B, a :: as, h, hl, ⟨ha, hp⟩, hS => by
    have hS' : a + S as ≤ B := hS
    have h1 := allUpTo_sound h ha (Nat.le_trans (Nat.le_add_right a (S as)) hS')
    exact forallComp_sound (P := fun as => P (a :: as)) h1 (Nat.succ.inj hl) hp (leSubOfAddLe hS')

/-! ## 6. Unconditional small-length non-existence -/

/-- Bool certificate for one parity vector of length `k`: either `2^S ≤ 3^k`, or
`(2^S - 3^k) ∤ C(a)`, or `C(a) = 2^S - 3^k` (which forces `x_0 = 1`). -/
def cert (k : Nat) (as : List Nat) : Bool :=
  Nat.ble (2 ^ S as) (3 ^ k) || !(Nat.beq (C as % (2 ^ S as - 3 ^ k)) 0) ||
    Nat.beq (C as) (2 ^ S as - 3 ^ k)

/-- **Reduction theorem**: if the finite certificate for length `k` passes, every positive
odd cycle with `k ≥ 1` odd steps is the trivial cycle `x_0 = 1`. -/
theorem no_cycle_of_cert {k x : Nat} {as : List Nat} (hc : forallComp (cert k) k (2 * k) = true)
    (h : Chain x as x) (hl : as.length = k) (hk : 1 ≤ k) : x = 1 := by
  have hne : as ≠ [] := by
    intro e; rw [e] at hl; rw [← hl] at hk; exact absurd hk (by decide)
  have hS := cycle_S_le h hne
  rw [hl] at hS
  have hcert := forallComp_sound hc hl (chain_allPos h) hS
  have hlt := cycle_pow_lt h hne
  have hbs := bohm_sontacchi h hne
  rw [hl] at hlt hbs
  have hD := subPos hlt
  rcases orTrue hcert with h12 | h3
  · rcases orTrue h12 with h1 | h2
    · exact absurd (Nat.le_of_ble_eq_true h1) (Nat.not_le_of_lt hlt)
    · have hm := modZeroOfMulEq hD hbs
      cases hb : Nat.beq (C as % (2 ^ S as - 3 ^ k)) 0 with
      | true => rw [hb] at h2; exact Bool.noConfusion h2
      | false => exact absurd hm (Nat.ne_of_beq_eq_false hb)
  · have e := Nat.eq_of_beq_eq_true h3
    rw [e, ← Nat.mul_one (2 ^ S as - 3 ^ k)] at hbs
    rw [Nat.mul_one] at hbs
    exact Nat.eq_of_mul_eq_mul_left hD (hbs.trans (Nat.mul_one _).symm)

theorem cert1 : forallComp (cert 1) 1 2 = true := by decide +kernel
theorem cert2 : forallComp (cert 2) 2 4 = true := by decide +kernel
theorem cert3 : forallComp (cert 3) 3 6 = true := by decide +kernel
theorem cert4 : forallComp (cert 4) 4 8 = true := by decide +kernel
theorem cert5 : forallComp (cert 5) 5 10 = true := by decide +kernel
theorem cert6 : forallComp (cert 6) 6 12 = true := by decide +kernel
theorem cert7 : forallComp (cert 7) 7 14 = true := by decide +kernel
theorem cert8 : forallComp (cert 8) 8 16 = true := by decide +kernel

/-! ## 7. Steiner 1-circuits: `a = (1, 1, ..., 1, b)`, i.e. `A_i = i` for `i < k` -/

/-- the 1-circuit parity vector with `k = m + 1` odd steps and final halving count `b` -/
def circuit1 : Nat → Nat → List Nat
  | 0, b => [b]
  | m + 1, b => 1 :: circuit1 m b

theorem circuit1_length : ∀ (m b : Nat), (circuit1 m b).length = m + 1
  | 0, _ => rfl
  | m + 1, b => congrArg Nat.succ (circuit1_length m b)

theorem circuit1_S : ∀ (m b : Nat), S (circuit1 m b) = m + b
  | 0, b => (Nat.zero_add b).symm
  | m + 1, b => by
    show 1 + S (circuit1 m b) = m + 1 + b
    rw [circuit1_S, Nat.add_comm 1, Nat.add_right_comm]

/-- the 1-circuit numerator is exactly `3^k - 2^k` (lower sandwich attained) -/
theorem C_circuit1 : ∀ (m b : Nat), C (circuit1 m b) + 2 ^ (m + 1) = 3 ^ (m + 1)
  | 0, _ => rfl
  | m + 1, b => by
    show 3 ^ (circuit1 m b).length + 2 ^ 1 * C (circuit1 m b) + 2 ^ (m + 1) * 2 = 3 ^ (m + 1) * 3
    rw [circuit1_length, ← C_circuit1 m b]
    generalize C (circuit1 m b) = c
    generalize 2 ^ (m + 1) = p
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.left_distrib, Nat.mul_one, addMul,
      Nat.add_comm (c * 2 + p * 2), ← Nat.add_assoc, show 2 ^ 1 * c = c * 2 from Nat.mul_comm 2 c]

theorem circuit1_ne_nil (m b : Nat) : circuit1 m b ≠ [] := by
  cases m with
  | zero => exact fun e => nomatch e
  | succ m => exact fun e => nomatch e

/-- **Steiner 1-circuit obstruction** (all `k`): a positive odd 1-circuit cycle satisfies
`(2^S - 3^k) * x_0 = 3^k - 2^k`, hence `(2^S - 3^k) ∣ (3^k - 2^k)` and `2^S + 2^k ≤ 2 * 3^k`. -/
theorem steiner_one_circuit {x m b : Nat} (h : Chain x (circuit1 m b) x) :
    (2 ^ (m + b) - 3 ^ (m + 1)) * x + 2 ^ (m + 1) = 3 ^ (m + 1) ∧
    (2 ^ (m + b) - 3 ^ (m + 1)) ∣ (3 ^ (m + 1) - 2 ^ (m + 1)) ∧
    2 ^ (m + b) + 2 ^ (m + 1) ≤ 2 * 3 ^ (m + 1) := by
  have hne := circuit1_ne_nil m b
  have hbs := bohm_sontacchi h hne
  have hlt := cycle_pow_lt h hne
  rw [circuit1_S, circuit1_length] at hbs hlt
  have e1 : (2 ^ (m + b) - 3 ^ (m + 1)) * x + 2 ^ (m + 1) = 3 ^ (m + 1) := by
    rw [hbs]; exact C_circuit1 m b
  have hx : 1 ≤ x := chain_x_pos h hne
  refine ⟨e1, ⟨x, ?_⟩, ?_⟩
  · exact subEqOfEqAdd ((Nat.add_comm _ _).trans e1).symm
  · have hDle : 2 ^ (m + b) - 3 ^ (m + 1) ≤ (2 ^ (m + b) - 3 ^ (m + 1)) * x :=
      Nat.le_mul_of_pos_right _ hx
    calc 2 ^ (m + b) + 2 ^ (m + 1)
        = (2 ^ (m + b) - 3 ^ (m + 1)) + 3 ^ (m + 1) + 2 ^ (m + 1) := by
          rw [Nat.add_comm (2 ^ (m + b) - 3 ^ (m + 1)), addSubOfLe (Nat.le_of_lt hlt)]
      _ ≤ (2 ^ (m + b) - 3 ^ (m + 1)) * x + 3 ^ (m + 1) + 2 ^ (m + 1) :=
          Nat.add_le_add_right (Nat.add_le_add_right hDle _) _
      _ = 3 ^ (m + 1) + 3 ^ (m + 1) := by rw [Nat.add_right_comm, e1]
      _ = 2 * 3 ^ (m + 1) := (Nat.two_mul _).symm

/-- finite exact table: for `1 ≤ k ≤ 64` and every `S ≤ 2k`, `(2^S - 3^k) ∤ (3^k - 2^k)`
unless `2^S ≤ 3^k` or `(k, S) = (1, 2)` -/
theorem steiner_table : ∀ m, m < 64 → ∀ b, b < 2 * m + 3 →
    2 ^ (m + b) ≤ 3 ^ (m + 1) ∨ (3 ^ (m + 1) - 2 ^ (m + 1)) % (2 ^ (m + b) - 3 ^ (m + 1)) ≠ 0 ∨
    (m = 0 ∧ b = 2) := by decide +kernel

/-- **Steiner 1-circuit uniqueness for `1 ≤ k ≤ 64`** (unconditional in `x_0` and `S`):
the only positive odd 1-circuit cycle is the trivial cycle `1 -> 4 -> 2 -> 1`
(`k = 1`, `S = 2`, `x_0 = 1`). -/
theorem steiner_trivial {x m b : Nat} (h : Chain x (circuit1 m b) x) (hm : m < 64) :
    x = 1 ∧ m = 0 ∧ b = 2 := by
  have hne := circuit1_ne_nil m b
  have hS := cycle_S_le h hne
  rw [circuit1_S, circuit1_length] at hS
  have hb : b < 2 * m + 3 :=
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left b m) hS)
  have hlt := cycle_pow_lt h hne
  rw [circuit1_S, circuit1_length] at hlt
  obtain ⟨e1, ⟨y, hy⟩, _⟩ := steiner_one_circuit h
  rcases steiner_table m hm b hb with h1 | h2 | ⟨rfl, rfl⟩
  · exact absurd h1 (Nat.not_le_of_lt hlt)
  · have e2 : (2 ^ (m + b) - 3 ^ (m + 1)) * x = 3 ^ (m + 1) - 2 ^ (m + 1) :=
      (subEqOfEqAdd ((Nat.add_comm _ _).trans e1).symm).symm
    exact absurd (modZeroOfMulEq (subPos hlt) e2) h2
  · refine ⟨?_, rfl, rfl⟩
    have e4 : 1 * x + 2 = 1 + 2 := e1
    rw [Nat.one_mul, Nat.add_comm x 2, Nat.add_comm 1 2] at e4
    exact addLeftCancel e4

/-! ## 8. 2-adic / 3-adic invariants -/

theorem pow2_mod3 : ∀ s : Nat, ∃ t, 2 ^ s = 3 * t + 1 ∨ 2 ^ s = 3 * t + 2
  | 0 => ⟨0, Or.inl rfl⟩
  | s + 1 => by
    obtain ⟨t, ht | ht⟩ := pow2_mod3 s
    · exact ⟨t * 2, Or.inr (by rw [Nat.pow_succ, ht, addMul, mulAssoc])⟩
    · exact ⟨t * 2 + 1, Or.inl (by rw [Nat.pow_succ, ht, addMul, mulAssoc, Nat.mul_succ]; rfl)⟩

theorem pow3_odd : ∀ k : Nat, ∃ r, 3 ^ k = 2 * r + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨r, hr⟩ := pow3_odd k
    refine ⟨r * 3 + 1, ?_⟩
    rw [Nat.pow_succ, hr, addMul, Nat.one_mul, mulAssoc, Nat.left_distrib, Nat.mul_one]

/-- **Coprimality to 6**: for `k ≥ 1`, `S ≥ 1`, `3^k < 2^S`, the cycle denominator
`D = 2^S - 3^k` satisfies `2 ∤ D` and `3 ∤ D` (equivalently `gcd(D, 6) = 1`). -/
theorem denom_coprime_six {s j : Nat} (h : 3 ^ (j + 1) < 2 ^ (s + 1)) :
    ¬ 2 ∣ (2 ^ (s + 1) - 3 ^ (j + 1)) ∧ ¬ 3 ∣ (2 ^ (s + 1) - 3 ^ (j + 1)) := by
  have e := addSubOfLe (Nat.le_of_lt h)
  constructor
  · intro ⟨m, hm⟩
    obtain ⟨r, hr⟩ := pow3_odd (j + 1)
    have e2 : 2 * (r + m) + 1 = 2 * 2 ^ s := by
      rw [Nat.left_distrib, Nat.add_right_comm, ← hr, ← hm, e, Nat.pow_succ, Nat.mul_comm]
    exact twoMulNeOdd _ _ e2.symm
  · intro ⟨m, hm⟩
    have e2 : 3 * (m + 3 ^ j) = 2 ^ (s + 1) := by
      rw [Nat.left_distrib, ← hm, Nat.mul_comm 3 (3 ^ j), ← Nat.pow_succ, Nat.add_comm, e]
    obtain ⟨t, ht | ht⟩ := pow2_mod3 (s + 1)
    · rw [ht] at e2; exact (threeMulNe _ _).1 e2
    · rw [ht] at e2; exact (threeMulNe _ _).2 e2

/-- **3-adic invariant**: the target of any odd step is never divisible by 3; in particular no
element of a positive odd cycle is a multiple of 3. -/
theorem step_target_not_mul3 {x y a : Nat} (h : 3 * x + 1 = 2 ^ a * y) : ¬ 3 ∣ y := by
  intro ⟨m, hm⟩
  rw [hm, mulLeftComm] at h
  exact (threeMulNe _ _).1 h.symm

theorem evenOrOdd : ∀ n : Nat, ∃ s, n = 2 * s ∨ n = 2 * s + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => by
    obtain ⟨s, hs | hs⟩ := evenOrOdd n
    · exact ⟨s, Or.inr (by rw [hs])⟩
    · exact ⟨s + 1, Or.inl (by rw [hs, Nat.mul_succ])⟩

/-- **mod 4 constraint**: an odd step with exactly one halving starts at `x ≡ 3 (mod 4)`,
and an odd step with at least two halvings starts at `x ≡ 1 (mod 4)`. -/
theorem step_mod4 {x y a : Nat} (hx : IsOdd x) (hy : IsOdd y) (h : 3 * x + 1 = 2 ^ a * y) :
    (a = 1 → ∃ s, x = 4 * s + 3) ∧ (2 ≤ a → ∃ s, x = 4 * s + 1) := by
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨r, rfl⟩ := hy
  have e : 3 * (2 * q + 1) + 1 = 2 * (3 * q + 2) := by
    rw [Nat.left_distrib, Nat.left_distrib, mulLeftComm]
  rw [e] at h
  obtain ⟨s, hs | hs⟩ := evenOrOdd q
  · -- q = 2s: then x = 4s+1 and 3q+2 = 2(3s+1) is even
    refine ⟨fun ha => ?_, fun _ => ⟨s, by rw [hs, ← mulAssoc]⟩⟩
    rw [ha, show (2 : Nat) ^ 1 = 2 from rfl] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
    rw [hs, mulLeftComm] at h'
    exact absurd h' (twoMulNeOdd (3 * s + 1) r)
  · -- q = 2s+1: then x = 4s+3 and 3q+2 = 2(3s+2)+1 is odd
    refine ⟨fun _ => ⟨s, by rw [hs, Nat.left_distrib, ← mulAssoc]⟩, fun ha => ?_⟩
    obtain ⟨c, hc⟩ := Nat.le.dest ha
    rw [← hc, powAdd, show (2 : Nat) ^ 2 = 2 * 2 from rfl, mulAssoc, mulAssoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
    have e5 : 3 * q + 2 = 2 * (3 * s + 2) + 1 := by
      rw [hs, Nat.left_distrib, Nat.mul_one, mulLeftComm, Nat.left_distrib]
    exact absurd (h'.symm.trans e5) (twoMulNeOdd _ _)

/-! ## 9. Faithfulness: `Chain` steps are genuine iterates of the standard Collatz map -/

def isOddB : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => isOddB n

def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

/-- the standard Collatz map: `n ↦ n / 2` for even `n`, `n ↦ 3n + 1` for odd `n` -/
def col (n : Nat) : Nat := bif isOddB n then 3 * n + 1 else half n

/-- `iter f n x = f^[n] x` -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_add (f : Nat → Nat) : ∀ (m n x : Nat), iter f (m + n) x = iter f n (iter f m x)
  | 0, n, x => by rw [Nat.zero_add]; rfl
  | m + 1, n, x => by rw [Nat.succ_add]; exact iter_add f m n (f x)

theorem isOddB_double : ∀ m : Nat, isOddB (2 * m) = false
  | 0 => rfl
  | m + 1 => show isOddB (2 * m + 2) = false from isOddB_double m

theorem isOddB_odd : ∀ q : Nat, isOddB (2 * q + 1) = true
  | 0 => rfl
  | q + 1 => show isOddB (2 * q + 1 + 2) = true from isOddB_odd q

theorem half_double : ∀ m : Nat, half (2 * m) = m
  | 0 => rfl
  | m + 1 => show half (2 * m + 2) = m + 1 from congrArg Nat.succ (half_double m)

theorem col_double (m : Nat) : col (2 * m) = m := by
  unfold col; rw [isOddB_double]; exact half_double m

theorem col_odd (q : Nat) : col (2 * q + 1) = 3 * (2 * q + 1) + 1 := by
  unfold col; rw [isOddB_odd]; rfl

theorem halve_iter : ∀ (a y : Nat), iter col a (2 ^ a * y) = y
  | 0, y => Nat.one_mul y
  | a + 1, y => by
    show iter col a (col (2 ^ (a + 1) * y)) = y
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, mulAssoc, col_double]
    exact halve_iter a y

/-- one accelerated step = `a + 1` iterations of the standard Collatz map -/
theorem step_iter {x y a : Nat} (hx : IsOdd x) (h : 3 * x + 1 = 2 ^ a * y) :
    iter col (a + 1) x = y := by
  obtain ⟨q, rfl⟩ := hx
  show iter col a (col (2 * q + 1)) = y
  rw [col_odd, h]; exact halve_iter a y

/-- **Faithfulness**: a `Chain` from `x` to `z` is `S + k` iterations of the Collatz map. -/
theorem chain_iter {x z : Nat} {as : List Nat} (h : Chain x as z) :
    iter col (S as + as.length) x = z := by
  induction h with
  | nil x => rfl
  | @cons x y z a as hx _ hs _ ih =>
    show iter col (a + S as + (as.length + 1)) x = z
    rw [show a + S as + (as.length + 1) = (a + 1) + (S as + as.length) by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm 1, Nat.add_comm 1 as.length],
      iter_add, step_iter hx hs]
    exact ih

/-- every `Chain` cycle is a genuine periodic orbit of the Collatz map, of period `S + k` -/
theorem cycle_periodic {x : Nat} {as : List Nat} (h : Chain x as x) :
    iter col (S as + as.length) x = x := chain_iter h

/-- the trivial cycle `1 -> 4 -> 2 -> 1` exists in the model (non-vacuity) -/
theorem trivial_cycle : Chain 1 [2] 1 := Chain.cons ⟨0, rfl⟩ ⟨0, rfl⟩ rfl (Chain.nil 1)

/-! ## 10. Headline small-length theorems -/

/-- **No non-trivial positive odd Collatz cycle with `k` odd steps, `1 ≤ k ≤ 8`.**
Unconditional over all `x_0 ≥ 1` and all `S`. -/
theorem no_nontrivial_cycle_le8 {x : Nat} {as : List Nat} (h : Chain x as x)
    (h1 : 1 ≤ as.length) (h8 : as.length ≤ 8) : x = 1 := by
  generalize hn : as.length = n at h1 h8
  match n, h1, h8 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => exact no_cycle_of_cert cert1 h hn (by decide)
  | 2, _, _ => exact no_cycle_of_cert cert2 h hn (by decide)
  | 3, _, _ => exact no_cycle_of_cert cert3 h hn (by decide)
  | 4, _, _ => exact no_cycle_of_cert cert4 h hn (by decide)
  | 5, _, _ => exact no_cycle_of_cert cert5 h hn (by decide)
  | 6, _, _ => exact no_cycle_of_cert cert6 h hn (by decide)
  | 7, _, _ => exact no_cycle_of_cert cert7 h hn (by decide)
  | 8, _, _ => exact no_cycle_of_cert cert8 h hn (by decide)
  | n + 9, _, h8 => exact absurd (Nat.le_trans (Nat.le_add_left 9 n) h8) (by decide)

theorem no_nontrivial_cycle_k1 {x : Nat} {as : List Nat} (h : Chain x as x) (hl : as.length = 1) :
    x = 1 := no_cycle_of_cert cert1 h hl (by decide)
theorem no_nontrivial_cycle_k2 {x : Nat} {as : List Nat} (h : Chain x as x) (hl : as.length = 2) :
    x = 1 := no_cycle_of_cert cert2 h hl (by decide)
theorem no_nontrivial_cycle_k3 {x : Nat} {as : List Nat} (h : Chain x as x) (hl : as.length = 3) :
    x = 1 := no_cycle_of_cert cert3 h hl (by decide)
theorem no_nontrivial_cycle_k4 {x : Nat} {as : List Nat} (h : Chain x as x) (hl : as.length = 4) :
    x = 1 := no_cycle_of_cert cert4 h hl (by decide)
theorem no_nontrivial_cycle_k5 {x : Nat} {as : List Nat} (h : Chain x as x) (hl : as.length = 5) :
    x = 1 := no_cycle_of_cert cert5 h hl (by decide)

/-- **Steiner `k = 1`**: the only positive odd cycle with one odd step is `1 -> 4 -> 2 -> 1`,
i.e. `x_0 = 1` and `S = 2`. -/
theorem steiner_k1 {x a : Nat} (h : Chain x [a] x) : x = 1 ∧ a = 2 := by
  have ⟨hx, hm, hb⟩ := steiner_trivial (m := 0) (b := a) h (by decide)
  exact ⟨hx, hb⟩

end CollatzCycle

/-! ## Axiom audit: every theorem is axiom-free -/

/-- info: 'CollatzCycle.mulAssoc' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.mulAssoc

/-- info: 'CollatzCycle.addMul' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.addMul

/-- info: 'CollatzCycle.mulLeftComm' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.mulLeftComm

/-- info: 'CollatzCycle.powAdd' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.powAdd

/-- info: 'CollatzCycle.powMul' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.powMul

/-- info: 'CollatzCycle.addLeftCancel' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.addLeftCancel

/-- info: 'CollatzCycle.addSubSelf' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.addSubSelf

/-- info: 'CollatzCycle.addSubOfLe' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.addSubOfLe

/-- info: 'CollatzCycle.subMul' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.subMul

/-- info: 'CollatzCycle.subEqOfEqAdd' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.subEqOfEqAdd

/-- info: 'CollatzCycle.powLtPowRight' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.powLtPowRight

/-- info: 'CollatzCycle.leOfPowLe' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.leOfPowLe

/-- info: 'CollatzCycle.twoMulNeOdd' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.twoMulNeOdd

/-- info: 'CollatzCycle.threeMulNe' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.threeMulNe

/-- info: 'CollatzCycle.goSpec' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.goSpec

/-- info: 'CollatzCycle.divModEq' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.divModEq

/-- info: 'CollatzCycle.modZeroOfMulEq' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.modZeroOfMulEq

/-- info: 'CollatzCycle.one_le_of_isOdd' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.one_le_of_isOdd

/-- info: 'CollatzCycle.step_exp_pos' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.step_exp_pos

/-- info: 'CollatzCycle.chain_allPos' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.chain_allPos

/-- info: 'CollatzCycle.chain_identity' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.chain_identity

/-- info: 'CollatzCycle.chain_x_pos' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.chain_x_pos

/-- info: 'CollatzCycle.C_pos_of_ne_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.C_pos_of_ne_nil

/-- info: 'CollatzCycle.cycle_pow_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cycle_pow_lt

/-- info: 'CollatzCycle.bohm_sontacchi' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.bohm_sontacchi

/-- info: 'CollatzCycle.chain_growth' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.chain_growth

/-- info: 'CollatzCycle.cycle_S_le' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cycle_S_le

/-- info: 'CollatzCycle.C_lower' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.C_lower

/-- info: 'CollatzCycle.cycle_lower' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cycle_lower

/-- info: 'CollatzCycle.andTrue' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.andTrue

/-- info: 'CollatzCycle.orTrue' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.orTrue

/-- info: 'CollatzCycle.subPos' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.subPos

/-- info: 'CollatzCycle.leSubOfAddLe' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.leSubOfAddLe

/-- info: 'CollatzCycle.allUpTo_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.allUpTo_sound

/-- info: 'CollatzCycle.forallComp_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.forallComp_sound

/-- info: 'CollatzCycle.no_cycle_of_cert' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.no_cycle_of_cert

/-- info: 'CollatzCycle.cert1' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cert1

/-- info: 'CollatzCycle.cert2' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cert2

/-- info: 'CollatzCycle.cert3' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cert3

/-- info: 'CollatzCycle.cert4' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cert4

/-- info: 'CollatzCycle.cert5' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cert5

/-- info: 'CollatzCycle.cert6' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cert6

/-- info: 'CollatzCycle.cert7' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cert7

/-- info: 'CollatzCycle.cert8' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cert8

/-- info: 'CollatzCycle.circuit1_length' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.circuit1_length

/-- info: 'CollatzCycle.circuit1_S' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.circuit1_S

/-- info: 'CollatzCycle.C_circuit1' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.C_circuit1

/-- info: 'CollatzCycle.circuit1_ne_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.circuit1_ne_nil

/-- info: 'CollatzCycle.steiner_one_circuit' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.steiner_one_circuit

/-- info: 'CollatzCycle.steiner_table' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.steiner_table

/-- info: 'CollatzCycle.steiner_trivial' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.steiner_trivial

/-- info: 'CollatzCycle.pow2_mod3' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.pow2_mod3

/-- info: 'CollatzCycle.pow3_odd' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.pow3_odd

/-- info: 'CollatzCycle.denom_coprime_six' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.denom_coprime_six

/-- info: 'CollatzCycle.step_target_not_mul3' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.step_target_not_mul3

/-- info: 'CollatzCycle.evenOrOdd' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.evenOrOdd

/-- info: 'CollatzCycle.step_mod4' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.step_mod4

/-- info: 'CollatzCycle.iter_add' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.iter_add

/-- info: 'CollatzCycle.isOddB_double' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.isOddB_double

/-- info: 'CollatzCycle.isOddB_odd' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.isOddB_odd

/-- info: 'CollatzCycle.half_double' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.half_double

/-- info: 'CollatzCycle.col_double' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.col_double

/-- info: 'CollatzCycle.col_odd' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.col_odd

/-- info: 'CollatzCycle.halve_iter' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.halve_iter

/-- info: 'CollatzCycle.step_iter' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.step_iter

/-- info: 'CollatzCycle.chain_iter' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.chain_iter

/-- info: 'CollatzCycle.cycle_periodic' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.cycle_periodic

/-- info: 'CollatzCycle.trivial_cycle' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.trivial_cycle

/-- info: 'CollatzCycle.no_nontrivial_cycle_le8' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.no_nontrivial_cycle_le8

/-- info: 'CollatzCycle.no_nontrivial_cycle_k1' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.no_nontrivial_cycle_k1

/-- info: 'CollatzCycle.no_nontrivial_cycle_k2' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.no_nontrivial_cycle_k2

/-- info: 'CollatzCycle.no_nontrivial_cycle_k3' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.no_nontrivial_cycle_k3

/-- info: 'CollatzCycle.no_nontrivial_cycle_k4' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.no_nontrivial_cycle_k4

/-- info: 'CollatzCycle.no_nontrivial_cycle_k5' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.no_nontrivial_cycle_k5

/-- info: 'CollatzCycle.steiner_k1' does not depend on any axioms -/
#guard_msgs in
#print axioms CollatzCycle.steiner_k1
