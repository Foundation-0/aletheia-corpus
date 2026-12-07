-- SPDX-License-Identifier: MIT
/-
Part B1: Formal power series (jets of every order) over RatQ, i.e. Q[[eps]].
Provides the commutative ring laws, exact lower-triangular inversion (jinv) of jets with
nonzero constant term, Horner evaluation of a polynomial on a jet (jevalPoly) with its
constant-term evaluation law, the formal derivative with Leibniz and power rules, the
formal exponential expJet c with D(exp(c eps)) = c exp(c eps), and the formal ratio
cancellation (d * U) * U^{-1} = d used as a model of a constant vertical shift.
Pure-Init Lean 4.36.0, axioms strictly within [propext, Quot.sound].
-/

import Strike3.RatQ

namespace Strike3.TaylorJets

open Strike3.RatQ

/-- An arbitrary-order formal jet over Q: coefficients a(k) of eps^k for all k : Nat. -/
abbrev Jet := Nat → RatQ

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

def jzero : Jet := fun _ => 0
def jone : Jet := fun k => if k = 0 then 1 else 0
def jconst (c : RatQ) : Jet := fun k => if k = 0 then c else 0
def jvar : Jet := fun k => if k = 1 then 1 else 0
def jseed (x0 : RatQ) : Jet := fun k => if k = 0 then x0 else if k = 1 then 1 else 0

def jadd (a b : Jet) : Jet := fun k => a k + b k
def jneg (a : Jet) : Jet := fun k => -a k
def jsub (a b : Jet) : Jet := fun k => a k - b k
def jscale (c : RatQ) (a : Jet) : Jet := fun k => c * a k

/-- Arbitrary-order Cauchy product of formal jets. -/
def jmul (a b : Jet) : Jet := fun k =>
  RatQ.sumNat (k + 1) (fun j => a j * b (k - j))

def jpow (a : Jet) : Nat → Jet
  | 0 => jone
  | n + 1 => jmul (jpow a n) a

/-- Formal jet derivative: (D a)_k = (k + 1) * a_{k+1}. -/
def jderiv (a : Jet) : Jet := fun k =>
  RatQ.ofNat (k + 1) * a (k + 1)

/-- Horner evaluation of a polynomial (lowest-degree coefficient first) on an arbitrary-order jet. -/
def jevalPoly : List RatQ → Jet → Jet
  | [], _ => jzero
  | c :: cs, a => jadd (jconst c) (jmul a (jevalPoly cs a))

/-- Scalar polynomial evaluation over RatQ (matching jevalPoly at k = 0). -/
def evalPolyRat : List RatQ → RatQ → RatQ
  | [], _ => 0
  | c :: cs, x => c + x * evalPolyRat cs x

-- Helper summation lemmas for Cauchy product laws
private theorem sumNat_succ_shift (n : Nat) (f : Nat → RatQ) :
    RatQ.sumNat (n + 1) f = f 0 + RatQ.sumNat n (fun k => f (k + 1)) := by
  induction n with
  | zero =>
    rw [RatQ.sumNat_succ, RatQ.sumNat_zero, RatQ.sumNat_zero, RatQ.zero_add, RatQ.add_zero]
  | succ m ih =>
    rw [RatQ.sumNat_succ, ih, RatQ.sumNat_succ, RatQ.add_assoc]

private theorem sumNat_rev (n : Nat) (f : Nat → RatQ) :
    RatQ.sumNat n (fun j => f (n - 1 - j)) = RatQ.sumNat n f := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [RatQ.sumNat_succ]
    have hlast : m + 1 - 1 - m = 0 := by omega
    rw [hlast]
    have hprev : RatQ.sumNat m (fun j => f (m + 1 - 1 - j)) =
        RatQ.sumNat m (fun j => f (m - 1 - j + 1)) := by
      apply RatQ.sumNat_congr
      intro j hj
      have : m + 1 - 1 - j = m - 1 - j + 1 := by omega
      rw [this]
    rw [hprev, ih (fun k => f (k + 1)), RatQ.add_comm, ← sumNat_succ_shift]

private theorem sumNat_tri_swap (k : Nat) (g : Nat → Nat → RatQ) :
    RatQ.sumNat (k + 1) (fun r => RatQ.sumNat (r + 1) (fun i => g i (r - i))) =
      RatQ.sumNat (k + 1) (fun i => RatQ.sumNat (k + 1 - i) (fun j => g i j)) := by
  induction k with
  | zero =>
    simp only [RatQ.sumNat_succ, RatQ.sumNat_zero, RatQ.zero_add, Nat.sub_zero]
  | succ m ih =>
    rw [RatQ.sumNat_succ (m + 1) (fun r => RatQ.sumNat (r + 1) (fun i => g i (r - i))), ih]
    rw [RatQ.sumNat_succ (m + 1) (fun i => g i (m + 1 - i))]
    have h0 : m + 1 - (m + 1) = 0 := by omega
    rw [h0]
    rw [RatQ.sumNat_succ (m + 1) (fun i => RatQ.sumNat (m + 1 + 1 - i) (fun j => g i j))]
    have hdiag : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hdiag, RatQ.sumNat_succ 0, RatQ.sumNat_zero, RatQ.zero_add]
    rw [← RatQ.add_assoc]
    congr 1
    rw [← RatQ.sumNat_add]
    apply RatQ.sumNat_congr
    intro i hi
    have hsub : m + 1 + 1 - i = (m + 1 - i) + 1 := by omega
    rw [hsub, RatQ.sumNat_succ]

-- Commutative ring laws for arbitrary-order jets (as full Jet equalities!)
theorem jadd_comm (a b : Jet) : jadd a b = jadd b a :=
  funext fun k => RatQ.add_comm (a k) (b k)

theorem jadd_assoc (a b c : Jet) : jadd (jadd a b) c = jadd a (jadd b c) :=
  funext fun k => RatQ.add_assoc (a k) (b k) (c k)

theorem jzero_add (a : Jet) : jadd jzero a = a :=
  funext fun k => RatQ.zero_add (a k)

theorem jadd_neg (a : Jet) : jadd a (jneg a) = jzero :=
  funext fun k => RatQ.add_neg_cancel (a k)

theorem jmul_comm (a b : Jet) : jmul a b = jmul b a := by
  funext k
  unfold jmul
  rw [← sumNat_rev (k + 1) (fun j => a j * b (k - j))]
  apply RatQ.sumNat_congr
  intro j hj
  have h1 : k + 1 - 1 - j = k - j := by omega
  have h2 : k - (k - j) = j := by omega
  rw [h1, h2, RatQ.mul_comm]

theorem jmul_add (a b c : Jet) : jmul a (jadd b c) = jadd (jmul a b) (jmul a c) := by
  funext k
  unfold jmul jadd
  rw [← RatQ.sumNat_add]
  exact RatQ.sumNat_congr (fun j _ => RatQ.mul_add (a j) (b (k - j)) (c (k - j)))

theorem jadd_mul (a b c : Jet) : jmul (jadd a b) c = jadd (jmul a c) (jmul b c) := by
  rw [jmul_comm, jmul_add, jmul_comm c a, jmul_comm c b]

theorem jmul_scale_left (c : RatQ) (a b : Jet) : jmul (jscale c a) b = jscale c (jmul a b) := by
  funext k
  unfold jmul jscale
  rw [← RatQ.sumNat_mul_left]
  exact RatQ.sumNat_congr (fun j _ => RatQ.mul_assoc c (a j) (b (k - j)))

theorem jmul_scale_right (c : RatQ) (a b : Jet) : jmul a (jscale c b) = jscale c (jmul a b) := by
  rw [jmul_comm, jmul_scale_left, jmul_comm]

theorem jconst_mul (c : RatQ) (a : Jet) : jmul (jconst c) a = jscale c a := by
  funext k
  unfold jmul jconst jscale
  rw [sumNat_succ_shift]
  simp only [Nat.sub_zero, ite_true]
  have hrest : RatQ.sumNat k (fun j => (if j + 1 = 0 then c else 0) * a (k - (j + 1))) = 0 := by
    have h0 : RatQ.sumNat k (fun j => (if j + 1 = 0 then c else 0) * a (k - (j + 1))) =
        RatQ.sumNat k (fun _ => (0 : RatQ)) := by
      apply RatQ.sumNat_congr
      intro j _
      simp [RatQ.zero_mul]
    rw [h0, RatQ.sumNat_const, RatQ.mul_zero]
  rw [hrest, RatQ.add_zero]

theorem jone_mul (a : Jet) : jmul jone a = a := by
  funext k
  have h := congrFun (jconst_mul 1 a) k
  unfold jone jconst jscale at *
  rwa [RatQ.one_mul] at h

theorem jmul_one (a : Jet) : jmul a jone = a := by
  rw [jmul_comm, jone_mul]

/-- Exact all-order associativity of Cauchy jet multiplication: (a * b) * c = a * (b * c). -/
theorem jmul_assoc (a b c : Jet) : jmul (jmul a b) c = jmul a (jmul b c) := by
  funext k
  unfold jmul
  have hL : RatQ.sumNat (k + 1) (fun r => RatQ.sumNat (r + 1) (fun i => a i * b (r - i)) * c (k - r)) =
      RatQ.sumNat (k + 1) (fun r => RatQ.sumNat (r + 1) (fun i => a i * (b (r - i) * c (k - r)))) := by
    apply RatQ.sumNat_congr
    intro r _
    rw [← RatQ.sumNat_mul_right]
    exact RatQ.sumNat_congr (fun i _ => RatQ.mul_assoc (a i) (b (r - i)) (c (k - r)))
  rw [hL]
  have hG : RatQ.sumNat (k + 1) (fun r => RatQ.sumNat (r + 1) (fun i => a i * (b (r - i) * c (k - r)))) =
      RatQ.sumNat (k + 1) (fun r => RatQ.sumNat (r + 1) (fun i => a i * (b (r - i) * c (k - (i + (r - i)))))) := by
    apply RatQ.sumNat_congr
    intro r _
    apply RatQ.sumNat_congr
    intro i hi
    have : i + (r - i) = r := by omega
    rw [this]
  rw [hG, sumNat_tri_swap k (fun i j => a i * (b j * c (k - (i + j))))]
  apply RatQ.sumNat_congr
  intro i hi
  rw [RatQ.sumNat_mul_left]
  have hsub : k + 1 - i = (k - i) + 1 := by omega
  rw [hsub]
  congr 1
  apply RatQ.sumNat_congr
  intro j hj
  have : k - (i + j) = k - i - j := by omega
  rw [this]

/-! ### Exact Arbitrary-Order Triangular Jet Inversion (Reciprocal in Q[[eps]]) -/

/-- Auxiliary bounded sum over Fin n (structurally decreasing for well-founded recursion). -/
def sumFin : (n : Nat) → (Fin n → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_eq_sumNat (n : Nat) (f : Nat → RatQ) :
    sumFin n (fun i => f i.val) = RatQ.sumNat n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumFin
    rw [RatQ.sumNat_succ, ih]

/-- Arbitrary-order lower-triangular jet inverse:
    (jinv a)_0 = a_0^{-1},
    (jinv a)_{k+1} = -a_0^{-1} * sum_{j=0}^{k} a_{k+1-j} * (jinv a)_j. -/
def jinv (a : Jet) : Nat → RatQ
  | 0 => RatQ.inv (a 0)
  | k + 1 => -(RatQ.inv (a 0)) * sumFin (k + 1) (fun j => a (k + 1 - j.val) * jinv a j.val)

theorem jinv_zero (a : Jet) : jinv a 0 = RatQ.inv (a 0) := by
  simp [jinv]

theorem jinv_succ (a : Jet) (k : Nat) :
    jinv a (k + 1) = -(RatQ.inv (a 0)) * RatQ.sumNat (k + 1) (fun j => a (k + 1 - j) * jinv a j) := by
  conv => lhs; unfold jinv
  rw [sumFin_eq_sumNat (k + 1) (fun j => a (k + 1 - j) * jinv a j)]

/-- Exact triangular jet inversion:
    For ANY jet a with a(0) != 0, a * jinv a = jone identically at ALL orders k : Nat. -/
theorem jmul_jinv (a : Jet) (ha0 : a 0 ≠ 0) : jmul a (jinv a) = jone := by
  funext k
  cases k with
  | zero =>
    unfold jmul jone
    rw [RatQ.sumNat_succ, RatQ.sumNat_zero, RatQ.zero_add]
    simp only [Nat.sub_zero, ite_true]
    rw [jinv_zero, RatQ.mul_inv_cancel ha0]
  | succ m =>
    unfold jmul jone
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hne, ite_false]
    rw [sumNat_succ_shift (m + 1)]
    simp only [Nat.sub_zero]
    rw [jinv_succ a m]
    have hshift : RatQ.sumNat (m + 1) (fun j => a (j + 1) * jinv a (m + 1 - (j + 1))) =
        RatQ.sumNat (m + 1) (fun j => a (m + 1 - j) * jinv a j) := by
      rw [← sumNat_rev (m + 1) (fun j => a (m + 1 - j) * jinv a j)]
      apply RatQ.sumNat_congr
      intro j hj
      have h1 : m + 1 - 1 - j = m - j := by omega
      have h2 : m + 1 - (m - j) = j + 1 := by omega
      have h3 : m + 1 - (j + 1) = m - j := by omega
      rw [h1, h2, h3]
    rw [hshift]
    rw [RatQ.neg_mul, RatQ.mul_neg, ← RatQ.mul_assoc, RatQ.mul_inv_cancel ha0,
        RatQ.one_mul, RatQ.neg_add_cancel]

/-- Exact uniqueness of arbitrary-order jet inverse: any right inverse b equals jinv a identically. -/
theorem jinv_unique (a b : Jet) (ha0 : a 0 ≠ 0) (hb : jmul a b = jone) :
    b = jinv a := by
  calc b = jmul jone b := (jone_mul b).symm
    _ = jmul (jmul a (jinv a)) b := by rw [jmul_jinv a ha0]
    _ = jmul (jmul (jinv a) a) b := by rw [jmul_comm a (jinv a)]
    _ = jmul (jinv a) (jmul a b) := jmul_assoc (jinv a) a b
    _ = jmul (jinv a) jone := by rw [hb]
    _ = jinv a := jmul_one (jinv a)

/-! ### Formal Jet Calculus: Polynomial Composition & All-Order Leibniz / Power Rules -/

/-- Constant-term evaluation law for Horner evaluation on jets: the eps^0 coefficient of
    jevalPoly cs a is the ordinary rational polynomial evaluated at the constant term a 0.
    (Higher coefficients are not described by this theorem.) -/
theorem jevalPoly_coeff0 (cs : List RatQ) (a : Jet) :
    jevalPoly cs a 0 = evalPolyRat cs (a 0) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold jevalPoly evalPolyRat jadd jconst jmul
    rw [RatQ.sumNat_succ, RatQ.sumNat_zero, RatQ.zero_add]
    simp only [Nat.sub_zero, ite_true, ih]

/-- Formal Leibniz rule for jets:
    D(a * b) = D(a) * b + a * D(b) at ALL orders k : Nat. -/
theorem jderiv_jmul (a b : Jet) :
    jderiv (jmul a b) = jadd (jmul (jderiv a) b) (jmul a (jderiv b)) := by
  funext k
  unfold jderiv jadd jmul
  rw [← RatQ.sumNat_mul_left]
  have hsplit : RatQ.sumNat (k + 2) (fun j => RatQ.ofNat (k + 1) * (a j * b (k + 1 - j))) =
      RatQ.sumNat (k + 2) (fun j => RatQ.ofNat j * a j * b (k + 1 - j)) +
      RatQ.sumNat (k + 2) (fun j => a j * (RatQ.ofNat (k + 1 - j) * b (k + 1 - j))) := by
    rw [← RatQ.sumNat_add]
    apply RatQ.sumNat_congr
    intro j hj
    have hsum : RatQ.ofNat (k + 1) = RatQ.ofNat j + RatQ.ofNat (k + 1 - j) := by
      rw [← RatQ.ofNat_add]
      have : j + (k + 1 - j) = k + 1 := by omega
      rw [this]
    rw [hsum, RatQ.add_mul]
    congr 1
    · rw [← RatQ.mul_assoc]
    · rw [← RatQ.mul_assoc, RatQ.mul_comm (RatQ.ofNat (k + 1 - j)) (a j), RatQ.mul_assoc]
  rw [hsplit]
  congr 1
  · rw [sumNat_succ_shift (k + 1)]
    have h0 : RatQ.ofNat 0 * a 0 * b (k + 1 - 0) = 0 := by
      rw [RatQ.ofNat_zero, RatQ.zero_mul, RatQ.zero_mul]
    rw [h0, RatQ.zero_add]
    apply RatQ.sumNat_congr
    intro j _
    have hsub : k + 1 - (j + 1) = k - j := by omega
    rw [hsub]
  · rw [RatQ.sumNat_succ (k + 1)]
    have hlast : a (k + 1) * (RatQ.ofNat (k + 1 - (k + 1)) * b (k + 1 - (k + 1))) = 0 := by
      have : k + 1 - (k + 1) = 0 := by omega
      rw [this, RatQ.ofNat_zero, RatQ.zero_mul, RatQ.mul_zero]
    rw [hlast, RatQ.add_zero]
    apply RatQ.sumNat_congr
    intro j hj
    have hsub : k + 1 - j = (k - j) + 1 := by omega
    rw [hsub]

/-- All-order formal jet power rule: D(a^{n+1}) = (n+1) * (a^n * D(a)). -/
theorem jderiv_jpow (a : Jet) (n : Nat) :
    jderiv (jpow a (n + 1)) = jscale (RatQ.ofNat (n + 1)) (jmul (jpow a n) (jderiv a)) := by
  induction n with
  | zero =>
    change jderiv (jmul jone a) = jscale (RatQ.ofNat 1) (jmul jone (jderiv a))
    rw [jone_mul, jone_mul]
    funext k
    unfold jscale
    rw [RatQ.ofNat_one, RatQ.one_mul]
  | succ m ih =>
    change jderiv (jmul (jpow a (m + 1)) a) = _
    rw [jderiv_jmul (jpow a (m + 1)) a, ih, jmul_scale_left]
    have hreassoc : jmul (jmul (jpow a m) (jderiv a)) a = jmul (jpow a (m + 1)) (jderiv a) := by
      change jmul (jmul (jpow a m) (jderiv a)) a = jmul (jmul (jpow a m) a) (jderiv a)
      rw [jmul_assoc, jmul_comm (jderiv a) a, ← jmul_assoc]
    rw [hreassoc]
    funext k
    unfold jadd jscale
    calc RatQ.ofNat (m + 1) * jmul (jpow a (m + 1)) (jderiv a) k +
          jmul (jpow a (m + 1)) (jderiv a) k
        = RatQ.ofNat (m + 1) * jmul (jpow a (m + 1)) (jderiv a) k +
          1 * jmul (jpow a (m + 1)) (jderiv a) k := by rw [RatQ.one_mul]
      _ = (RatQ.ofNat (m + 1) + 1) * jmul (jpow a (m + 1)) (jderiv a) k :=
          (RatQ.add_mul _ _ _).symm
      _ = RatQ.ofNat (m + 2) * jmul (jpow a (m + 1)) (jderiv a) k := by
          rw [← RatQ.ofNat_one, ← RatQ.ofNat_add]

/-! ### Formal Exponential Jet and Formal Ratio Cancellation -/

/-- Formal exponential jet exp(c * eps) = sum_{j>=0} (c^j / j!) eps^j over RatQ. -/
def expJet (c : RatQ) : Jet := fun j =>
  (c ^ j) / RatQ.ofNat (fact j)

theorem expJet_zero (c : RatQ) : expJet c 0 = 1 := by
  unfold expJet fact
  rw [RatQ.pow_zero, RatQ.ofNat_one, RatQ.div_one]

/-- Formal derivative of the exponential jet, proved coefficientwise from the factorial
    recursion (k+1)! = (k+1) * k!:  D(exp(c eps)) = c * exp(c eps) at every order. -/
theorem jderiv_expJet (c : RatQ) : jderiv (expJet c) = jscale c (expJet c) := by
  funext k
  unfold jderiv expJet jscale
  have hk_pos : (0 : RatQ) < RatQ.ofNat (k + 1) := RatQ.ofNat_pos (Nat.succ_pos k)
  have hk_ne : RatQ.ofNat (k + 1) ≠ 0 := RatQ.ne_of_gt hk_pos
  have hf_ne : RatQ.ofNat (fact k) ≠ 0 := RatQ.ne_of_gt (RatQ.ofNat_pos (fact_pos k))
  have hfact : RatQ.ofNat (fact (k + 1)) = RatQ.ofNat (k + 1) * RatQ.ofNat (fact k) := by
    show RatQ.ofNat ((k + 1) * fact k) = _
    rw [RatQ.ofNat_mul]
  rw [hfact, RatQ.pow_succ, RatQ.mul_comm (c ^ k) c, RatQ.mul_div_assoc,
      RatQ.mul_comm (RatQ.ofNat (k + 1)) (c * c ^ k),
      RatQ.mul_comm (RatQ.ofNat (k + 1)) (RatQ.ofNat (fact k)),
      ← RatQ.div_mul_div (c * c ^ k) (RatQ.ofNat (fact k)) (RatQ.ofNat (k + 1)) (RatQ.ofNat (k + 1))
        hf_ne hk_ne,
      RatQ.div_self hk_ne, RatQ.mul_one, RatQ.mul_div_assoc]

/-- Formal ratio cancellation in Q[[eps]] used to model a constant vertical shift of a
    single Fourier mode of frequency d: with U(eps) = exp(h d eps) and R(eps) = d * U(eps),
    the jet R * U^{-1} is computed via the general inverse jinv.
    (This is an identity of formal power series, not a derivation of the Dirichlet-to-Neumann
    operator itself.) -/
def craigSulemConstJet (h d : RatQ) : Jet :=
  jmul (jscale d (expJet (h * d))) (jinv (expJet (h * d)))

/-- Formal power-series ratio cancellation R * U^{-1} = d: the constant term equals d and
    every higher coefficient vanishes. -/
theorem craig_sulem_const_shift_exact (h d : RatQ) :
    craigSulemConstJet h d 0 = d ∧ ∀ k : Nat, 1 ≤ k → craigSulemConstJet h d k = 0 := by
  have hne : expJet (h * d) 0 ≠ 0 := by
    rw [expJet_zero]
    exact (by decide : (1 : RatQ) ≠ 0)
  have hjet : craigSulemConstJet h d = jscale d jone := by
    unfold craigSulemConstJet
    rw [jmul_scale_left, jmul_jinv (expJet (h * d)) hne]
  constructor
  · rw [hjet]
    unfold jscale jone
    simp [RatQ.mul_one]
  · intro k hk
    rw [hjet]
    unfold jscale jone
    have hk0 : k ≠ 0 := by omega
    simp [hk0, RatQ.mul_zero]

end Strike3.TaylorJets
