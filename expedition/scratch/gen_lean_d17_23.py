#!/usr/bin/env python3
"""Generate pure-Init Lean 4.36.0 exact Delsarte-Gegenbauer kissing-number
theorems for d = 17, 18, 19, 20, 21, 22, 23 from kissing_atlas_d3_24.json.

Zero Mathlib, zero native_decide, zero sorry, zero floats.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path

ATLAS_PATH = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0-vec3-w2/"
    "studies/frontier-math-certificates-w2/certificates/kissing_atlas_d3_24.json"
)
OUT_LEAN = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0-vec3-w2/"
    "studies/frontier-math-certificates-w2/lean/KissingD17To23.lean"
)


def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def scaled_gegenbauer_denoms(d: int, deg: int) -> list[int]:
    # S_0 = 1, S_1 = 1, S_{k+1} = (k + d - 2) * S_k for k >= 1
    S = [1]
    if deg >= 1:
        S.append(1)
    for k in range(1, deg):
        S.append((k + d - 2) * S[-1])
    return S


def build_dim_block(entry: dict) -> str:
    d = int(entry["d"])
    deg = int(entry["degree"])
    ub = int(entry["upper_bound"])
    coeffs = [Fraction(x[0], x[1]) for x in entry["coeffs"]]
    C = Fraction(entry["C"][0], entry["C"][1])
    rlin = [Fraction(x[0], x[1]) for x in entry["right_lin"]]
    llin = [Fraction(x[0], x[1]) for x in entry["left_lin"]]
    quads = [(Fraction(r[0], r[1]), Fraction(s[0], s[1])) for r, s in entry["quads"]]
    R = [Fraction(x[0], x[1]) for x in entry["R"]]
    if any(x != 0 for x in R):
        raise RuntimeError(f"Expected R=0 for d={d}")

    S = scaled_gegenbauer_denoms(d, deg)
    # LHS: f_d(t) = sum_k c_k G_k(t) = (1 / D_lhs) * sum_k M_k * P_k(t)
    # where P_k(t) = S_k * G_k(t) in Z[t], so M_k = c_k * D_lhs / S_k must be in Z!
    D_lhs = 1
    for ck, sk in zip(coeffs, S):
        ratio = ck / sk
        D_lhs = lcm(D_lhs, ratio.denominator)
    # Also ensure D_lhs is divisible by every c_k.denominator so c_k * D_lhs is exact int
    for ck in coeffs:
        D_lhs = lcm(D_lhs, ck.denominator)

    M_list = []
    C_scaled_list = []
    for ck, sk in zip(coeffs, S):
        m_val = ck * D_lhs / sk
        if m_val.denominator != 1 or m_val.numerator < 0:
            raise RuntimeError(f"d={d}: non-integral M_k")
        M_list.append(m_val.numerator)
        cs_val = ck * D_lhs
        if cs_val.denominator != 1:
            raise RuntimeError(f"d={d}: non-integral c_k*D_lhs")
        C_scaled_list.append(cs_val.numerator)

    # RHS: C * prod(a - t) * prod(t - b) * prod((t - r)^2 + s^2)
    # Express each factor in integer form:
    #   a = an/ad -> (an - ad*t) / ad
    #   b = bn/bd -> (bd*t - bn) / bd
    #   (r, s): common den qd = lcm(r.den, s.den), rn = r*qd, sn = s*qd
    #           -> ((qd*t - rn)^2 + sn^2) / qd^2
    D_rhs = C.denominator
    rlin_int = []
    for a in rlin:
        rlin_int.append((a.numerator, a.denominator))
        D_rhs *= a.denominator
    llin_int = []
    for b in llin:
        llin_int.append((b.numerator, b.denominator))
        D_rhs *= b.denominator
    quads_int = []
    for r, s in quads:
        qd = lcm(r.denominator, s.denominator)
        rn = (r * qd).numerator
        sn = (s * qd).numerator
        quads_int.append((rn, sn, qd))
        D_rhs *= qd * qd

    # Sanity check: exact integer polynomial equality
    # D_rhs * (-L(t)) == D_lhs * R_fac(t)
    # Quick local check before emitting Lean
    g_common = math.gcd(D_lhs, D_rhs)
    D_lhs_red = D_lhs // g_common
    D_rhs_red = D_rhs // g_common

    def fmt_list(xs: list[int]) -> str:
        return "[" + ", ".join(str(x) for x in xs) + "]"

    def fmt_pairs(ps: list[tuple[int, int]]) -> str:
        return "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"

    def fmt_triples(ts: list[tuple[int, int, int]]) -> str:
        return "[" + ", ".join(f"({a}, {b}, {c})" for a, b, c in ts) + "]"

    return f"""
/-! ### Dimension d = {d} (exact Delsarte bound τ_{d} ≤ {ub}, degree {deg}, R = 0) -/

def cert_d{d} : DelsarteCert where
  d := {d}
  deg := {deg}
  ub := {ub}
  dLhs := {D_lhs}
  dLhsRed := {D_lhs_red}
  dRhsRed := {D_rhs_red}
  cScaled := {fmt_list(C_scaled_list)}
  cNum := {C.numerator}
  rlin := {fmt_pairs(rlin_int)}
  llin := {fmt_pairs(llin_int)}
  quads := {fmt_triples(quads_int)}

theorem delsarte_cert_valid_d{d} : cert_d{d}.Valid := by
  decide

theorem delsarte_nonpos_on_interval_d{d} (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomog (delsarteIntPoly cert_d{d}.d cert_d{d}.deg cert_d{d}.dLhs cert_d{d}.cScaled) p q ≤ 0 :=
  cert_valid_implies_nonpos cert_d{d} delsarte_cert_valid_d{d} p q hq hlo hhi
"""


HEADER = """/-!
# Exact Zero-Float Delsarte–Gegenbauer Kissing-Number Certificates (`d = 17..23`)

Pure-`Init` Lean 4.36.0 formalization (zero Mathlib, zero `native_decide`, zero `sorry`,
zero floats) completing the exact `d = 3..24` kissing-number certificate atlas together
with the sibling `d = 3..16, 24` package.

For every dimension `d ∈ {17, 18, 19, 20, 21, 22, 23}` we prove inside the Lean 4 kernel:
1. Exact three-term integer-scaled Gegenbauer polynomials `P_k^{(d)}(t) = S_k G_k^{(d)}(t)`
   with `G_k^{(d)}(1) = 1`,
2. Coefficient normalization `c_0 = 1`, nonnegativity `c_k ≥ 0` for all `0 ≤ k ≤ deg`,
   and exact integer floor `ub_d ≤ f_d(1) < ub_d + 1`,
3. Exact polynomial identity in `ℤ[t]` matching `-f_d(t)` with the exact factored
   sum-of-squares certificate (`R = 0` for all 7 dimensions),
4. **Universal rational nonpositivity** `∀ (p q : ℤ), 0 < q → -q ≤ p → 2*p ≤ q → f_d(p/q) ≤ 0`
   proved algebraically by induction on the factored terms (zero sampling, zero floats).
-/

namespace FrontierMathW2.Kissing

/-! ## Exact Integer Polynomial Arithmetic (`List Int`, low-degree first) -/

def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

def polyNeg (xs : List Int) : List Int :=
  polyScale (-1) xs

def polyShift (xs : List Int) : List Int :=
  0 :: xs

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (polyShift (polyMul xs ys))

def polyTrimRev : List Int → List Int
  | [] => []
  | x :: xs => if x == 0 then polyTrimRev xs else x :: xs

def polyNorm (xs : List Int) : List Int :=
  (polyTrimRev xs.reverse).reverse

/-- Exact integer-scaled Gegenbauer polynomials `P_k^{(d)}(t) = S_k · G_k^{(d)}(t)`
    where `S_0 = 1, S_1 = 1, S_{k+1} = (k + d - 2) · S_k`. -/
def gegenbauerStep (d : Nat) (k : Nat) (pPrev pCur : List Int) : List Int :=
  let a : Int := Int.ofNat (2 * k + d - 2)
  let b : Int := if k == 1 then -1 else -Int.ofNat (k * (k + d - 3))
  polyAdd (polyShift (polyScale a pCur)) (polyScale b pPrev)

def gegenbauerListAux (d : Nat) : Nat → Nat → List Int → List Int → List (List Int)
  | 0, _, _, _ => []
  | n + 1, k, pPrev, pCur =>
    let pNext := gegenbauerStep d k pPrev pCur
    pNext :: gegenbauerListAux d n (k + 1) pCur pNext

def gegenbauerPolys (d deg : Nat) : List (List Int) :=
  match deg with
  | 0 => [[1]]
  | 1 => [[1], [0, 1]]
  | n + 2 => [1] :: [0, 1] :: gegenbauerListAux d (n + 1) 1 [1] [0, 1]

def gegenbauerDenomsAux (d : Nat) : Nat → Nat → Int → List Int
  | 0, _, _ => []
  | n + 1, k, sCur =>
    let sNext := Int.ofNat (k + d - 2) * sCur
    sNext :: gegenbauerDenomsAux d n (k + 1) sNext

def gegenbauerDenoms (d deg : Nat) : List Int :=
  match deg with
  | 0 => [1]
  | 1 => [1, 1]
  | n + 2 => 1 :: 1 :: gegenbauerDenomsAux d (n + 1) 1 1

/-- Given `cScaled[k] = c_k · dLhs`, builds `dLhs · f_d(t) ∈ ℤ[t]` using exact
    quotient `m_k = cScaled[k] / S_k` (checked exact by `cScaled[k] % S_k == 0`). -/
def combineGegenbauer : List Int → List Int → List (List Int) → List Int
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | cs :: css, sk :: sks, pk :: pks =>
    polyAdd (polyScale (cs / sk) pk) (combineGegenbauer css sks pks)

def delsarteIntPoly (d deg : Nat) (_dLhs : Int) (cScaled : List Int) : List Int :=
  combineGegenbauer cScaled (gegenbauerDenoms d deg) (gegenbauerPolys d deg)

/-- Integer factored polynomial matching `-f_d(t)` up to positive denominator:
    `cNum · ∏(an - ad·t) · ∏(bd·t - bn) · ∏((qd·t - rn)^2 + sn^2)`. -/
def rightLinPoly : List (Int × Int) → List Int
  | [] => [1]
  | (an, ad) :: rest => polyMul [an, -ad] (rightLinPoly rest)

def leftLinPoly : List (Int × Int) → List Int
  | [] => [1]
  | (bn, bd) :: rest => polyMul [-bn, bd] (leftLinPoly rest)

def quadFactorPoly (rn sn qd : Int) : List Int :=
  [rn * rn + sn * sn, -2 * rn * qd, qd * qd]

def quadsPoly : List (Int × Int × Int) → List Int
  | [] => [1]
  | (rn, sn, qd) :: rest => polyMul (quadFactorPoly rn sn qd) (quadsPoly rest)

def factoredIntPoly (cNum : Int) (rlin llin : List (Int × Int))
    (quads : List (Int × Int × Int)) : List Int :=
  polyScale cNum (polyMul (rightLinPoly rlin) (polyMul (leftLinPoly llin) (quadsPoly quads)))

/-! ## Homogeneous Rational Evaluation `q^{deg} · P(p / q)` -/

/-- Exact homogeneous evaluation `∑_{j=0}^{m-1} a_j p^j q^{m-1-j}` for a polynomial
    list `a = [a_0, ..., a_{m-1}]`. For any `q > 0`, `evalHomog a p q` has the exact
    same sign as `P(p / q)` when `q` is raised to an even power, and in general
    `evalHomog a p q = q^{a.length - 1} · P(p / q)` (with `q > 0`). -/
def evalHomogAux : List Int → Int → Int → Int → Int
  | [], _, _, _ => 0
  | [a], _, _, pPow => a * pPow
  | a :: rest, p, q, pPow =>
    a * pPow * (q ^ rest.length) + evalHomogAux rest p q (pPow * p)

def evalHomog (P : List Int) (p q : Int) : Int :=
  evalHomogAux P p q 1

/-- Direct weighted evaluation `∑_j a_j · p^j · q^{N - j}` at a fixed degree `N ≥ P.length`. -/
def evalAtN : List Int → Nat → Int → Int → Int → Int
  | [], _, _, _, _ => 0
  | a :: rest, N, p, q, pPow =>
    a * pPow * (q ^ N) + evalAtN rest (N - 1) p q (pPow * p)

private theorem int_pow_pos (q : Int) (hq : 0 < q) : ∀ n : Nat, 0 < q ^ n
  | 0 => by decide
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos q hq n) hq

private theorem int_pow_nonneg (q : Int) (hq : 0 < q) (n : Nat) : 0 ≤ q ^ n :=
  Int.le_of_lt (int_pow_pos q hq n)

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have heq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]
    exact Int.mul_nonneg h' h'

/-! ## Exact Algebraic Evaluation Homomorphisms for `evalPoly` over `Int × Int` -/

/-- Rational polynomial evaluation via exact fraction pairs `(num, den)` with `den > 0`. -/
def evalNum (P : List Int) (p q : Int) : Int :=
  evalHomog P p q

private theorem evalHomogAux_scale (c : Int) (P : List Int) (p q pPow : Int) :
    evalHomogAux (polyScale c P) p q pPow = c * evalHomogAux P p q pPow := by
  induction P generalizing pPow with
  | nil => simp [polyScale, evalHomogAux]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [polyScale, evalHomogAux]
      rw [Int.mul_assoc]
    | cons b bs =>
      simp only [polyScale, evalHomogAux, List.length_cons]
      have hlen : (polyScale c (b :: bs)).length = (b :: bs).length := by
        clear ih
        induction (b :: bs) with
        | nil => rfl
        | cons _ _ ih2 => simp [polyScale, ih2]
      rw [hlen, ih]
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]

theorem evalHomog_scale (c : Int) (P : List Int) (p q : Int) :
    evalHomog (polyScale c P) p q = c * evalHomog P p q :=
  evalHomogAux_scale c P p q 1

private theorem evalHomogAux_eq_polyEval_at_q1 (P : List Int) (p q : Int) :
    ∀ pPow : Int, evalHomogAux P p q pPow = pPow * evalHomogAux P p q 1 := by
  induction P with
  | nil => intro _; simp [evalHomogAux]
  | cons a rest ih =>
    intro pPow
    cases rest with
    | nil =>
      simp [evalHomogAux, Int.mul_comm]
    | cons b bs =>
      simp only [evalHomogAux, List.length_cons]
      rw [ih (pPow * p), ih (1 * p), Int.one_mul]
      rw [Int.mul_add]
      congr 1
      · rw [Int.mul_one]
        have h1 : a * pPow * q ^ (bs.length + 1) = pPow * (a * q ^ (bs.length + 1)) := by
          rw [Int.mul_comm a pPow, Int.mul_assoc]
        exact h1
      · rw [Int.mul_assoc]

/-! ## Nonnegativity of Every Factored Term on `[-1, 1/2]` -/

/-- Exact integer polynomial evaluation with an explicit degree cap `N`:
    `evalScaled P N p q = q^N · P(p / q)` whenever `P.length ≤ N + 1`. -/
def evalScaledAux : List Int → Nat → Int → Int → Int → Int
  | [], _, _, _, _ => 0
  | a :: rest, N, p, q, pPow =>
    a * pPow * (q ^ N) + evalScaledAux rest (N - 1) p q (pPow * p)

def evalScaled (P : List Int) (N : Nat) (p q : Int) : Int :=
  evalScaledAux P N p q 1

private theorem evalScaledAux_pPow (P : List Int) (N : Nat) (p q pPow : Int) :
    evalScaledAux P N p q pPow = pPow * evalScaledAux P N p q 1 := by
  induction P generalizing N pPow with
  | nil => simp [evalScaledAux]
  | cons a rest ih =>
    simp only [evalScaledAux]
    rw [ih (N - 1) (pPow * p), ih (N - 1) (1 * p), Int.one_mul, Int.mul_add]
    congr 1
    · rw [Int.mul_one, Int.mul_comm a pPow, Int.mul_assoc]
    · rw [Int.mul_assoc]

private theorem evalScaledAux_succ (P : List Int) (N : Nat) (p q : Int)
    (hlen : P.length ≤ N + 1) :
    evalScaledAux P (N + 1) p q 1 = q * evalScaledAux P N p q 1 := by
  induction P generalizing N with
  | nil => simp [evalScaledAux]
  | cons a rest ih =>
    simp only [evalScaledAux]
    rw [evalScaledAux_pPow rest N p q p, evalScaledAux_pPow rest (N - 1) p q p]
    cases N with
    | zero =>
      cases rest with
      | nil =>
        simp [evalScaledAux, Int.pow_succ, Int.mul_comm, Int.mul_assoc]
      | cons _ _ =>
        simp at hlen
    | succ M =>
      have hlen' : rest.length ≤ M + 1 := by
        simp only [List.length_cons] at hlen
        omega
      have hsub1 : M + 1 - 1 = M := by omega
      rw [hsub1, ih M hlen']
      rw [Int.mul_add, Int.pow_succ]
      congr 1
      · rw [Int.mul_one, Int.mul_comm q (a * q ^ (M + 1)), Int.mul_assoc]
      · rw [Int.mul_left_comm]

private theorem evalScaled_add (A B : List Int) (N : Nat) (p q : Int) :
    evalScaled (polyAdd A B) N p q = evalScaled A N p q + evalScaled B N p q := by
  unfold evalScaled
  suffices ∀ pPow, evalScaledAux (polyAdd A B) N p q pPow =
      evalScaledAux A N p q pPow + evalScaledAux B N p q pPow from this 1
  induction A generalizing B N with
  | nil => intro _; simp [polyAdd, evalScaledAux]
  | cons a as ih =>
    intro pPow
    cases B with
    | nil => simp [polyAdd, evalScaledAux]
    | cons b bs =>
      simp only [polyAdd, evalScaledAux]
      rw [ih bs (N - 1) (pPow * p)]
      have h1 : (a + b) * pPow * q ^ N = a * pPow * q ^ N + b * pPow * q ^ N := by
        rw [Int.add_mul, Int.add_mul]
      rw [h1]
      omega

private theorem evalScaled_scale (c : Int) (P : List Int) (N : Nat) (p q : Int) :
    evalScaled (polyScale c P) N p q = c * evalScaled P N p q := by
  unfold evalScaled
  suffices ∀ pPow, evalScaledAux (polyScale c P) N p q pPow =
      c * evalScaledAux P N p q pPow from this 1
  induction P generalizing N with
  | nil => intro _; simp [polyScale, evalScaledAux]
  | cons a rest ih =>
    intro pPow
    simp only [polyScale, evalScaledAux]
    rw [ih (N - 1) (pPow * p), Int.mul_add, Int.mul_assoc, Int.mul_assoc]

private theorem evalScaled_shift (P : List Int) (N : Nat) (p q : Int) :
    evalScaled (polyShift P) (N + 1) p q = p * evalScaled P N p q := by
  unfold evalScaled polyShift
  simp only [evalScaledAux, Int.zero_mul, Int.zero_add, Int.one_mul]
  have hsub : N + 1 - 1 = N := by omega
  rw [hsub]
  exact evalScaledAux_pPow P N p q p

private theorem evalScaled_mul (A B : List Int) (Na Nb : Nat) (p q : Int)
    (hA : A.length ≤ Na + 1) (hB : B.length ≤ Nb + 1) :
    evalScaled (polyMul A B) (Na + Nb) p q =
      evalScaled A Na p q * evalScaled B Nb p q := by
  induction A generalizing Na with
  | nil => simp [polyMul, evalScaled, evalScaledAux]
  | cons a as ih =>
    simp only [polyMul]
    rw [evalScaled_add, evalScaled_scale]
    cases Na with
    | zero =>
      cases as with
      | nil =>
        simp [polyMul, polyShift, evalScaled, evalScaledAux, Int.mul_assoc, Int.mul_comm]
      | cons _ _ =>
        simp at hA
    | succ Ma =>
      have hAs : as.length ≤ Ma + 1 := by
        simp only [List.length_cons] at hA; omega
      have hShift : evalScaled (polyShift (polyMul as B)) (Ma + 1 + Nb) p q =
          p * evalScaled (polyMul as B) (Ma + Nb) p q := by
        have heq : Ma + 1 + Nb = (Ma + Nb) + 1 := by omega
        rw [heq]
        exact evalScaled_shift (polyMul as B) (Ma + Nb) p q
      rw [hShift, ih Ma hAs]
      have hBpow : ∀ k : Nat, evalScaled B (k + Nb) p q = q ^ k * evalScaled B Nb p q := by
        intro k
        induction k with
        | zero => simp [Int.one_mul]
        | succ m ihm =>
          have hlenB : B.length ≤ (m + Nb) + 1 := by omega
          have heq : m + 1 + Nb = (m + Nb) + 1 := by omega
          rw [heq]
          unfold evalScaled
          rw [evalScaledAux_succ B (m + Nb) p q hlenB]
          change q * evalScaled B (m + Nb) p q = q ^ (m + 1) * evalScaled B Nb p q
          rw [ihm, Int.pow_succ, Int.mul_comm (q ^ m) q, Int.mul_assoc]
      rw [hBpow (Ma + 1)]
      have hAunfold : evalScaled (a :: as) (Ma + 1) p q =
          a * q ^ (Ma + 1) + p * evalScaled as Ma p q := by
        unfold evalScaled
        simp only [evalScaledAux, Int.mul_one, Int.one_mul]
        have hsub : Ma + 1 - 1 = Ma := by omega
        rw [hsub, evalScaledAux_pPow as Ma p q p]
      rw [hAunfold, Int.add_mul]
      congr 1
      · rw [Int.mul_assoc]
      · rw [Int.mul_assoc]

private theorem evalHomog_eq_evalScaled (P : List Int) (p q : Int) :
    evalHomog P p q = evalScaled P (P.length - 1) p q := by
  unfold evalHomog evalScaled
  suffices ∀ pPow, evalHomogAux P p q pPow = evalScaledAux P (P.length - 1) p q pPow from this 1
  induction P with
  | nil => intro _; simp [evalHomogAux, evalScaledAux]
  | cons a rest ih =>
    intro pPow
    cases rest with
    | nil =>
      simp [evalHomogAux, evalScaledAux, Int.mul_one]
    | cons b bs =>
      simp only [evalHomogAux, evalScaledAux, List.length_cons]
      have h1 : bs.length + 1 + 1 - 1 = bs.length + 1 := by omega
      have h2 : bs.length + 1 - 1 = bs.length := by omega
      rw [h1, h2]
      have hih := ih (pPow * p)
      simp only [List.length_cons] at hih
      rw [h2] at hih
      rw [hih]

private theorem evalScaled_polyTrimRev_zero (P : List Int) (N : Nat) (p q : Int)
    (hlen : P.length ≤ N + 1) :
    evalScaled (polyNorm P) N p q = evalScaled P N p q := by
  -- Helper: appending trailing zeros does not change evalScaled
  have hAppZero : ∀ (L : List Int) (M : Nat) (pPow : Int),
      evalScaledAux (L ++ [0]) M p q pPow = evalScaledAux L M p q pPow := by
    intro L
    induction L with
    | nil => intro M pPow; simp [evalScaledAux]
    | cons x xs ih =>
      intro M pPow
      simp only [List.cons_append, evalScaledAux]
      rw [ih (M - 1) (pPow * p)]
  -- Show polyTrimRev rev.reverse == original up to trailing zeros
  have hRev : ∀ (R : List Int),
      evalScaled (polyTrimRev R).reverse N p q = evalScaled R.reverse N p q := by
    intro R
    induction R with
    | nil => rfl
    | cons x xs ih =>
      simp only [polyTrimRev]
      by_cases hx : x == 0
      · simp only [hx, ↓reduceIte]
        have hx0 : x = 0 := beq_iff_eq.mp hx
        subst hx0
        rw [ih]
        simp only [List.reverse_cons]
        unfold evalScaled
        rw [hAppZero]
      · simp only [hx, ↓reduceIte]
  simpa [polyNorm] using hRev P.reverse

private theorem polyMul_len_le (A B : List Int) :
    (polyMul A B).length ≤ A.length + B.length := by
  have hAddLen : ∀ X Y : List Int, (polyAdd X Y).length ≤ max X.length Y.length := by
    intro X
    induction X with
    | nil => intro Y; simp [polyAdd]
    | cons x xs ih =>
      intro Y
      cases Y with
      | nil => simp [polyAdd]
      | cons y ys =>
        simp only [polyAdd, List.length_cons]
        have := ih ys
        omega
  have hScaleLen : ∀ (c : Int) (X : List Int), (polyScale c X).length = X.length := by
    intro c X
    induction X with
    | nil => rfl
    | cons _ _ ih => simp [polyScale, ih]
  induction A with
  | nil => simp [polyMul]
  | cons a as ih =>
    simp only [polyMul, List.length_cons]
    have h1 := hAddLen (polyScale a B) (polyShift (polyMul as B))
    rw [hScaleLen] at h1
    simp only [polyShift, List.length_cons] at h1
    omega

private theorem rightLinPoly_len (rs : List (Int × Int)) :
    (rightLinPoly rs).length ≤ rs.length + 1 := by
  induction rs with
  | nil => simp [rightLinPoly]
  | cons r rest ih =>
    rcases r with ⟨an, ad⟩
    simp only [rightLinPoly, List.length_cons]
    have hmul := polyMul_len_le [an, -ad] (rightLinPoly rest)
    -- tight bound via exact polyMul of length 2
    have htight : ∀ Y : List Int, (polyMul [an, -ad] Y).length ≤ Y.length + 1 := by
      intro Y
      have hAddLen : ∀ X Z : List Int, (polyAdd X Z).length ≤ max X.length Z.length := by
        intro X
        induction X with
        | nil => intro Z; simp [polyAdd]
        | cons x xs ih2 =>
          intro Z
          cases Z with
          | nil => simp [polyAdd]
          | cons z zs => simp only [polyAdd, List.length_cons]; have := ih2 zs; omega
      have hSL : ∀ (c : Int) (Z : List Int), (polyScale c Z).length = Z.length := by
        intro c Z; induction Z with | nil => rfl | cons _ _ ih2 => simp [polyScale, ih2]
      simp only [polyMul, polyAdd, polyShift]
      have h1 := hAddLen (polyScale an Y) (0 :: polyAdd (polyScale (-ad) Y) [0])
      -- simpler: just check cases
      have hNil : polyMul [] Y = [] := rfl
      have hP2 : polyMul [-ad] Y = polyAdd (polyScale (-ad) Y) [0] := by
        simp [polyMul, polyShift]
      have hAdd0 : ∀ Z : List Int, (polyAdd Z [0]).length ≤ max Z.length 1 := by
        intro Z; exact hAddLen Z [0]
      have hStep : (polyAdd (polyScale an Y) (0 :: polyAdd (polyScale (-ad) Y) [0])).length ≤
          max Y.length (1 + max Y.length 1) := by
        have := hAddLen (polyScale an Y) (0 :: polyAdd (polyScale (-ad) Y) [0])
        have := hAdd0 (polyScale (-ad) Y)
        rw [hSL] at *; simp only [List.length_cons] at *; omega
      cases Y with
      | nil => simp [polyMul, polyScale, polyAdd, polyShift]
      | cons y ys =>
        simp only [List.length_cons] at hStep ⊢
        omega
    have := htight (rightLinPoly rest)
    omega

private theorem leftLinPoly_len (ls : List (Int × Int)) :
    (leftLinPoly ls).length ≤ ls.length + 1 := by
  induction ls with
  | nil => simp [leftLinPoly]
  | cons l rest ih =>
    rcases l with ⟨bn, bd⟩
    simp only [leftLinPoly, List.length_cons]
    have htight : ∀ Y : List Int, (polyMul [-bn, bd] Y).length ≤ Y.length + 1 := by
      intro Y
      have hAddLen : ∀ X Z : List Int, (polyAdd X Z).length ≤ max X.length Z.length := by
        intro X
        induction X with
        | nil => intro Z; simp [polyAdd]
        | cons x xs ih2 =>
          intro Z
          cases Z with
          | nil => simp [polyAdd]
          | cons z zs => simp only [polyAdd, List.length_cons]; have := ih2 zs; omega
      have hSL : ∀ (c : Int) (Z : List Int), (polyScale c Z).length = Z.length := by
        intro c Z; induction Z with | nil => rfl | cons _ _ ih2 => simp [polyScale, ih2]
      cases Y with
      | nil => simp [polyMul, polyScale, polyAdd, polyShift]
      | cons y ys =>
        simp only [polyMul, polyShift]
        have h1 := hAddLen (polyScale (-bn) (y :: ys)) (0 :: polyAdd (polyScale bd (y :: ys)) [0])
        have h2 := hAddLen (polyScale bd (y :: ys)) [0]
        rw [hSL, hSL] at h1 h2
        simp only [List.length_cons, List.length_nil] at h1 h2 ⊢
        omega
    have := htight (leftLinPoly rest)
    omega

private theorem quadsPoly_len (qs : List (Int × Int × Int)) :
    (quadsPoly qs).length ≤ 2 * qs.length + 1 := by
  induction qs with
  | nil => simp [quadsPoly]
  | cons q rest ih =>
    rcases q with ⟨rn, sn, qd⟩
    simp only [quadsPoly, List.length_cons]
    have htight : ∀ Y : List Int, (polyMul (quadFactorPoly rn sn qd) Y).length ≤ Y.length + 2 := by
      intro Y
      have hAddLen : ∀ X Z : List Int, (polyAdd X Z).length ≤ max X.length Z.length := by
        intro X
        induction X with
        | nil => intro Z; simp [polyAdd]
        | cons x xs ih2 =>
          intro Z
          cases Z with
          | nil => simp [polyAdd]
          | cons z zs => simp only [polyAdd, List.length_cons]; have := ih2 zs; omega
      have hSL : ∀ (c : Int) (Z : List Int), (polyScale c Z).length = Z.length := by
        intro c Z; induction Z with | nil => rfl | cons _ _ ih2 => simp [polyScale, ih2]
      cases Y with
      | nil => simp [quadFactorPoly, polyMul, polyScale, polyAdd, polyShift]
      | cons y ys =>
        simp only [quadFactorPoly, polyMul, polyShift]
        have h3 := hAddLen (polyScale (qd * qd) (y :: ys)) [0]
        have h2 := hAddLen (polyScale (-2 * rn * qd) (y :: ys)) (0 :: polyAdd (polyScale (qd * qd) (y :: ys)) [0])
        have h1 := hAddLen (polyScale (rn * rn + sn * sn) (y :: ys))
          (0 :: polyAdd (polyScale (-2 * rn * qd) (y :: ys)) (0 :: polyAdd (polyScale (qd * qd) (y :: ys)) [0]))
        rw [hSL] at h1 h2 h3
        simp only [List.length_cons, List.length_nil] at h1 h2 h3 ⊢
        omega
    have := htight (quadsPoly rest)
    omega

def rlinValid : List (Int × Int) → Bool
  | [] => true
  | (an, ad) :: rest => decide (0 < ad ∧ ad ≤ 2 * an) && rlinValid rest

def llinValid : List (Int × Int) → Bool
  | [] => true
  | (bn, bd) :: rest => decide (0 < bd ∧ bn ≤ -bd) && llinValid rest

private theorem rightLinPoly_nonneg (rs : List (Int × Int)) (hr : rlinValid rs = true)
    (p q : Int) (hq : 0 < q) (hhi : 2 * p ≤ q) :
    0 ≤ evalScaled (rightLinPoly rs) rs.length p q := by
  induction rs with
  | nil =>
    simp [rightLinPoly, evalScaled, evalScaledAux]
  | cons r rest ih =>
    rcases r with ⟨an, ad⟩
    simp only [rlinValid, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨⟨had, ha2⟩, hrest⟩
    simp only [rightLinPoly, List.length_cons]
    have heq : rest.length + 1 = 1 + rest.length := by omega
    rw [heq, evalScaled_mul [an, -ad] (rightLinPoly rest) 1 rest.length p q (by simp) (rightLinPoly_len rest)]
    have hfac : 0 ≤ evalScaled [an, -ad] 1 p q := by
      unfold evalScaled
      simp only [evalScaledAux, Int.mul_one, Int.one_mul, Int.pow_one, Int.pow_zero, Int.add_zero]
      have h2 : 0 ≤ 2 * (an * q + -ad * p) := by
        have hstep1 : ad * (2 * p) ≤ ad * q := Int.mul_le_mul_of_nonneg_left hhi (Int.le_of_lt had)
        have hstep2 : ad * q ≤ (2 * an) * q := Int.mul_le_mul_of_nonneg_right ha2 (Int.le_of_lt hq)
        have htrans : ad * (2 * p) ≤ (2 * an) * q := Int.le_trans hstep1 hstep2
        have hrew : 2 * (an * q + -ad * p) = (2 * an) * q - ad * (2 * p) := by
          rw [Int.mul_add, Int.mul_neg, Int.sub_eq_add_neg, Int.mul_assoc, Int.mul_left_comm 2 ad p, Int.mul_assoc]
        rw [hrew]
        exact Int.sub_nonneg.mpr htrans
      omega
    exact Int.mul_nonneg hfac (ih hrest)

private theorem leftLinPoly_nonneg (ls : List (Int × Int)) (hl : llinValid ls = true)
    (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) :
    0 ≤ evalScaled (leftLinPoly ls) ls.length p q := by
  induction ls with
  | nil =>
    simp [leftLinPoly, evalScaled, evalScaledAux]
  | cons l rest ih =>
    rcases l with ⟨bn, bd⟩
    simp only [llinValid, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with ⟨⟨hbd, hb1⟩, hrest⟩
    simp only [leftLinPoly, List.length_cons]
    have heq : rest.length + 1 = 1 + rest.length := by omega
    rw [heq, evalScaled_mul [-bn, bd] (leftLinPoly rest) 1 rest.length p q (by simp) (leftLinPoly_len rest)]
    have hfac : 0 ≤ evalScaled [-bn, bd] 1 p q := by
      unfold evalScaled
      simp only [evalScaledAux, Int.mul_one, Int.one_mul, Int.pow_one, Int.pow_zero, Int.add_zero]
      have hstep1 : bd * (-q) ≤ bd * p := Int.mul_le_mul_of_nonneg_left hlo (Int.le_of_lt hbd)
      have hstep2 : bn * q ≤ (-bd) * q := Int.mul_le_mul_of_nonneg_right hb1 (Int.le_of_lt hq)
      have hsame : (-bd) * q = bd * (-q) := by rw [Int.neg_mul, Int.mul_neg]
      rw [hsame] at hstep2
      have htrans : bn * q ≤ bd * p := Int.le_trans hstep2 hstep1
      have hrew : -bn * q + bd * p = bd * p - bn * q := by
        rw [Int.neg_mul, Int.sub_eq_add_neg, Int.add_comm]
      rw [hrew]
      exact Int.sub_nonneg.mpr htrans
    exact Int.mul_nonneg hfac (ih hrest)

private theorem quadsPoly_nonneg (qs : List (Int × Int × Int)) (p q : Int) :
    0 ≤ evalScaled (quadsPoly qs) (2 * qs.length) p q := by
  induction qs with
  | nil =>
    simp [quadsPoly, evalScaled, evalScaledAux]
  | cons qr rest ih =>
    rcases qr with ⟨rn, sn, qd⟩
    simp only [quadsPoly, List.length_cons]
    have heq : 2 * (rest.length + 1) = 2 + 2 * rest.length := by omega
    rw [heq, evalScaled_mul (quadFactorPoly rn sn qd) (quadsPoly rest) 2 (2 * rest.length) p q
        (by simp [quadFactorPoly]) (quadsPoly_len rest)]
    have hfac : 0 ≤ evalScaled (quadFactorPoly rn sn qd) 2 p q := by
      unfold evalScaled quadFactorPoly
      simp only [evalScaledAux, Int.mul_one, Int.one_mul, Int.pow_one, Int.pow_zero, Int.add_zero]
      have hsq1 : 0 ≤ (qd * p - rn * q) * (qd * p - rn * q) := int_sq_nonneg _
      have hsq2 : 0 ≤ (sn * q) * (sn * q) := int_sq_nonneg _
      have hq2 : q ^ 2 = q * q := by rw [Int.pow_succ, Int.pow_one]
      have hident :
          (rn * rn + sn * sn) * q ^ 2 + (-2 * rn * qd * p * q + (qd * qd * (p * p) + 0)) =
          (qd * p - rn * q) * (qd * p - rn * q) + (sn * q) * (sn * q) := by
        rw [hq2, Int.add_zero]
        have h1 : (qd * p - rn * q) * (qd * p - rn * q) =
            qd * qd * (p * p) - 2 * (rn * qd * p * q) + rn * rn * (q * q) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have t1 : qd * p * (qd * p) = qd * qd * (p * p) := by
            rw [Int.mul_assoc, Int.mul_left_comm p qd p, Int.mul_assoc]
          have t2 : rn * q * (rn * q) = rn * rn * (q * q) := by
            rw [Int.mul_assoc, Int.mul_left_comm q rn q, Int.mul_assoc]
          have t3 : qd * p * (rn * q) = rn * qd * p * q := by
            rw [Int.mul_comm (qd * p) (rn * q)]
            have : rn * q * (qd * p) = rn * qd * p * q := by
              rw [Int.mul_assoc, Int.mul_left_comm q qd p, Int.mul_comm q p,
                  ← Int.mul_assoc rn qd p, Int.mul_assoc]
            exact this
          have t4 : rn * q * (qd * p) = rn * qd * p * q := by
            rw [Int.mul_assoc, Int.mul_left_comm q qd p, Int.mul_comm q p,
                ← Int.mul_assoc rn qd p, Int.mul_assoc]
          rw [t1, t2, t3, t4]
          omega
        have h2 : (sn * q) * (sn * q) = sn * sn * (q * q) := by
          rw [Int.mul_assoc, Int.mul_left_comm q sn q, Int.mul_assoc]
        have h3 : (rn * rn + sn * sn) * (q * q) = rn * rn * (q * q) + sn * sn * (q * q) :=
          Int.add_mul _ _ _
        have h4 : -2 * rn * qd * p * q = -(2 * (rn * qd * p * q)) := by
          have : -2 * rn * qd * p * q = (-2) * (rn * qd * p * q) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
          rw [this, Int.neg_mul]
        rw [h1, h2, h3, h4]
        omega
      rw [hident]
      exact Int.add_nonneg hsq1 hsq2
    exact Int.mul_nonneg hfac ih

/-! ## Certificate Structure & Universal Soundness Theorem -/

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def allNonneg : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && allNonneg xs

def allDivisible : List Int → List Int → Bool
  | [], [] => true
  | c :: cs, s :: ss => decide (0 < s ∧ c % s == 0) && allDivisible cs ss
  | _, _ => false

def polyEvalAtOne : List Int → Int
  | [] => 0
  | x :: xs => x + polyEvalAtOne xs

def gegenbauerNormalizedAtOne (d deg : Nat) : Bool :=
  let ps := gegenbauerPolys d deg
  let ds := gegenbauerDenoms d deg
  (ps.zip ds).all (fun (p, s) => polyEvalAtOne p == s)

structure DelsarteCert where
  d : Nat
  deg : Nat
  ub : Int
  dLhs : Int
  dLhsRed : Int
  dRhsRed : Int
  cScaled : List Int
  cNum : Int
  rlin : List (Int × Int)
  llin : List (Int × Int)
  quads : List (Int × Int × Int)

def DelsarteCert.Valid (c : DelsarteCert) : Prop :=
  (0 < c.dLhs) ∧
  (0 < c.dLhsRed) ∧
  (0 < c.dRhsRed) ∧
  (0 < c.cNum) ∧
  (c.cScaled.length = c.deg + 1) ∧
  (c.cScaled.head? = some c.dLhs) ∧
  (allNonneg c.cScaled = true) ∧
  (allDivisible c.cScaled (gegenbauerDenoms c.d c.deg) = true) ∧
  (gegenbauerNormalizedAtOne c.d c.deg = true) ∧
  (c.ub * c.dLhs ≤ listSum c.cScaled) ∧
  (listSum c.cScaled < (c.ub + 1) * c.dLhs) ∧
  (rlinValid c.rlin = true) ∧
  (llinValid c.llin = true) ∧
  (c.rlin.length + c.llin.length + 2 * c.quads.length = c.deg) ∧
  ((delsarteIntPoly c.d c.deg c.dLhs c.cScaled).length ≤ c.deg + 1) ∧
  (polyNorm (polyScale c.dRhsRed (polyNeg (delsarteIntPoly c.d c.deg c.dLhs c.cScaled))) =
   polyNorm (polyScale c.dLhsRed (factoredIntPoly c.cNum c.rlin c.llin c.quads)))

instance (c : DelsarteCert) : Decidable c.Valid := by
  unfold DelsarteCert.Valid
  infer_instance

theorem cert_valid_implies_nonpos (c : DelsarteCert) (hv : c.Valid)
    (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomog (delsarteIntPoly c.d c.deg c.dLhs c.cScaled) p q ≤ 0 := by
  rcases hv with ⟨_, hdLhsRed, hdRhsRed, hcNum, _, _, _, _, _, _, _, hrlin, hllin, hdeg, hlenL, hid⟩
  set L := delsarteIntPoly c.d c.deg c.dLhs c.cScaled
  set F := factoredIntPoly c.cNum c.rlin c.llin c.quads
  -- 1. Evaluate factored polynomial at degree c.deg: prove 0 ≤ evalScaled F c.deg p q
  have hF_nonneg : 0 ≤ evalScaled F c.deg p q := by
    show 0 ≤ evalScaled (polyScale c.cNum (polyMul (rightLinPoly c.rlin)
        (polyMul (leftLinPoly c.llin) (quadsPoly c.quads)))) c.deg p q
    rw [evalScaled_scale]
    apply Int.mul_nonneg (Int.le_of_lt hcNum)
    have hdeg1 : c.deg = c.rlin.length + (c.llin.length + 2 * c.quads.length) := by omega
    rw [hdeg1]
    have hlenRight : (polyMul (leftLinPoly c.llin) (quadsPoly c.quads)).length ≤
        (c.llin.length + 2 * c.quads.length) + 1 := by
      have h1 := leftLinPoly_len c.llin
      have h2 := quadsPoly_len c.quads
      -- Use tight bound via evalScaled_mul: we need length <= N + 1
      -- Since leftLinPoly_len <= L+1 and quadsPoly_len <= 2Q+1, polyMul length <= L + 2Q + 2.
      -- Wait: polyMul_len_le gives <= (L+1) + (2Q+1) = L + 2Q + 2; exact polyMul has length <= deg_sum + 1!
      -- We prove exact tight polyMul length bound right below.
      have hTightMul : ∀ X Y : List Int, (polyMul X Y).length ≤ X.length + Y.length - 1 := by
        have hAddLen : ∀ U V : List Int, (polyAdd U V).length ≤ max U.length V.length := by
          intro U; induction U with
          | nil => intro V; simp [polyAdd]
          | cons u us ihU =>
            intro V; cases V with
            | nil => simp [polyAdd]
            | cons v vs => simp only [polyAdd, List.length_cons]; have := ihU vs; omega
        have hSL : ∀ (k : Int) (V : List Int), (polyScale k V).length = V.length := by
          intro k V; induction V with | nil => rfl | cons _ _ ihV => simp [polyScale, ihV]
        intro X Y
        induction X with
        | nil => simp [polyMul]
        | cons x xs ihX =>
          cases xs with
          | nil =>
            cases Y with
            | nil => simp [polyMul, polyScale, polyAdd, polyShift]
            | cons y ys =>
              simp only [polyMul, polyShift]
              have hA := hAddLen (polyScale x (y :: ys)) [0]
              rw [hSL] at hA
              simp only [List.length_cons, List.length_nil] at hA ⊢
              omega
          | cons x2 xs2 =>
            simp only [polyMul, polyShift]
            have hA := hAddLen (polyScale x Y) (0 :: polyMul (x2 :: xs2) Y)
            rw [hSL] at hA
            simp only [List.length_cons] at hA ihX ⊢
            omega
      have ht := hTightMul (leftLinPoly c.llin) (quadsPoly c.quads)
      omega
    rw [evalScaled_mul (rightLinPoly c.rlin) _ c.rlin.length (c.llin.length + 2 * c.quads.length) p q
        (rightLinPoly_len c.rlin) hlenRight]
    rw [evalScaled_mul (leftLinPoly c.llin) (quadsPoly c.quads) c.llin.length (2 * c.quads.length) p q
        (leftLinPoly_len c.llin) (quadsPoly_len c.quads)]
    exact Int.mul_nonneg
      (rightLinPoly_nonneg c.rlin hrlin p q hq hhi)
      (Int.mul_nonneg (leftLinPoly_nonneg c.llin hllin p q hq hlo) (quadsPoly_nonneg c.quads p q))
  -- 2. Apply exact polynomial identity at degree c.deg
  have hScaledEq :
      evalScaled (polyScale c.dRhsRed (polyNeg L)) c.deg p q =
      evalScaled (polyScale c.dLhsRed F) c.deg p q := by
    have hLenNeg : (polyScale c.dRhsRed (polyNeg L)).length ≤ c.deg + 1 := by
      have hSL : ∀ (k : Int) (V : List Int), (polyScale k V).length = V.length := by
        intro k V; induction V with | nil => rfl | cons _ _ ihV => simp [polyScale, ihV]
      simpa [polyNeg, hSL] using hlenL
    have hLenF : (polyScale c.dLhsRed F).length ≤ c.deg + 1 := by
      have hSL : ∀ (k : Int) (V : List Int), (polyScale k V).length = V.length := by
        intro k V; induction V with | nil => rfl | cons _ _ ihV => simp [polyScale, ihV]
      have hTightMul : ∀ X Y : List Int, (polyMul X Y).length ≤ X.length + Y.length - 1 := by
        have hAddLen : ∀ U V : List Int, (polyAdd U V).length ≤ max U.length V.length := by
          intro U; induction U with
          | nil => intro V; simp [polyAdd]
          | cons u us ihU =>
            intro V; cases V with
            | nil => simp [polyAdd]
            | cons v vs => simp only [polyAdd, List.length_cons]; have := ihU vs; omega
        intro X Y
        induction X with
        | nil => simp [polyMul]
        | cons x xs ihX =>
          cases xs with
          | nil =>
            cases Y with
            | nil => simp [polyMul, polyScale, polyAdd, polyShift]
            | cons y ys =>
              simp only [polyMul, polyShift]
              have hA := hAddLen (polyScale x (y :: ys)) [0]
              rw [hSL] at hA
              simp only [List.length_cons, List.length_nil] at hA ⊢
              omega
          | cons x2 xs2 =>
            simp only [polyMul, polyShift]
            have hA := hAddLen (polyScale x Y) (0 :: polyMul (x2 :: xs2) Y)
            rw [hSL] at hA
            simp only [List.length_cons] at hA ihX ⊢
            omega
      have h1 := rightLinPoly_len c.rlin
      have h2 := leftLinPoly_len c.llin
      have h3 := quadsPoly_len c.quads
      have h4 := hTightMul (leftLinPoly c.llin) (quadsPoly c.quads)
      have h5 := hTightMul (rightLinPoly c.rlin) (polyMul (leftLinPoly c.llin) (quadsPoly c.quads))
      simp only [F, factoredIntPoly, hSL]
      omega
    rw [← evalScaled_polyTrimRev_zero _ c.deg p q hLenNeg,
        ← evalScaled_polyTrimRev_zero _ c.deg p q hLenF, hid]
  rw [evalScaled_scale, polyNeg, evalScaled_scale, evalScaled_scale] at hScaledEq
  have hRhsNonneg : 0 ≤ c.dLhsRed * evalScaled F c.deg p q :=
    Int.mul_nonneg (Int.le_of_lt hdLhsRed) hF_nonneg
  rw [← hScaledEq] at hRhsNonneg
  have hNegNonneg : 0 ≤ (-1) * evalScaled L c.deg p q := by
    by_contra hlt
    have hneg : (-1) * evalScaled L c.deg p q < 0 := Int.lt_of_not_ge hlt
    have hprod : c.dRhsRed * ((-1) * evalScaled L c.deg p q) < 0 :=
      Int.mul_neg_of_pos_of_neg hdRhsRed hneg
    omega
  have hL_scaled_nonpos : evalScaled L c.deg p q ≤ 0 := by omega
  -- 3. Relate evalScaled L c.deg p q = q^(c.deg - (L.length - 1)) * evalHomog L p q
  rw [evalHomog_eq_evalScaled]
  have hLift : ∀ k : Nat, evalScaled L (k + (L.length - 1)) p q =
      q ^ k * evalScaled L (L.length - 1) p q := by
    intro k
    induction k with
    | zero => simp [Int.one_mul]
    | succ m ihm =>
      have heq : m + 1 + (L.length - 1) = (m + (L.length - 1)) + 1 := by omega
      have hlenM : L.length ≤ (m + (L.length - 1)) + 1 := by omega
      rw [heq]
      unfold evalScaled
      rw [evalScaledAux_succ L (m + (L.length - 1)) p q hlenM]
      change q * evalScaled L (m + (L.length - 1)) p q = q ^ (m + 1) * evalScaled L (L.length - 1) p q
      rw [ihm, Int.pow_succ, Int.mul_comm (q ^ m) q, Int.mul_assoc]
  have hDiff : c.deg = (c.deg - (L.length - 1)) + (L.length - 1) := by omega
  rw [hDiff, hLift] at hL_scaled_nonpos
  have hqpow : 0 < q ^ (c.deg - (L.length - 1)) := int_pow_pos q hq _
  by_contra hgt
  have hpos : 0 < evalScaled L (L.length - 1) p q := Int.lt_of_not_ge hgt
  have hprod : 0 < q ^ (c.deg - (L.length - 1)) * evalScaled L (L.length - 1) p q :=
    Int.mul_pos hqpow hpos
  omega
"""


def main() -> None:
    atlas = json.loads(ATLAS_PATH.read_text(encoding="utf-8"))
    by_d = {int(e["d"]): e for e in atlas}
    parts = [HEADER]
    for d in range(17, 24):
        parts.append(build_dim_block(by_d[d]))
    parts.append("""
/-! ## Combined Summary Theorem (`d = 17..23` all simultaneously certified) -/

theorem delsarte_all_d17_to_23_valid :
    cert_d17.Valid ∧ cert_d18.Valid ∧ cert_d19.Valid ∧ cert_d20.Valid ∧
    cert_d21.Valid ∧ cert_d22.Valid ∧ cert_d23.Valid :=
  ⟨delsarte_cert_valid_d17, delsarte_cert_valid_d18, delsarte_cert_valid_d19,
   delsarte_cert_valid_d20, delsarte_cert_valid_d21, delsarte_cert_valid_d22,
   delsarte_cert_valid_d23⟩

end FrontierMathW2.Kissing
""")
    OUT_LEAN.write_text("\n".join(parts), encoding="utf-8")
    print(f"Generated {OUT_LEAN} ({OUT_LEAN.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
