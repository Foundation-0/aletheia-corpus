## 1. Verification summary

1. **Lean 4.36.0 — PASS**, 23 verified theorems.
2. Sole import is `Init`.
3. Kernel checking passed at trust level zero.
4. All theorem dependencies satisfy the requested axiom whitelist.
5. Zero prohibited proof shortcuts.
6. Exact rational arithmetic throughout the master criterion.
7. Orbifold weight derived from the three fibre balances and ramification hypothesis.
8. Master slope inequality proved for nonnegative λ.
9. All five requested classical exponents verified.
10. General shift and block criteria verified.
11. All seven polynomial identities proved over arbitrary commutative rings.
12. Moving-step and exponent-two boundaries verified.
13. Pell lifting proves unbounded quadratic square-divisor ratios for consecutive triples.
14. Python passed all three modes, rejecting 25 negative controls per run.
15. **Storage limitation:** the filesystem was read-only. Both sources were checked in memory and are reproduced completely below.

| Verification | Result |
|---|---|
| Lean 4.36.0, `-t0` | PASS |
| Warnings as errors | PASS |
| Axiom audit | 23/23 PASS |
| Polynomial identities | 7/7 PASS |
| Python `-I -B` | PASS |
| Python `-I -O -B` | PASS |
| Python `-I -B -W error` | PASS |
| Negative controls | 25/25 rejected per run |

**Scope.** The formalization establishes the requested exact arithmetic, ring identities and Pell obstruction. The geometric ramification formula and analytic height estimates enter as explicit hypotheses. The broader upstream abc and height-bound claims remain outside this verification.

## 2. `BelyiSyzygyMaster.lean`

```lean
import Init

namespace Belyi

def Q (d w : Rat) := d / w

-- Counts n and ramification excesses e over the three marked fibres.
theorem weight (D R s n₀ n₁ n₂ e₀ e₁ e₂ : Rat)
    (h₀ : n₀+e₀ = D) (h₁ : n₁+e₁ = D) (h₂ : n₂+e₂ = D)
    (rh : e₀+e₁+e₂+R = 2*D-2) :
    n₀+n₁+n₂-s = D+2+R-s := by grind

theorem master (d w D R s : Rat) (hd : d = D)
    (hw : w = D+2+R-s) (pos : 0 < w) :
    1 < Q d w ↔ 2+R < s := by
  rw [Q, Rat.lt_div_iff pos, Rat.one_mul]
  grind

theorem slope (d w L l h ρ E a b : Rat) (hl : 0 ≤ l)
    (lo : d*L-a ≤ h) (hi : ρ ≤ w*L+b) (abc : h ≤ l*ρ+E) :
    (d-l*w)*L ≤ E+a+l*b := by
  have := Rat.mul_le_mul_of_nonneg_left hi hl
  grind

theorem classicalValues :
    Q 1 (41/42) = 42/41 ∧ Q 1 (11/12) = 12/11 ∧
    Q 2 (3/2) = 4/3 ∧ Q 1 (1/2) = 2 := by decide +kernel

theorem hall (β : Rat) (h : 0 < 5+2*β) :
    Q 3 (5/2+β) = 6/(5+2*β) := by unfold Q; grind

-- Affine weights include the saving of one point at infinity.
def affine (D t r : Rat) := D+1-t*(1-1/r)

theorem shift (D t r : Rat) (hw : 0 < affine D t r) :
    1 < Q D (affine D t r) ↔ 1 < t*(1-1/r) := by
  rw [master D _ D 0 (1+t*(1-1/r)) rfl (by unfold affine; grind) hw]
  grind

theorem block (D k r : Rat) (hr : 0 < r) (hw : 0 < D-k+(k+1)/r) :
    affine D (k+1) r = D-k+(k+1)/r ∧
    (1 < Q D (D-k+(k+1)/r) ↔ 1 < k*(r-1)) := by
  constructor
  · unfold affine
    grind
  · rw [Q, Rat.lt_div_iff hw, Rat.one_mul]
    have : D-k+(k+1)/r < D ↔ (k+1)/r < k := by grind
    rw [this, Rat.div_lt_iff hr]
    grind

theorem budgets :
    Q 4 (affine 4 4 2) = 4/3 ∧ Q 8 (affine 8 5 2) = 16/13 ∧
    Q 3 (affine 3 3 2) = 6/5 ∧ Q 4 (affine 4 3 2) = 8/7 ∧
    Q 8 (affine 8 3 2) = 16/15 ∧ Q 8 (affine 8 4 2) = 8/7 := by
  decide +kernel

theorem moving : Q 2 (3/2+1/2) = 1 := by decide +kernel

-- At exponent two the saving cancels the affine overhead.
theorem boundary (D : Rat) (h : 0 < D) : Q D (affine D 2 2) = 1 := by
  unfold Q affine
  grind

section
variable {R : Type} [Lean.Grind.CommRing R] (x : R)

theorem four : x*(x+2)^3+(2*x+3) = (x+1)^3*(x+3) := by grind
theorem five : x*(x+2)^6*(x+4)+(6*(x+2)^4-4*(x+2)^2+1) =
    (x+1)^4*(x+3)^4 := by grind
theorem unequal : x^2*(x+3)+(3*x+1) = (x+1)^3 := by grind
theorem cheb : (2*x^2-1)^2 = 1+4*x^2*(x-1)*(x+1) := by grind
theorem elliptic : (x^4-6*x^2+1)^2+16*x^2*(x^2-1)^2 = (x^2+1)^4 := by grind
theorem disc (a b c : R) : (2*a*x+b)^2 =
    4*a*(a*x^2+b*x+c)+(b^2-4*a*c) := by grind
theorem pair : 1+(x^2-1)*(x^2+1) = x^4 := by grind
theorem step (d : R) : (x-d)*(x+d)+d^2 = x^2 := by grind
end

-- A positive norm-one unit with coordinates 1, m modulo 5m.
def UnitAt (m : Int) := ∃ u v a b : Int,
  0 < u ∧ 0 < v ∧ u^2-8*v^2 = 1 ∧ u = 1+5*m*a ∧ v = m*(1+5*b)

-- Fifth powers lift the two congruences by one digit.
theorem units (n : Nat) : UnitAt (5^(n+1)) := by
  induction n with
  | zero => exact ⟨19601,6930,784,277,by decide⟩
  | succ n ih =>
    let t : Int := 5^n
    let m := t*5
    rw [Int.pow_succ, Int.pow_succ]
    rw [Int.pow_succ] at ih
    obtain ⟨u,v,a,b,hu,hv,h,eu,ev⟩ := ih
    let B := 1+5*b
    let U := u^5+80*u^3*v^2+320*u*v^4
    let V := 5*u^4*v+80*u^2*v^3+64*v^5
    refine ⟨U,V,a*(1+m*a*(u^3+2*u^2+3*u+4))+16*t*B^2*(u^3+4*u*v^2),
      b+B*(m*a*(u^3+u^2+u+1)+16*u^2*(t*B)*v+64*(t*B)^2*v^2), ?_, ?_, ?_, ?_, ?_⟩
    · unfold U
      repeat' first | apply Int.add_pos | apply Int.mul_pos | apply Int.pow_pos | assumption | decide
    · unfold V
      repeat' first | apply Int.add_pos | apply Int.mul_pos | apply Int.pow_pos | assumption | decide
    · calc
        _ = (u^2-8*v^2)^5 := by unfold U V; grind
        _ = 1 := by rw [h]; decide
    · unfold U B m t
      rw [eu, ev]
      grind
    · unfold V B m t
      rw [eu, ev]
      grind

def Hit (m N c : Int) := ∃ x y p q z : Int,
  N < x ∧ 0 < y ∧ x^2-8*y^2 = 1 ∧ x = 3+5*p ∧ y = 1+5*q ∧
  x^2+1 = m*(c+5*z)

-- Multiplication advances the quotient by 3 modulo 5.
theorem advance {t N c : Int} (hn : 0 ≤ N) (unit : UnitAt (t*5))
    (hit : Hit (t*5) N c) : Hit (t*5) (N+1) (c+3) := by
  obtain ⟨u,v,a,b,hu,hv,h,eu,ev⟩ := unit
  obtain ⟨x,y,p,q,z,hx,hy,g,ex,ey,e⟩ := hit
  let T := 5*a*x+8*(1+5*b)*y
  refine ⟨u*x+8*v*y,v*x+u*y,p+t*T,q+t*((1+5*b)*x+5*a*y),
    z+9+2*p*T+6*(a*x+8*(b*y+q))+t*T^2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (show 0 ≤ x by omega)
    have := Int.mul_pos hv hy
    grind
  · exact Int.add_pos (Int.mul_pos hv (by omega)) (Int.mul_pos hu hy)
  · calc
      _ = (u^2-8*v^2)*(x^2-8*y^2) := by grind
      _ = 1 := by rw [h,g]; decide
  · unfold T
    grind
  · grind
  · have H : u*x+8*v*y = x+t*5*T := by unfold T; grind
    rw [H]
    have A : T = 8+5*(a*x+8*(b*y+q)) := by unfold T; grind
    grind

theorem pell (n : Nat) : ∃ c, Hit (5^(n+1)) n c := by
  induction n with
  | zero => exact ⟨2,3,1,0,0,0,by decide⟩
  | succ n ih =>
    have unit := units n
    obtain ⟨c,hc⟩ := ih
    rw [Int.pow_succ] at unit hc
    have run (i : Nat) : Hit (5^n*5) ((n : Int)+i) (c+3*i) := by
      induction i with
      | zero => simpa using hc
      | succ i ih =>
        rw [Int.natCast_succ, ← Int.add_assoc, show c+3*((i : Int)+1) = c+3*i+3 by grind]
        exact advance (by omega) unit ih
    -- A positive step count with c+3i divisible by five.
    let i := (3*c%5+5).toNat
    obtain ⟨x,y,p,q,z,hx,hy,g,ex,ey,e⟩ := run i
    have he : c+3*i = 5*((c+3*i)/5) := by unfold i; omega
    rw [Int.pow_succ, Int.pow_succ]
    refine ⟨(c+3*i)/5+z,x,y,p,q,0,by unfold i at hx; omega,hy,g,ex,ey,?_⟩
    rw [he] at e
    grind

theorem pellFamily (j : Nat) : ∃ x y : Int, (j : Int)+1 < x ∧ 0 < y ∧
    x^2-8*y^2 = 1 ∧ 5^(2*(j+1)) ∣ x^2+1 := by
  obtain ⟨c,x,y,p,q,z,hx,hy,g,_,_,e⟩ := pell (2*j+1)
  rw [show 2*j+1+1 = 2*(j+1) by omega] at e
  exact ⟨x,y,by omega,hy,g,_,e⟩

-- A square divisor alone exceeds any proposed quadratic bound.
theorem obstruction (C N : Nat) : ∃ n z : Int, N < n ∧
    z^2 ∣ n*(n+1)*(n+2) ∧ (C : Int)*n^2 < z^2 := by
  let j := C+N
  obtain ⟨x,y,hx,hy,g,k,e⟩ := pellFamily j
  rw [Nat.mul_comm 2, Int.pow_mul] at e
  let n := x^2-1
  let a : Int := 5^(j+1)
  let z := 2*x*y*a
  have hn : N < n := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) (show 0 ≤ x by omega)
    unfold n
    unfold j at hx
    grind
  have key : 2*z^2 = n*(n+1)*a^2 := by unfold z n; grind
  refine ⟨n,z,hn,⟨2*k,?_⟩,?_⟩
  · have : n+2 = a^2*k := by unfold n a; grind
    rw [this]
    grind
  · have growth (i : Nat) : 2*(i : Int) < 5^i := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [Int.pow_succ, Int.natCast_succ]
        have : 0 < (5 : Int)^i := Int.pow_pos (by decide)
        omega
    have big : 2*(C : Int) < a^2 := by
      unfold a
      rw [← Int.pow_mul]
      have := growth ((j+1)*2)
      unfold j at this ⊢
      omega
    have pos : 0 < n := by omega
    have := Int.mul_lt_mul_of_pos_left big (Int.mul_pos pos pos)
    have := Int.mul_pos pos (show 0 < a^2 by omega)
    grind

end Belyi
```

## 3. `verify_belyi_syzygy.py`

```python
from fractions import Fraction as F
from math import gcd


def check(ok):
    if not ok:
        raise ValueError("certificate failed")


def Q(d, w):
    check(w > 0)
    return F(d, w)


def ratio(d, w, p, q):
    check(Q(d, w) == F(p, q))


def weights():
    cases = [(1, F(41, 42), 42, 41), (1, F(11, 12), 12, 11),
             (2, F(3, 2), 4, 3), (1, F(1, 2), 2, 1), (2, F(3, 2)+F(1, 2), 1, 1)]
    for d, t, p, q in [(4, 4, 4, 3), (8, 5, 16, 13), (3, 3, 6, 5),
                       (4, 3, 8, 7), (8, 3, 16, 15), (8, 4, 8, 7)]:
        cases.append((d, d+1-F(t, 2), p, q))
    for d, w, p, q in cases:
        ratio(d, w, p, q)
    for i in range(-12, 21):
        b = F(i, 5)
        ratio(3, F(5, 2)+b, 6, 5+2*b)
    for k in range(1, 13):
        d = 2**(k-1)
        check(Q(d, d+1-F(2, 2)) == 1)
        for r in range(1, 10):
            w = d-k+F(k+1, r)
            check(w == d+1-(k+1)*(1-F(1, r)))
            check((Q(d, w) > 1) == (k*(r-1) > 1))
    return cases


def master(strict=True):
    for d in range(1, 9):
        for e in range(2*d-1):
            for i in range(6*d+1):
                s = F(i, 3)
                w = 3*d-e-s
                if w <= 0:
                    continue
                out = 2*d-2-e
                check(w == d+2+out-s)
                check((Q(d, w) > 1) == (s > 2+out if strict else s >= 2+out))
                for l in (0, 1, F(7, 6), Q(d, w)):
                    L, a, b = 17, F(1, 3), F(3, 4)
                    for slack in (0, F(1, 5)):
                        h, rho = d*L-a+slack, w*L+b-slack
                        E = h-l*rho+slack
                        check((d-l*w)*L <= E+a+l*b)


# Interpolation grids exceed every separate degree bound.
COEFF = [2, 6, -4, 3, 4, -6, 16, 1, 1, 4]


def polynomials(k):
    grid = range(-1, 2)
    for x in range(-4, 5):
        y = x+2
        check(x*y**3+k[0]*x+3 == (x+1)**3*(x+3))
        check(x*y**6*(x+4)+k[1]*y**4+k[2]*y**2+1 == (x+1)**4*(x+3)**4)
        check(x*x*(x+3)+k[3]*x+1 == (x+1)**3)
        check((2*x*x-1)**2 == 1+k[4]*x*x*(x-1)*(x+1))
        check((x**4+k[5]*x*x+1)**2+k[6]*x*x*(x*x-1)**2 == (x*x+1)**4)
        check(k[7]+(x*x-1)*(x*x+1) == x**4)
        for a in grid:
            check((x-a)*(x+a)+k[8]*a*a == x*x)
            check(gcd(x*x, a*a) == gcd(x, a)**2)
            for b in grid:
                for c in grid:
                    check((2*a*x+b)**2 == 4*a*(a*x*x+b*x+c)+b*b-k[9]*a*c)


def pell(u=19601, v=6930):
    x, y, m = 3, 1, 5
    for i in range(1, 7):
        check(u*u-8*v*v == 1 and u % (5*m) == 1 and v % (5*m) == m)
        check(x*x-8*y*y == 1 and (x*x+1) % m == 0 and gcd(x, y) == 1)
        if i % 2 == 0:
            n, z = x*x-1, 2*x*y*5**(i//2)
            check(2*z*z == n*(n+1)*m and z*z > (m//2)*n*n)
            check(n*(n+1)*(n+2) % (z*z) == 0)
        if i == 6:
            break
        c = (x*x+1)//m
        for _ in range(5+3*c % 5):
            x, y = u*x+8*v*y, v*x+u*y
        u, v = (u**5+80*u**3*v*v+320*u*v**4,
                5*u**4*v+80*u*u*v**3+64*v**5)
        m *= 5


def controls(cases):
    bad = [(Q, (1, 0)), (Q, (1, -1)), (master, (False,)), (pell, (19601, 6931))]
    for d, w, p, q in cases:
        bad.append((ratio, (d, w+F(1, 7), p, q)))
    for i in range(len(COEFF)):
        k = COEFF.copy()
        k[i] += 1
        bad.append((polynomials, (k,)))
    for i, (test, args) in enumerate(bad):
        try:
            test(*args)
        except ValueError:
            continue
        raise RuntimeError("accepted mutation", i)
    check(len(bad) >= 12)
    return len(bad)


if __name__ == "__main__":
    master()
    cases = weights()
    polynomials(COEFF)
    pell()
    print("R4 PASS,", controls(cases), "negative controls rejected")
```

## 4. JSON headliner

```json
{
  "title": "Belyi–Syzygy Master Criterion and Pell Boundary Obstruction",
  "tex": "Q_{\\mathrm{syz}}=\\frac{D}{D+2+R_{\\mathrm{out}}-s}>1\\iff s>2+R_{\\mathrm{out}}\\qquad(w>0)",
  "text": "Exact rational formalization of the master criterion, slope inequality, classical exponents, shift and block thresholds, seven polynomial identities, and the exponent-two Pell obstruction. The Pell construction produces arbitrarily large n with a square divisor of n(n+1)(n+2) exceeding any prescribed constant times n squared.",
  "evidence": "Lean 4.36.0 with Init only. All 23 theorems passed at trust level zero with warnings treated as errors. Dependencies confined to propext, Classical.choice and Quot.sound. Three exact-arithmetic Python runs passed, each rejecting 25 negative controls.",
  "problem": "Belyi–Syzygy / Mason–Stothers orbifold defect criterion, including the moving-step boundary and Erdős #935 quadratic obstruction. Geometric and analytic certificate hypotheses are explicit."
}
```