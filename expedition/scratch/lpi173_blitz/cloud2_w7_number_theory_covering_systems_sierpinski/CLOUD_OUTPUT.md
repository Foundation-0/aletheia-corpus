## 1. Theorem — Exact 2-adic law for lacunary cubic-orbit Hankel minors

1. Let \(a,b,c,d,u\in\mathbb Z\), with \(bcdu\ne0\).
2. Define \(r_0=0,\quad r_{n+1}=ar_n^3+br_n^2+cr_n+d,\quad x_n=u+r_n\).
3. Write \(m=v_2(d),\ s=v_2(c),\ t=v_2(b),\ w=v_2(u)\).
4. Assume \(0<s<m+t,\quad t<m,\quad w<m\).
5. For arbitrary \(0\le i<j<k\), form \(D_{ijk}=\det(x_{\ell+h})_{\ell\in(i,j,k),\,0\le h\le2}\).
6. **Exact law:** \(\boxed{v_2(D_{ijk})=3m+(2i+j)s+t+w}\).
7. In particular, every such determinant is nonzero.
8. The valuation is independent of both \(k\) and the cubic coefficient \(a\).
9. The consecutive specialization gives \(v_2(D_{n,n+1,n+2})=3m+(3n+1)s+t+w\).
10. The proof factors the determinant into three orbit differences and a residual factor of exact valuation \(t+w\).
11. All four strict inequalities are individually sharp, with formally verified counterexamples below.
12. **Novelty:** independently derived here for arbitrary lacunary cubic-orbit minors. Worldwide publication priority remains unverified.

**Verification completed:** Lean 4.36.0, `-DwarningAsError=true`, exit code 0. Python passed 15,300 positive cases and four negative boundary controls.

## 2. Complete standalone Lean 4.36.0

```lean
import Init

namespace Cubic

def D (n : Nat) (x : Int) := (2:Int)^n ∣ x
def V (n : Nat) (x : Int) := D n x ∧ ¬ D (n+1) x

variable {i j k m s t : Nat} {x y : Int}

theorem V.ne (h : V i x) : x ≠ 0 := by
  rintro rfl
  exact h.2 (Int.dvd_zero _)

theorem D.down (h : D j x) (e : i ≤ j) : D i x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le e
  exact Int.dvd_trans (by rw [Int.pow_add]; exact Int.dvd_mul_right _ _) h

theorem D.mul (h : D i x) (g : D j y) : D (i+j) (x*y) := by
  unfold D
  rw [Int.pow_add]
  exact Int.mul_dvd_mul h g

theorem D.times (h : D i x) (y : Int) : D i (x*y) :=
  Int.dvd_mul_of_dvd_left h

theorem D.plus (h : D i x) (g : D i y) : D i (x+y) :=
  Int.dvd_add h g

theorem V.perturb (h : V i x) (g : D (i+1) y) : V i (x+y) := by
  refine ⟨h.1.plus (g.down (by omega)), fun e => h.2 ?_⟩
  have q := Int.dvd_sub e g
  rwa [Int.add_sub_cancel] at q

theorem V.mul (h : V i x) (g : V j y) : V (i+j) (x*y) := by
  refine ⟨h.1.mul g.1, ?_⟩
  obtain ⟨⟨a, rfl⟩, ha⟩ := h
  obtain ⟨⟨b, rfl⟩, hb⟩ := g
  unfold D at *
  rw [show (2:Int)^i*a*(2^j*b) = 2^(i+j)*(a*b) by rw [Int.pow_add]; grind]
  have cancel (n : Nat) (u : Int) :
      (2:Int)^(n+1) ∣ 2^n*u ↔ u%2 = 0 := by
    rw [Int.pow_succ, Int.mul_dvd_mul_iff_left (Int.pow_ne_zero (by decide)),
        Int.dvd_iff_emod_eq_zero]
  rw [cancel] at ha hb ⊢
  rw [Int.mul_emod, show a%2 = 1 by omega, show b%2 = 1 by omega]
  decide

structure Poly where
  a : Int
  b : Int
  c : Int
  d : Int

variable (p : Poly)

def f (x : Int) := p.d + x*(p.c + x*(p.b + x*p.a))
def L (x y : Int) := p.c + ((x+y)*p.b + (x*x+x*y+y*y)*p.a)
def H (x y z : Int) := p.b + (x+y+z)*p.a

def r : Nat → Int
  | 0 => 0
  | n+1 => f p (r n)

structure Good (m s t : Nat) : Prop where
  hd : V m p.d
  hc : V s p.c
  hb : V t p.b
  pos : 0 < s
  low : t < m
  high : s < m+t

variable {p} (g : Good p m s t)
include g

theorem ball (n : Nat) : D m (r p n) := by
  induction n with
  | zero => exact Int.dvd_zero _
  | succ n ih => exact g.hd.1.plus (ih.times _)

theorem slope (i j : Nat) : V s (L p (r p i) (r p j)) := by
  have a := ball g i
  have b := ball g j
  have lo := g.low
  have hi := g.high
  apply g.hc.perturb
  apply D.plus
  · exact ((a.plus b).mul g.hb.1).down (by omega)
  · exact ((((a.mul a).plus (a.mul b)).plus (b.mul b)).times _).down (by omega)

theorem bend (i j k : Nat) : V t (H p (r p i) (r p j) (r p k)) :=
  g.hb.perturb (((((ball g i).plus (ball g j)).plus (ball g k)).times _).down g.low)

omit g in
theorem diff (p : Poly) (x y : Int) : f p y - f p x = (y-x)*L p x y := by
  unfold f L
  grind

theorem gap (e : i < j) : V (m+i*s) (r p j - r p i) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [r, r, Int.sub_zero, Nat.zero_mul, Nat.add_zero]
      have h : f p (r p j) = p.d + r p j * L p 0 (r p j) := by
        unfold f L
        grind
      rw [h]
      exact g.hd.perturb (((ball g j).mul (slope g 0 j).1).down
        (Nat.add_le_add_left g.pos m))
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [r, r, diff, Nat.succ_mul, ← Nat.add_assoc]
      exact (ih (by omega)).mul (slope g i j)

def det (a b c d e f g h i : Int) :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def R (x X U A P Q C T W : Int) :=
  (U-(x*P)*A)*T + (x*A-X)*(T*Q + W*(A*C))

omit g in
theorem factor (u : Int) {x y z X Y Z U V' W A B C P Q T S : Int}
    (a : Y-X = (y-x)*A) (b : Z-Y = (z-y)*B)
    (c : V'-U = (Y-X)*P) (d : W-V' = (Z-Y)*Q)
    (e : B-A = (z-x)*T) (h : Q-P = (z-x)*C*S) :
    det (u+x) (u+X) (u+U) (u+y) (u+Y) (u+V') (u+z) (u+Z) (u+W) =
    (y-x)*(z-x)*(z-y)*R (u+x) (u+X) (u+U) A P Q C T S := by
  unfold det R
  grind only

def minor (p : Poly) (u : Int) (i j k : Nat) :=
  let x := fun n => u + r p n
  det (x i) (x (i+1)) (x (i+2))
      (x j) (x (j+1)) (x (j+2))
      (x k) (x (k+1)) (x (k+2))

theorem law {u : Int} {w : Nat} (hu : V w u) (hw : w < m)
    (ij : i < j) (jk : j < k) :
    V (m+i*s+(m+i*s)+(m+j*s)+(w+t)) (minor p u i j k) := by
  have step (l n : Nat) : r p (n+1) - r p (l+1) =
      (r p n - r p l)*L p (r p l) (r p n) := diff p _ _
  have change (x y z : Int) : L p y z - L p x y = (z-x)*H p x y z := by
    unfold L H
    grind
  have e := change (r p (i+1)) (r p (j+1)) (r p (k+1))
  rw [step i k] at e
  have h (l n : Nat) : D 1 (L p (r p l) (r p n)) :=
    (slope g l n).1.down g.pos
  have v (l : Nat) : V w (u+r p l) := hu.perturb ((ball g l).down hw)
  unfold minor
  dsimp only
  rw [factor u (step i j) (step j k) (step (i+1) (j+1))
    (step (j+1) (k+1)) (change _ _ _) e]
  apply V.mul (((gap g ij).mul (gap g (Nat.lt_trans ij jk))).mul (gap g jk))
  unfold R
  apply V.perturb
  · apply V.mul _ (bend g i j k)
    rw [Int.sub_eq_add_neg]
    exact (v _).perturb (Int.dvd_neg.mpr (((v i).1.times _).mul (h _ _)))
  · rw [Nat.add_assoc]
    exact D.mul (Int.dvd_sub ((v i).1.times _) (v (i+1)).1)
      (((bend g i j k).1.mul (h _ _)).plus
       ((bend g (i+1) (j+1) (k+1)).1.mul ((h _ _).times _)))

def Miss (n v : Nat) (x : Int) := ¬ V n x ∧ V v x

omit g in
theorem boundaries :
    Miss 8 10 (minor ⟨1,2,2,2⟩ 1 1 2 3) ∧
    Miss 4 6 (minor ⟨1,1,2,2⟩ 1 0 1 2) ∧
    Miss 3 10 (minor ⟨1,1,1,2⟩ 1 0 1 2) ∧
    Miss 9 11 (minor ⟨1,1,2,4⟩ 4 0 1 2) := by
  unfold Miss V D
  decide

end Cubic
```

**Sharpness certificates**

| Relaxed boundary | \((a,b,c,d,u)\) | \((i,j,k)\) | Predicted | Actual |
|---|---|---|---:|---:|
| \(t=m\) | \((1,2,2,2,1)\) | \((1,2,3)\) | 8 | 10 |
| \(s=m+t\) | \((1,1,2,2,1)\) | \((0,1,2)\) | 4 | 6 |
| \(s=0\) | \((1,1,1,2,1)\) | \((0,1,2)\) | 3 | 10 |
| \(w=m\) | \((1,1,2,4,4)\) | \((0,1,2)\) | 9 | 11 |

Each example satisfies the other three strict inequalities.

## 3. Independent exact Python oracle

Uses the six-term Leibniz determinant expansion and integer bit operations. Verified under `python3 -O`.

```python
from itertools import combinations, permutations

def val(n):
    if not n:
        raise ValueError("zero")
    return (n & -n).bit_length() - 1

def test(a, b, c, d, u, rows, excess=0):
    x = [u]
    for _ in range(max(rows) + 2):
        y = x[-1] - u
        x.append(u + a*y**3 + b*y**2 + c*y + d)
    i, j, k = rows
    det = 0
    for l, q, r in permutations(range(3)):
        sign = (q-l)*(r-l)*(r-q)//2
        det += sign*x[i+l]*x[j+q]*x[k+r]
    pred = 3*val(d) + (2*i+j)*val(c) + val(b) + val(u)
    if val(det) != pred + excess:
        raise ArithmeticError((a, b, c, d, u, rows, pred, val(det)))

count = 0
for m in range(2, 6):
    for t in range(m):
        for s in range(1, m+t):
            for w in range(m):
                for a in (-3, 1, 2):
                    for rows in combinations(range(6), 3):
                        test(a, -3 << t, 5 << s, 3 << m, -1 << w, rows)
                        count += 1
test(1, 2, 2, 2, 1, (1, 2, 3), 2)
test(1, 1, 2, 2, 1, (0, 1, 2), 2)
test(1, 1, 1, 2, 1, (0, 1, 2), 7)
test(1, 1, 2, 4, 4, (0, 1, 2), 2)
print(count, "positive cases and 4 boundary controls passed")
```

Actual output:

```text
15300 positive cases and 4 boundary controls passed
```

## 4. Headliner JSON

```json
{
  "title": "Exact 2-adic rigidity of lacunary cubic-orbit Hankel minors",
  "tex": "v_2(D_{ijk})=3m+(2i+j)s+t+w",
  "text": "Every three-row Hankel minor of the translated cubic orbit has an exact finite valuation independent of the final row index and cubic coefficient, provided 0<s<m+t, t<m and w<m. All four strict bounds are individually sharp.",
  "evidence": "Pure Init Lean 4.36.0 compiled with warningAsError=true, exit 0. No proof placeholders or custom axioms. Independent exact Python verification passed 15300 positive cases and four boundary controls. Publication priority unverified.",
  "problem": "Determine exact valuations and nonvanishing of arbitrarily spaced nonlinear recurrence Hankel minors."
}
```