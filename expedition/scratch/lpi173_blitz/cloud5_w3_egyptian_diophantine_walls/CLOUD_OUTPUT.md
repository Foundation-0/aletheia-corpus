## 1. Target A — Exact 2-adic determinants of nested nonlinear differences

**Status: Lean 4.36.0 verified. All three Python verification runs passed.**

1. Let \(B(x)=1+x+x^2\) and \(P\in\mathbb Z[x]\) be arbitrary.
2. Define the nonlinear polynomial \(F_P(x)=x+4(B(x)+2P(x))\).
3. Construct any finite ordered binary tree \(T\), independently labeling its leaves by pairs \((P,n)\), \(n\ge1\).
4. At each leaf define \(D_{P,n}(x)=F_P^{\circ n}(x)-x\).
5. At each internal vertex define \(D_{(L,R)}(x)=D_L(x+D_R(x))-D_L(x)\).
6. Set \(W(T)=\sum_{\ell\text{ leaf}}(2+v_2(n_\ell))\).
7. **Structural theorem.** There exists \(Q_T\in\mathbb Z[x]\) with \(D_T=2^{W(T)}(B+2Q_T)\).
8. Define \(\displaystyle M_T(a,b,c)=\det\begin{pmatrix}1&a&D_T(a)\\1&b&D_T(b)\\1&c&D_T(c)\end{pmatrix}\).
9. **Exact valuation theorem.** For pairwise distinct integers \(a,b,c\),
10. \(\displaystyle \boxed{v_2(M_T(a,b,c))=W(T)+v_2((b-a)(c-a)(c-b)).}\)
11. **Orbit specialization.** For \(x_{j+1}=F_P(x_j)\), arbitrary \(x_0\in\mathbb Z\), and \(i<j<k\),
12. \(\displaystyle \boxed{v_2(M_T(x_i,x_j,x_k))=W(T)+6+v_2((j-i)(k-i)(k-j)).}\)
13. **Sharpness.** Replacing \(4\) by \(2\), with \(P=0,n=2,(a,b,c)=(0,2,4)\), gives \(6528=2^7\cdot51\), exceeding the analogous prediction of \(6\).
14. **Novelty.** I derived the arbitrary-tree odd-quotient identity independently. [Poonen (2014)](https://doi.org/10.1112/blms/bdu010) establishes related difference-operator divisibility. My literature search found no identical theorem, but worldwide priority remains unestablished.
15. **Scope.** Arbitrary degrees, independent leaf polynomials, positive iteration lengths and unbounded nesting are covered. Classification of all admissible coefficient classes remains open here.

## 2. Complete Lean 4.36.0 source

Verified against the official release, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with exit code **0**. The proof establishes exact integer factorizations with odd quotients. `Gap` represents every positive integer as \((2k+1)2^e\).

No additional axioms are declared. Lean's dependency audit reports only its standard foundational dependencies `propext`, `Classical.choice`, and `Quot.sound`.

```lean
import Init

abbrev MapZ := Int → Int
inductive P : MapZ → Prop where
  | c (a : Int) : P (fun _ => a)
  | x : P (fun x => x)
  | add {f g} : P f → P g → P (fun x => f x + g x)
  | mul {f g} : P f → P g → P (fun x => f x * g x)

theorem subP {f g : MapZ} (a : P f) (b : P g) : P (fun x => f (g x)) := by
  induction a with
  | c z => exact .c z
  | x => exact b
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem diff {p u v : MapZ} (h : P p) (a : P u) (b : P v) :
    ∃ q, P q ∧ ∀ x, p (u x) = p (v x) + (u x - v x) * q x := by
  induction h with
  | c z => exact ⟨_, .c 0, by intro x; grind⟩
  | x => exact ⟨_, .c 1, by intro x; grind⟩
  | add _ _ i j =>
    obtain ⟨_, r, e⟩ := i
    obtain ⟨_, s, d⟩ := j
    exact ⟨_, r.add s, by intro x; grind⟩
  | @mul f g hf hg i j =>
    obtain ⟨_, r, e⟩ := i
    obtain ⟨_, s, d⟩ := j
    exact ⟨_, (r.mul (subP hg a)).add ((subP hf b).mul s), by intro x; grind⟩

def B (x : Int) := 1 + x + x*x
def H (p : MapZ) (x : Int) := B x + 2*p x
def F (t : Int) (p : MapZ) (x : Int) := x + 4*t*H p x
theorem hp {p} (h : P p) : P (H p) :=
  (((P.c 1).add .x).add (P.x.mul .x)).add ((P.c 2).mul h)
theorem fp (t) {p} (h : P p) : P (F t p) :=
  P.x.add ((P.c (4*t)).mul (hp h))

theorem delta {p q} (a : P p) (b : P q) (t : Int) :
    ∃ r, P r ∧ ∀ x, H p (F t q x) = H p x + 4*t*H r x := by
  obtain ⟨r, c, e⟩ := diff a (fp t b) P.x
  refine ⟨_, b.add (((P.x.add ((P.c (2*t)).mul (hp b))).add c).mul (hp b)), ?_⟩
  intro x
  unfold F H B at *
  grind

def it (f : MapZ) : Nat → MapZ
  | 0 => fun x => x
  | n+1 => fun x => f (it f n x)

theorem plus (f : MapZ) (n m : Nat) (x : Int) :
    it f (n+m) x = it f m (it f n x) := by
  induction m with
  | zero => rfl
  | succ m i => simp [it, i]

def Good (f : MapZ) (n : Nat) (t : Int) :=
  ∃ p, P p ∧ ∀ x, it f n x = F t p x

theorem twice {f n t} (h : Good f n t) : Good f (n+n) (t*2) := by
  obtain ⟨p,a,e⟩ := h
  obtain ⟨r,b,d⟩ := delta a a t
  refine ⟨_, a.add ((P.c t).mul (hp b)), ?_⟩
  intro x
  rw [plus, e, e, F, d]
  unfold F H
  grind

abbrev Gap := Nat × Nat
def len (u : Gap) := (2*u.1+1) * 2^u.2
def wt (u : Gap) : Int := 2^u.2

theorem lift {p} (a : P p) (u : Gap) : Good (F 1 p) (len u) (wt u) := by
  obtain ⟨k,e⟩ := u
  change Good (F 1 p) ((2*k+1)*2^e) (2^e)
  induction e with
  | succ e i =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, Int.pow_succ]
    exact twice i
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Int.pow_zero]
    have one : Good (F 1 p) 1 1 := ⟨_,a,fun _ => rfl⟩
    induction k with
    | zero => exact one
    | succ k i =>
      obtain ⟨q,b,g⟩ := i
      obtain ⟨s,c,j⟩ := twice one
      obtain ⟨r,d,h⟩ := delta c b 1
      refine ⟨_, (b.add (hp c)).add ((P.c 4).mul (hp d)), ?_⟩
      intro x
      rw [show 2*(k+1)+1 = (2*k+1)+(1+1) by omega, plus, j, g, F, h]
      unfold F H
      grind

inductive Tree where
  | leaf (p : MapZ) (h : P p) (u : Gap)
  | fork (l r : Tree)

def D : Tree → MapZ
  | .leaf p _ u => fun x => it (F 1 p) (len u) x - x
  | .fork l r => fun x => D l (x + D r x) - D l x

def cost : Tree → Nat
  | .leaf _ _ u => 2 + u.2
  | .fork l r => cost l + cost r

theorem norm (T : Tree) :
    ∃ t p, P p ∧ (2:Int)^cost T = 4*t ∧ ∀ x, D T x = 4*t*H p x := by
  induction T with
  | leaf p a u =>
    obtain ⟨q,b,g⟩ := lift a u
    refine ⟨wt u,q,b,?_,?_⟩
    · rw [cost, Int.pow_add]; rfl
    · intro x; simp only [D, g, F]; grind
  | fork l r i j =>
    obtain ⟨t,p,a,e,g⟩ := i
    obtain ⟨s,q,b,h,k⟩ := j
    obtain ⟨w,c,d⟩ := delta a b s
    refine ⟨4*t*s,w,c,?_,?_⟩
    · rw [cost, Int.pow_add, e, h]; grind
    · intro x
      simp only [D, g, k]
      unfold F at d
      grind

def det (T : Tree) (a b c : Int) :=
  (b-a)*(D T c - D T a) - (c-a)*(D T b - D T a)

theorem sharp (T : Tree) (a b c : Int) :
    ∃ z : Int, det T a b c = 2^cost T * (b-a)*(c-a)*(c-b)*(1+2*z) := by
  obtain ⟨t,p,h,e,g⟩ := norm T
  obtain ⟨q,j,d⟩ := diff h P.x (.c a)
  obtain ⟨r,_,f⟩ := diff j P.x (.c b)
  refine ⟨r c, ?_⟩
  unfold det
  rw [g, g, g, e]
  unfold H B
  grind

theorem gap {p} (a : P p) (u : Gap) (x : Int) :
    ∃ k : Int, it (F 1 p) (len u) x - x = 4*wt u*(1+2*k) := by
  obtain ⟨q,b,h⟩ := lift a u
  rw [h, F]
  unfold H B
  have : (x*x)%2 = x%2 := by
    rw [Int.mul_emod]
    have : x%2 = 0 ∨ x%2 = 1 := by omega
    grind
  have : x + x*x = 2*((x + x*x)/2) := by omega
  exact ⟨(x+x*x)/2 + q x, by grind⟩

theorem orbit (T : Tree) {p} (h : P p) (x : Int) (u v w : Gap)
    (s : len u + len v = len w) :
    ∃ z : Int, det T x (it (F 1 p) (len u) x) (it (F 1 p) (len w) x) =
      2^(cost T + 6 + u.2 + w.2 + v.2)*(1+2*z) := by
  obtain ⟨r,e⟩ := sharp T x (it (F 1 p) (len u) x) (it (F 1 p) (len w) x)
  obtain ⟨a,i⟩ := gap h u x
  obtain ⟨b,j⟩ := gap h w x
  obtain ⟨c,k⟩ := gap h v (it (F 1 p) (len u) x)
  rw [← plus, s] at k
  rw [e,i,j,k]
  simp only [Int.pow_add, wt]
  refine ⟨a*(1+2*b)*(1+2*c)*(1+2*r)+b*(1+2*c)*(1+2*r)+c*(1+2*r)+r, ?_⟩
  grind

def small (x : Int) := x + 2*B x
def bad (x : Int) := small (small x) - x
example : 2*(bad 4-bad 0)-4*(bad 2-bad 0) = 2^7*51 := by decide
```

## 3. Independent Python verification oracle

The oracle directly evaluates the defining nonlinear recurrences. Smaller cases use unrestricted integers and exact `Fraction` quotients. Larger cases use exact residues modulo \(2^{128}\), with the predicted valuation checked to be below 128.

```python
from fractions import Fraction
from random import Random

def v(x):
    if not x:
        raise ValueError("zero")
    return (x & -x).bit_length() - 1

def check(ok, data):
    if not ok:
        raise ArithmeticError(data)

def step(x, p):
    y = 0
    for c in p:
        y = y*x+c
    return x+4*(1+x+x*x+2*y)

def D(t, x, m):
    a, b = t
    if isinstance(a, int):
        y = x
        for _ in range(a):
            y = step(y, b)
            if m:
                y %= m
        return y-x
    return D(a, x+D(b, x, m), m)-D(a, x, m)

def cost(t):
    a, b = t
    return 2+v(a) if isinstance(a, int) else cost(a)+cost(b)

def det(f, a, b, c):
    u = f(a)
    return (b-a)*(f(c)-u)-(c-a)*(f(b)-u)

def test(t, a, b, c, bits=0, expected=None):
    V = (b-a)*(c-a)*(c-b)
    e = cost(t)+v(V)
    if expected is not None:
        check(e == expected, (e, expected))
    check(not bits or bits > e, e)
    d = det(lambda x: D(t, x, (1 << bits) if bits else 0), a, b, c)
    check(v(d) == e, (t, a, b, c, e, d))
    if not bits:
        q = Fraction(d, V << cost(t))
        check(q.denominator == 1 and q.numerator % 2, t)

def run(seed):
    r = Random(seed)
    def poly():
        return [r.randrange(-5, 6) for _ in range(r.randrange(5))]
    def tree(k):
        if k == 1:
            return r.randrange(1, 34), poly()
        j = r.randrange(1, k)
        return tree(j), tree(k-j)
    for n in range(1, 8):
        for p in ([], [-1, 2], [1, 0, -2, 1]):
            test((n, p), -3, 1, 9)
    for _ in range(50):
        a, b, c = r.sample(range(-32, 33), 3)
        l, q, s = [(1, poly()) for _ in range(3)]
        for t in ((l, (q, s)), ((l, q), s)):
            test(t, a, b, c)
        test(tree(8), a, b, c, 128)
        p, x = poly(), [a]
        for i in range(64):
            x.append(step(x[-1], p) % (1 << 128))
        i, j, k = sorted(r.sample(range(65), 3))
        t = tree(5)
        e = cost(t)+6+v((j-i)*(k-i)*(k-j))
        test(t, x[i], x[j], x[k], 128, e)
    def small(x):
        return x+2*(1+x+x*x)
    for a in range(0, 8, 2):
        for f, e in ((lambda x: small(small(x))-x, 2),
                     (lambda x: 4*(1+x+x**3), 2),
                     (lambda x: 4*(step(x, [])**2-x*x), 4)):
            d = det(f, a, a+2, a+4)
            check(d != 0 and v(d) > e+4, (a, d))
    print(seed, "221 positive, 12 negative PASS")

for seed in range(4):
    run(seed)
```

**Executed verification results**

I interpreted `3x R4` as three interpreter configurations, each executing four deterministic verification rounds.

| Configuration | Positive checks | Negative checks | Result |
|---|---:|---:|---|
| Python 3.12.14 | 884 | 48 | PASS |
| Python `-O` | 884 | 48 | PASS |
| Python `-OO` | 884 | 48 | PASS |
| **Total** | **2,652** | **144** | **PASS** |

The 12 distinct negative controls cover three weakened hypotheses across four input triples. All checks remain active under optimization.

## 4. Headliner JSON

```json
{
  "title": "Exact 2-adic Vandermonde valuations for arbitrarily nested nonlinear orbit differences",
  "tex": "v_2(M_T(a,b,c))=\\sum_{\\ell\\in L(T)}(2+v_2(n_\\ell))+v_2((b-a)(c-a)(c-b))",
  "text": "Every finite ordered binary tree of independently parameterized nonlinear polynomial orbit differences admits an exact normalized odd determinant quotient, independent of tree shape.",
  "evidence": "Lean 4.36.0 Pure Init exit 0. Exact structural factorization, determinant law, orbit specialization and boundary example verified. Python 3x4 rounds passed with 2652 positive checks and 12 distinct negative controls. Publication priority unconfirmed.",
  "problem": "Classify the integral polynomial residue classes and step sizes for which arbitrary nested nonlinear differences preserve exact normalized Vandermonde valuations."
}
```