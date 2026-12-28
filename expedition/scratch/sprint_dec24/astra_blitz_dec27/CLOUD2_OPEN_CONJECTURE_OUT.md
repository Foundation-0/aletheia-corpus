# Breakthrough verdict

**A machine-verified counterexample to a published conjecture, together with an exact infinite family of Zarankiewicz numbers.**

The strongest result of this investigation is

\[
\boxed{z(10,61;3,6)=301.}
\]

The published conjecture predicts **302**.

More generally, I obtained and successfully checked in Lean 4.37.1 the following theorem.

\[
\boxed{\displaystyle
z(10,61+36j;3,6+3j)=301+180j
\qquad(j\in\mathbb N).
}
\]

| Verification requirement | Result |
|---|---|
| Explicit finite counterexample | PASS |
| Matching constructive lower bound | PASS |
| Universal combinatorial upper bound | PASS |
| Infinite exact family | PASS |
| Independent standard-library Python verification | PASS |
| Lean 4.37.1 compilation | PASS |
| `Init` only | PASS |
| No `sorry`, custom axioms or `native_decide` | PASS |
| Conjecture located in published literature | PASS |
| Worldwide priority established conclusively | Unconfirmed |

**Scientific classification:** `NEW_COUNTEREXAMPLE` and `NEW_THEOREM` candidates. The mathematical statements are verified. The remaining uncertainty concerns historical priority.

There is an important prior-art qualification. Existing inequalities already imply counterexamples elsewhere in the parameter range. The especially interesting result here is the **exact 301 value**, which requires an additional obstruction beyond those published linear constraints.

---

# 1. The conjecture and its failure

## 1.1 Published source

Ankan Sadhu, *A congruence obstruction to Roman's bound for Zarankiewicz numbers*, Discrete Mathematics **350** (2027), 115552.

- [Published DOI](https://doi.org/10.1016/j.disc.2026.115552)
- [arXiv:2608.07607v2](https://arxiv.org/abs/2608.07607v2)
- [Full manuscript, Conjecture 9.1](https://arxiv.org/pdf/2608.07607v2)

I examined the November 19, 2026 version of the manuscript and verified its Crossref publication record.

Write \(z(m,n;s,t)\) for the maximum number of ones in an \(m\times n\) binary matrix containing no all-one \(s\times t\) submatrix.

Equivalently, regard the columns as subsets \(B_1,\ldots,B_n\) of an \(m\)-element ground set. Every \(s\)-subset must occur in at most \(\lambda=t-1\) columns.

Define

\[
T=\frac{\lambda\binom ms}{s+1}.
\]

Sadhu's Conjecture 9.1 predicts, for odd \(s\) under the hypotheses of Theorem B, with an \(s\)-\((m,s+1,\lambda)\) design available and

\[
1\le c\le\frac{sT}{s+2},
\qquad
c\equiv\frac{s+1}{2}\pmod s,
\]

that

\[
z(m,T-c;s,t)=\operatorname{Rom}(m,T-c)-1.
\]

Theorem A of the same paper gives, throughout this range,

\[
\operatorname{Rom}(m,T-c)
=(s+1)(T-c)+\left\lfloor\frac{2c}{s}\right\rfloor.
\]

## 1.2 Exact counterexample parameters

Take

\[
(m,n,s,t)=(10,61,3,6).
\]

Every hypothesis checks out.

| Quantity | Exact value |
|---|---:|
| \(s\) | 3, odd |
| \(\lambda=t-1\) | 5 |
| \(m\) | 10 |
| \(T=5\binom{10}{3}/4\) | 150 |
| \(c=T-n\) | 89 |
| Maximum allowed \(c\) | 90 |
| \(c\bmod 3\) | 2 |
| \(d\) of Theorem B | 3 |
| \(\mu=5\binom92\bmod3\) | 0 |
| \(\sigma(2)\) | 2 |
| \(m\mu\ne s\sigma(2)\) | \(0\ne6\) |
| Required simple \(3\)-\((10,4,5)\) design | Explicitly constructed and verified |

Consequently,

\[
\operatorname{Rom}(10,61)
=244+\left\lfloor\frac{178}{3}\right\rfloor
=303.
\]

The conjectured value is \(303-1=302\).

The actual value is

\[
\boxed{301=303-2.}
\]

**Exact counterexample margin: one edge below the conjectured equality.**

A second counterexample occurs in the symmetric case.

\[
\boxed{119\le z(10,25;3,3)\le121<122.}
\]

Here the conjecture predicts 122. I have not determined which of 119, 120 and 121 is exact.

---

# 2. Explicit extremal matrix

Number the ten rows \(0,\ldots,9\). Encode a column by the integer

\[
b=\sum_{i\in B}2^i.
\]

Thus mask 15 contains rows \(0,1,2,3\). Repeated masks represent distinct columns with identical supports, which are permitted in the Zarankiewicz problem.

## The 301-one witness

The complete 61-column matrix is encoded by

```text
15,15,464,720,960,828,47,199,775,91,203,307,659,
787,355,675,157,781,117,341,405,661,613,613,421,569,
569,345,425,425,713,841,241,961,62,782,182,310,598,
598,678,454,454,602,410,410,362,618,682,906,242,866,
348,668,236,364,716,932,248,880,944
```

Its column-size distribution is

| Column size | Multiplicity | Ones |
|---:|---:|---:|
| 4 | 5 | 20 |
| 5 | 55 | 275 |
| 6 | 1 | 6 |
| **Total** | **61** | **301** |

The triple multiplicities are

| Multiplicity | Number of row triples |
|---:|---:|
| 4 | 10 |
| 5 | 110 |
| 6 or greater | 0 |

The ten deficient triples are precisely

\[
\begin{aligned}
&(0,1,4),(0,1,5),(0,1,6),(0,1,7),\\
&(0,1,8),(0,1,9),(2,3,6),(2,3,7),\\
&(4,8,9),(5,6,7).
\end{aligned}
\]

This establishes

\[
z(10,61;3,6)\ge301.
\]

The key discovery is that the hypothetical 302-one matrix is forced into an impossible incidence configuration.

---

# 3. Structural theorem and proof

## Theorem 1 — A strengthened upper bound

For every integer \(q\ge0\),

\[
\boxed{z(10,25+36q;3,3+3q)\le121+180q.}
\]

Put

\[
\lambda=2+3q,\qquad n=25+36q.
\]

Let \(k_j\) be the size of column \(j\), and let \(E=\sum_j k_j\).

### Step A. Triple accounting

Each triple occurs at most \(\lambda\) times, hence

\[
\sum_j\binom{k_j}{3}\le120\lambda.
\tag{1}
\]

### Step B. A second inequality from row pairs

For each fixed pair of rows \(P\),

\[
\sum_{B_j\supseteq P}(k_j-2)\le8\lambda.
\]

Define the weight function

\[
w(k)=
\begin{cases}
0&k\le3,\\
1&k=4,\\
2&k\ge5.
\end{cases}
\]

For every column containing the pair,

\[
3w(k)\le2(k-2).
\]

Consequently,

\[
\sum_{B_j\supseteq P}w(k_j)
\le\left\lfloor\frac{16\lambda}{3}\right\rfloor
=10+16q.
\]

Summing over the 45 pairs gives

\[
\sum_j\binom{k_j}{2}w(k_j)
\le45(10+16q).
\tag{2}
\]

This is a specialization of the pair-incidence constraints developed by Davies, Gill and Horsley.

### Step C. The supporting inequality

For every integer \(0\le k\le10\),

\[
\binom{k}{3}+\binom{k}{2}w(k)\ge20k-70.
\tag{3}
\]

Its exact slack is

| \(k\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Slack | 70 | 50 | 30 | 11 | 0 | 0 | 0 | 7 | 22 | 46 | 80 |

Adding (1) and (2), then applying (3), gives

\[
20E-70n
\le120\lambda+45(10+16q).
\]

Therefore

\[
E\le122+180q.
\tag{4}
\]

This is exactly the conjectured value.

### Step D. Equality rigidity

Suppose equality holds in (4).

Every individual inequality used above must be tight.

In particular,

- every column has size 4, 5 or 6;
- every row triple occurs exactly \(\lambda\) times.

Write \(x,y,z\) for the respective column multiplicities.

Then

\[
\begin{aligned}
x+y+z&=25+36q,\\
4x+5y+6z&=122+180q,\\
4x+10y+20z&=240+360q.
\end{aligned}
\]

The unique solution is

\[
\boxed{(x,y,z)=(5,18+36q,2).}
\tag{5}
\]

There must be exactly two six-element columns.

### Step E. The decisive local obstruction

Fix a row \(v\).

Let \(a_v,b_v,c_v\) count the four-, five- and six-element columns containing \(v\).

Because the triple capacity is saturated, counting triples through \(v\) gives

\[
3a_v+6b_v+10c_v=36\lambda.
\]

Reducing modulo 3 yields

\[
c_v\equiv0\pmod3.
\]

But (5) forces

\[
0\le c_v\le2.
\]

Therefore \(c_v=0\) for every row.

This contradicts

\[
\sum_v c_v=6z=12.
\]

Equality is impossible. Integrality now gives

\[
\boxed{E\le121+180q.}
\qquad\square
\]

### Why the obstruction works

The global counting constraints force exactly two exceptional six-element columns. Local divisibility requires every row participating in those exceptional columns to occur in at least three of them.

That incompatibility survives arbitrarily large increases in the number of five-element columns.

---

# 4. Infinite exact construction

## Theorem 2

For every \(j\ge0\),

\[
\boxed{z(10,61+36j;3,6+3j)=301+180j.}
\]

### Construction

Start with the 61-column witness.

Define a cyclic permutation of the rows by

\[
\rho=(0\ 1\ 2\ 3\ 4\ 5\ 6\ 7\ 8),
\qquad \rho(9)=9.
\]

Take the four initial masks

\[
47,\quad107,\quad541,\quad595.
\]

Develop each through its nine cyclic translates.

This produces the following 36 columns.

```text
47,94,188,241,279,376,395,453,482,
107,179,205,214,309,345,358,410,428,
541,570,628,647,744,782,835,929,976,
595,613,665,678,714,809,818,844,916
```

They constitute a simple \(3\)-\((10,5,3)\) design.

Each extension contributes exactly

- 36 new columns,
- 180 new ones,
- three additional occurrences of every row triple.

Appending \(j\) copies gives

\[
n=61+36j,\qquad E=301+180j,
\]

with maximum triple multiplicity \(5+3j\).

Thus

\[
z(10,61+36j;3,6+3j)\ge301+180j.
\]

Theorem 1 with \(q=j+1\) supplies the reverse inequality. \(\square\)

The first few exact values are

| \(m\) | \(n\) | \(s\) | \(t\) | Roman bound | Exact value |
|---:|---:|---:|---:|---:|---:|
| 10 | 61 | 3 | 6 | 303 | **301** |
| 10 | 97 | 3 | 9 | 483 | **481** |
| 10 | 133 | 3 | 12 | 663 | **661** |
| 10 | 169 | 3 | 15 | 843 | **841** |
| 10 | 205 | 3 | 18 | 1023 | **1021** |

The exact-value theorem holds unconditionally for matrix columns with repetitions.

For \(j\ge1\), the design hypothesis of Sadhu's conjecture would require repeated quadruples. I therefore make the counterexample claim under the strict simple-design interpretation specifically for the independently verified \(10\times61\) and \(10\times25\) cases.

---

# 5. Further structural consequence

One can also obtain infinitely many counterexamples with simple designs and fixed \(s=t=3\).

Let

\[
m=10\cdot4^r,\qquad r\ge1,
\]

and set

\[
T=\frac{\binom m3}{2},
\qquad
n=\frac{2T}{5}+1,
\qquad
c=\frac{3T}{5}-1.
\]

A simple \(3\)-\((m,4,2)\) design exists by repeated doubling of the explicit ten-point design below.

The doubling construction takes two copies of a design on \(v\) points and a one-factorization \(F_0,\ldots,F_{v-2}\) of \(K_v\). Keep both internal designs. For each \(i\), combine every edge of \(F_i\) in the first copy with every edge of \(F_i\) and \(F_{i+1}\) in the second copy, taking indices modulo \(v-1\).

Every internal triple retains multiplicity two. Every mixed triple occurs twice, once for each selected matching. The cross-blocks are distinct.

The same supporting inequality gives

\[
20E\le70n+2\binom m3+
\binom m2\left\lfloor\frac{4(m-2)}3\right\rfloor.
\]

Since \(m\equiv1\pmod3\), this becomes

\[
E\le
\left\lfloor5n-\frac32-\frac{\binom m2}{30}\right\rfloor.
\]

The conjecture predicts \(5n-3\). The proven gap grows quadratically in \(m\).

For example,

\[
\boxed{z(40,1977;3,3)\le9857<9882.}
\]

That is a **25-edge gap**.

This consequence uses the previously published pair-incidence machinery. Its availability is one reason I would reserve the strongest novelty claim for Theorem 2 and its additional local obstruction.

---

# 6. Complete independent exact Python verifier

I ran this verifier successfully, including under `python -OO`. It uses standard-library integer arithmetic and explicit exceptions.

The oracle constructs the requisite quadruple designs geometrically, transposes the witness into sets of column indices, solves a pair-budget integer knapsack, enumerates all equality profiles, checks every applicable Davies–Gill–Horsley linear constraint, and verifies the impossible local incidence condition.

The search implementation used C++ simulated annealing and SciPy/HiGHS construction searches. The verifier shares no search implementation.

```python
from itertools import combinations
from collections import Counter
from math import comb

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

V = range(10)
triples = list(combinations(V, 3))

def check(cols, n, ones, hist, uniform=None):
    require(len(cols) == n, "column count")
    require(all(type(b) is int and 0 <= b < 1024 for b in cols), "mask")
    if uniform is not None:
        require(len(set(cols)) == n, "duplicate block")
        require(all(b.bit_count() == uniform for b in cols), "block size")
    # Transpose into ten sets of column indices. Preserve repeated columns.
    rows = [{j for j, b in enumerate(cols) if (b >> i) & 1} for i in V]
    require(sum(map(len, rows)) == ones, "number of ones")
    counts = Counter(len(rows[i] & rows[j] & rows[k]) for i,j,k in triples)
    require(counts == hist, counts)

seed = [15,15,464,720,960,828,47,199,775,91,203,307,659,
   787,355,675,157,781,117,341,405,661,613,613,421,569,
   569,345,425,425,713,841,241,961,62,782,182,310,598,
   598,678,454,454,602,410,410,362,618,682,906,242,866,
   348,668,236,364,716,932,248,880,944]

small = [43,481,364,625,404,614,55,199,676,712,250,93,852,
   180,824,653,773,930,293,398,338,659,542,409,843]

check(seed, 61, 301, {4:10, 5:110})
check(small, 25, 119, {1:18,2:102})

def rotate(b):
    return (b & 512) | ((b << 1) & 511) | ((b >> 8) & 1)

extra = []
for b in (47,107,541,595):
    for _ in range(9):
        extra.append(b)
        b = rotate(b)

check(extra, 36, 180, {3:120}, 5)
check(seed + extra, 97, 481, {7:10, 8:110})

def mask(S):
    return sum(1 << i for i in S)

# Two disjoint quadruple systems on the affine plane plus infinity.
Q = []
for x,y in ((0,1),(1,0),(1,1),(1,2)):
    for c in range(3):
        Q.append([9] + [i for i in range(9)
                        if (x*(i//3)+y*(i%3))%3 == c])

for a in range(9):
    for r in (1,2):
        Q.append([i for i in range(9)
                  if ((i//3-a//3)**2 + (i%3-a%3)**2)%3 == r])

p = [0,1,2,3,5,6,7,9,8,4]
first = list(map(mask, Q))
second = [mask(p[i] for i in B) for B in Q]

for d in (first,second):
    check(d, 30, 120, {1:120}, 4)

two = first + second
five = sorted(set(map(mask, combinations(V,4))) - set(two))

check(two, 60, 240, {2:120}, 4)
check(five, 150, 600, {5:120}, 4)

def check_relaxation(lam, profile):
    # Davies, Gill and Horsley, Theorem 1.2.
    for v in (1, 2):
        cap = lam * comb(10-v, 3-v)
        for k in range(3, 11):
            u = comb(k-v, 3-v)
            a = cap % u
            lhs = 0
            for i, x in profile.items():
                w = comb(i-v, 3-v) - a if i < k else u-a
                lhs += x * comb(i, v) * w
            rhs = comb(10, v) * (cap // u) * (u-a)
            require(lhs <= rhs, ("DGH", v, k, lhs, rhs))

def audit(q):
    lam, n = 2+3*q, 25+36*q
    T, rem = divmod(lam*comb(10,3), 4)
    c = T-n

    require(rem == 0 and 1 <= c and 5*c <= 3*T and c%3 == 2,
            "range")

    mu = lam*comb(9,2)%3
    sig = 4*(c%3) - 6*(2*(c%3)//3)

    require(1 <= sig < 3 and 10*mu != 3*sig, "Theorem B(7)")

    # Roman with k >= 11 has second term >= 8n.
    rom = min(
        (3*120*lam + 2*(k+1)*n*comb(k,2)) // (3*comb(k,2))
        for k in range(2,11)
    )
    require(rom == 123+180*q and 8*n > rom, "Roman")
    target = rom-1

    # Pair budget. A k-block costs k-2 units and earns w[k] points.
    w = [0,0,0,0,1,2,2,2,2,2,2]
    dp = [0]
    for t in range(1,8*lam+1):
        dp.append(max(dp[t-k+2]+w[k]
                      for k in range(3,min(10,t+2)+1)))

    cap = 120*lam + 45*dp[-1]
    gaps = [comb(k,3)+comb(k,2)*w[k] - (20*k-70)
            for k in range(11)]

    require(min(gaps) == 0 and
            [i for i,g in enumerate(gaps) if not g] == [4,5,6],
            "supporting inequality")

    require(cap == 20*target-70*n, "upper bound")

    # Equality forces triple saturation and column sizes 4,5,6.
    profiles = []
    for z in range(n+1):
        y = target-4*n-2*z
        x = n-y-z
        if min(x,y) >= 0 and 4*x+10*y+20*z == 120*lam:
            profiles.append((x,y,z))

    require(profiles == [(5,18+36*q,2)], profiles)
    x,y,z = profiles[0]

    check_relaxation(lam, {4:x,5:y,6:z})

    # Every row on a six must have a feasible saturated link.
    possible = any(
        3*i+6*j+10*h == 36*lam
        for i in range(x+1)
        for j in range(y+1)
        for h in range(1,z+1)
    )

    require(z > 0 and not possible, "row obstruction")
    print(n, lam+1, rom, target, target-1)

audit(0)
audit(1)
audit(2)

def double(D,v):
    # Round-robin matchings on v-1 residues plus the last point.
    m = v-1
    F = [[(i,m)] + [((i+k)%m,(i-k)%m) for k in range(1,v//2)]
         for i in range(m)]
    return (D + [tuple(x+v for x in B) for B in D] +
            [(a,b,c+v,d+v) for i in range(m) for a,b in F[i]
             for s in (0,1) for c,d in F[(i+s)%m]])

D = [tuple(i for i in V if b >> i & 1) for b in two]
D = double(double(D,10),20)

require(len(D) == len(set(map(mask,D))) == 4940, "simple")

C = Counter(t for B in D for t in combinations(sorted(B),3))
require(C == Counter({t:2 for t in combinations(range(40),3)}),
        "design 40")

w40 = [0]*4 + [1] + [2]*36
require(all(comb(k,3)+comb(k,2)*w40[k] >= 20*k-70
            for k in range(41)), "40 inequality")

require((70*1977+2*comb(40,3)+comb(40,2)*(152//3))//20 == 9857,
        "40 bound")

print("verified")
```

### Observed execution output

```text
25 3 123 122 121
61 6 303 302 301
97 9 483 482 481
verified
```

The five numeric columns are \(n,t,\operatorname{Rom}\), conjectured value and certified upper bound.

All arithmetic is integral. There is no floating-point error allowance.

---

# 7. Complete Lean 4.37.1 formal proof

**Successfully compiled during this investigation.**

The compiler reported

```text
Lean (version 4.37.1, x86_64-unknown-linux-gnu,
commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
```

The module proves the upper bound directly from arbitrary lists of binary columns. It also proves the construction and the infinite exact family.

The formal proof uses a slightly different weighted counting argument from the Python verifier. In particular, it incorporates the modular obstruction into a strengthened local inequality.

The main declarations are

- `upper` — universal upper bound.
- `lower` — infinite constructive lower bound.
- `exactValue` — infinite matching theorem.
- `designs` — both required simple designs.
- `refutation` — arithmetic and strict failure of the conjectured formula.
- `small_ok` — the additional symmetric-case lower witness.

Save the following as `Zarankiewicz.lean`.

```lean
import Init

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev L := List Nat
def rows : L := List.range 10
def deg (r : L) (b : Nat) := r.countP (Nat.testBit b)
def hit (i : Nat) (a : L) := a.filter (fun b => b.testBit i)
def free (l : Nat) : Nat → L → L → Bool
  | 0, _, a => decide (a.length ≤ l)
  | s+1, r, a => r.all fun i => free l s (r.erase i) (hit i a)

def total (a : L) (f : Nat → Nat) := (a.map f).sum
def score (r a : L) (f : Nat → Nat) := total a (fun b => f (deg r b))
def up (f : Nat → Nat) (k : Nat) := k * f (k-1)

theorem eraseDeg (r : L) (i b : Nat) (hi : i ∈ r) (hb : b.testBit i = true) :
    deg r b = deg (r.erase i) b + 1 := by
  unfold deg
  induction r with
  | nil => simp at hi
  | cons x xs ih =>
    by_cases e : x = i
    · subst x
      simp [hb]
    · rw [List.erase_cons_tail (by simpa using e), List.countP_cons,
          List.countP_cons, ih ((List.mem_cons.mp hi).resolve_left (Ne.symm e))]
      omega

theorem addTotal (r : L) (f g h : Nat → Nat)
    (p : ∀ i ∈ r, f i = g i + h i) :
    total r f = total r g + total r h := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    have e := ih (fun i hi => p i (by simp [hi]))
    unfold total at *
    simp only [List.map_cons, List.sum_cons, e, p x (by simp)]
    omega

theorem singleCol (r : L) (b v : Nat) :
    total r (fun i => if b.testBit i then v else 0) = deg r b * v := by
  unfold total deg
  induction r with
  | nil => simp
  | cons i is ih =>
    cases e : b.testBit i <;> simp [e, ih, Nat.add_mul, Nat.add_comm]

theorem doubleCount (r a : L) (f : Nat → Nat) :
    total r (fun i => score (r.erase i) (hit i a) f) = score r a (up f) := by
  induction a with
  | nil => induction r <;> simp_all [hit, score, total]
  | cons b bs ih =>
    rw [addTotal r _ (fun i => if b.testBit i then f (deg r b - 1) else 0)
          (fun i => score (r.erase i) (hit i bs) f) ?_, ih, singleCol]
    · rfl
    · intro i hi
      by_cases e : b.testBit i = true
      · simp [hit, score, total, e, eraseDeg r i b hi e]
      · simp [hit, e, score]

theorem liftBound {r a : L} {f : Nat → Nat} {u : Nat}
    (h : ∀ i ∈ r, score (r.erase i) (hit i a) f ≤ u) :
    score r a (up f) ≤ r.length * u := by
  rw [← doubleCount]
  suffices ∀ (xs : L) (g : Nat → Nat),
      (∀ i ∈ xs, g i ≤ u) → total xs g ≤ xs.length * u from
    this _ _ h
  intro xs g hg
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have e := ih (fun i hi => hg i (by simp [hi]))
    have t := hg x (by simp)
    unfold total at *
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

@[simp] theorem scCons (r a : L) (b : Nat) (f : Nat → Nat) :
    score r (b::a) f = f (deg r b) + score r a f := rfl

@[simp] theorem scNil (r : L) (f : Nat → Nat) :
    score r [] f = 0 := rfl

def frac (d : Nat) := (2*d)/3
def six (k : Nat) := if k = 6 then 1 else 0
def adj (d : Nat) := if d = 3 then 15 else if d = 4 then 36 else
                    if d = 5 then 51 else if d ≥ 6 then 81 else 0
def price (d : Nat) := 2 * adj d + up frac d

theorem oneRow {r a : L} {l : Nat} (h : free l 1 r a = true) :
    score r a id ≤ r.length * l := by
  have e : id = up (fun _ => 1) := by funext k; simp [up]
  rw [e]
  apply liftBound
  intro i hi
  have t := List.all_eq_true.mp h i hi
  have u : (hit i a).length ≤ l := of_decide_eq_true t
  suffices ∀ xs, score (r.erase i) xs (fun _ => 1) = xs.length by
    rw [this]
    exact u
  intro xs
  induction xs <;> simp_all [Nat.add_comm]

theorem truncBound (r a : L) : 3 * score r a frac ≤ 2 * score r a id := by
  induction a with
  | nil => simp
  | cons b bs ih => simp only [scCons, frac, id_eq]; omega

theorem middle {r a : L} {q : Nat} (hr : r.length = 9)
    (h : free (2+3*q) 2 r a = true) :
    score r a (up id) ≤ 144+216*q ∧
    score r a (up frac) ≤ 90+144*q := by
  have h₁ : ∀ i ∈ r, score (r.erase i) (hit i a) id ≤ 16+24*q := by
    intro i hi
    have t := oneRow (r := r.erase i) (a := hit i a)
      (l := 2+3*q) (List.all_eq_true.mp h i hi)
    rw [List.length_erase_of_mem hi, hr] at t
    omega
  have h₂ : ∀ i ∈ r, score (r.erase i) (hit i a) frac ≤ 10+16*q := by
    intro i hi
    have t := truncBound (r.erase i) (hit i a)
    have u := h₁ i hi
    omega
  have e := liftBound h₁
  have g := liftBound h₂
  rw [hr] at e g
  omega

theorem sixLimit (a : L) :
    36 * score rows a id + 24 * score rows a six ≤
    120 * a.length + score rows a (up (up id)) := by
  have table : ∀ k : Fin 11,
      36*k.val + 24*six k.val ≤ 120 + up (up id) k.val := by decide
  induction a with
  | nil => simp
  | cons b bs ih =>
    have t := table ⟨deg rows b, Nat.lt_succ_of_le List.countP_le_length⟩
    dsimp only at t
    simp only [scCons, List.length_cons, id_eq]
    omega

theorem localSix (a : L) (i : Nat) (hi : i ∈ rows) :
    score (rows.erase i) (hit i a) (fun d => six (d+1)) ≤
      score rows a six := by
  induction a with
  | nil => simp [hit]
  | cons b bs ih =>
    by_cases e : b.testBit i = true
    · simp only [hit, List.filter_cons, e, ite_true, scCons,
        ← eraseDeg rows i b hi e] at *
      omega
    · simp [hit, e] at *
      omega

theorem roundRow (r a : L) (hr : r.length = 9) :
    score r a adj % 3 = 0 ∧
    score r a adj ≤ score r a (up id) + 3 * score r a (up frac) +
                        score r a (fun d => six (d+1)) ∧
    score r a price = 2 * score r a adj + score r a (up frac) := by
  have table : ∀ d : Fin 10, adj d.val % 3 = 0 ∧
      adj d.val ≤ up id d.val + 3 * up frac d.val +
        six (d.val+1) := by decide
  induction a with
  | nil => simp
  | cons b bs ih =>
    have hb : deg r b ≤ 9 :=
      hr ▸ (List.countP_le_length (p := Nat.testBit b) (l := r))
    have t := table ⟨deg r b, Nat.lt_succ_of_le hb⟩
    dsimp only at t
    simp only [scCons, price]
    omega

theorem cost (a : L) :
    268 * score rows a id ≤ 940 * a.length + score rows a (up price) := by
  have table : ∀ k : Fin 11,
      268*k.val ≤ 940 + up price k.val := by decide
  induction a with
  | nil => simp
  | cons b bs ih =>
    have t := table ⟨deg rows b, Nat.lt_succ_of_le List.countP_le_length⟩
    dsimp only at t
    simp only [scCons, List.length_cons, id_eq]
    omega

theorem upper (q : Nat) (a : L) (n : a.length = 25+36*q)
    (h : free (2+3*q) 3 rows a = true) :
    score rows a id ≤ 121+180*q := by
  apply Nat.le_of_not_gt
  intro bad
  have m : ∀ i ∈ rows, score (rows.erase i) (hit i a) (up id) ≤ 144+216*q ∧
      score (rows.erase i) (hit i a) (up frac) ≤ 90+144*q := by
    intro i hi
    exact middle (by rw [List.length_erase_of_mem hi]; rfl)
      (List.all_eq_true.mp h i hi)
  have cap := liftBound (fun i hi => (m i hi).1)
  have len : rows.length = 10 := rfl
  rw [len] at cap
  have small : score rows a six ≤ 2 := by
    have t := sixLimit a
    omega
  have hc : ∀ i ∈ rows,
      score (rows.erase i) (hit i a) price ≤ 918+1440*q := by
    intro i hi
    have p := m i hi
    have t := localSix a i hi
    have u := roundRow (rows.erase i) (hit i a)
      (by rw [List.length_erase_of_mem hi]; rfl)
    omega
  have x := liftBound hc
  rw [len] at x
  have y := cost a
  omega

def seed : L :=
  [15,15,464,720,960,828,47,199,775,91,203,307,659,
   787,355,675,157,781,117,341,405,661,613,613,421,569,
   569,345,425,425,713,841,241,961,62,782,182,310,598,
   598,678,454,454,602,410,410,362,618,682,906,242,866,
   348,668,236,364,716,932,248,880,944]

def extra : L :=
  [47,94,188,241,279,376,395,453,482,107,179,205,214,
   309,345,358,410,428,541,570,628,647,744,782,835,929,
   976,595,613,665,678,714,809,818,844,916]

theorem seed_ok :
    seed.length = 61 ∧ score rows seed id = 301 ∧
      free 5 3 rows seed = true := by
  decide +kernel

theorem extra_ok :
    extra.length = 36 ∧ score rows extra id = 180 ∧
      free 3 3 rows extra = true := by
  decide +kernel

theorem combine {l m : Nat} {a b : L} (s : Nat) (r : L)
    (ha : free l s r a = true) (hb : free m s r b = true) :
    free (l+m) s r (a++b) = true := by
  induction s generalizing r a b with
  | zero => simp [free] at *; omega
  | succ s ih =>
    apply List.all_eq_true.mpr
    intro i hi
    have t := ih (r.erase i) (a := hit i a) (b := hit i b)
      (List.all_eq_true.mp ha i hi) (List.all_eq_true.mp hb i hi)
    simpa [hit, List.filter_append] using t

def build : Nat → L
  | 0 => seed
  | j+1 => build j ++ extra

theorem lower (j : Nat) :
    (build j).length = 61+36*j ∧ score rows (build j) id = 301+180*j ∧
    free (5+3*j) 3 rows (build j) = true := by
  induction j with
  | zero => exact seed_ok
  | succ j ih =>
    have sc : score rows (build j ++ extra) id =
        score rows (build j) id + score rows extra id := by
      simp [score, total, List.sum_append]
    rw [build, List.length_append, sc, ih.1, ih.2.1,
        extra_ok.1, extra_ok.2.1,
        show 5+3*(j+1) = 5+3*j+3 by omega]
    exact ⟨by omega, by omega, combine 3 rows ih.2.2 extra_ok.2.2⟩

theorem exactValue (j : Nat) :
    (∃ a : L, a.length = 61+36*j ∧ score rows a id = 301+180*j ∧
      free (5+3*j) 3 rows a = true) ∧
    (∀ a : L, a.length = 61+36*j → free (5+3*j) 3 rows a = true →
      score rows a id ≤ 301+180*j) := by
  refine ⟨⟨_, lower j⟩, ?_⟩
  intro a n h
  have t := upper (j+1) a (by omega)
    (by rwa [show 2+3*(j+1) = 5+3*j by omega])
  omega

def two : L :=
  [27,45,54,78,113,149,170,195,216,228,284,291,325,
   338,360,390,393,432,519,568,585,596,610,652,658,673,
   778,785,804,960,23,43,77,102,120,142,153,180,210,
   225,282,300,305,323,340,389,418,456,540,549,562,586,
   593,643,680,708,774,777,864,912]

def five : L :=
  (List.range 1024).filter fun b => deg rows b == 4 && !(two.contains b)

def cover (l : Nat) : Nat → L → L → Bool
  | 0, _, a => a.length == l
  | s+1, r, a => r.all fun i => cover l s (r.erase i) (hit i a)

def design (a : L) (l : Nat) : Prop :=
  a.Nodup ∧ a.length = 30*l ∧
  (a.all fun b => b < 1024 && deg rows b == 4) = true ∧
  cover l 3 rows a = true

theorem designs : design two 2 ∧ design five 5 := by
  unfold design
  decide +kernel

def roman (n c : Nat) := 4*n + 2*c/3

theorem refutation (q : Nat) :
    let l := 2+3*q
    let n := 25+36*q
    let t := 30*l
    let c := t-n
    1 ≤ c ∧ 5*c ≤ 3*t ∧ c%3 = 2 ∧ (36*l)%3 = 0 ∧
    roman n c = 123+180*q ∧
    ∀ a : L, a.length = n → free l 3 rows a = true →
      score rows a id < roman n c - 1 := by
  dsimp [roman]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro a hn h
  have e := upper q a hn h
  omega

def small : L :=
  [43,481,364,625,404,614,55,199,676,712,250,93,852,
   180,824,653,773,930,293,398,338,659,542,409,843]

theorem small_ok :
    small.length = 25 ∧ score rows small id = 119 ∧
      free 2 3 rows small = true := by
  decide +kernel

#print axioms exactValue
#print axioms designs
#print axioms refutation
```

## Observed Lean verification report

```text
'exactValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'designs' depends on axioms: [propext, Classical.choice]
'refutation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Exit code 0.**

These are standard Lean foundational dependencies. No additional axioms were introduced.

The proof uses ordinary kernel reduction for the explicit witnesses and `omega` for integer arithmetic.

The Cloud environment was read-only, so I loaded the official Lean distribution into memory, verified its release SHA-256 digest, and compiled the module using the official compiler and its `Init` artifacts. I could not persist standalone files in the workspace. Both complete verification programs are provided inline.

---

# 8. Novelty and prior-art assessment

## Literature examined

1. **Sadhu, Ankan.** *A congruence obstruction to Roman's bound for Zarankiewicz numbers.*  
   [arXiv:2608.07607v2](https://arxiv.org/abs/2608.07607v2). Conjecture 9.1, Theorems A–D and Section 8.

2. **Davies, Sara, Peter Gill and Daniel Horsley.** *Improved upper bounds on Zarankiewicz numbers.*  
   [arXiv:2411.18842v2](https://arxiv.org/abs/2411.18842v2). Theorems 1.2 and 1.3, Lemma 3.2 and computational tables.

3. **Tan, Jeremy.** *An attack on Zarankiewicz's problem through SAT solving.*  
   [arXiv:2203.02283](https://arxiv.org/abs/2203.02283).

4. **Bhan et al.** *New Bounds for Zarankiewicz Numbers via Reinforced LLM Evolutionary Search.*  
   [arXiv:2605.01120](https://arxiv.org/abs/2605.01120).

5. *Exact Zarankiewicz Values On Two Finite Frontier Slices.*  
   [arXiv:2608.08154](https://arxiv.org/abs/2608.08154).

6. *Seven Exact Finite Zarankiewicz Numbers from a Single 13 × 18 Core.*  
   [arXiv:2608.08549](https://arxiv.org/abs/2608.08549).

7. *Five improved lower bounds for Zarankiewicz numbers z(m,n;3,3).*  
   [arXiv:2608.26603](https://arxiv.org/abs/2608.26603).

## What appears genuinely interesting

The hypothetical 302-one profile

\[
(x_4,x_5,x_6)=(5,54,2)
\]

satisfies the ordinary triple budget and every Davies–Gill–Horsley Theorem 1.2 inequality for the relevant parameters.

The independent verifier checks all 16 applicable combinations of \(v\) and \(k\).

Their relaxation therefore admits 302. The additional local divisibility obstruction reduces the rigorous upper bound to 301.

The matching 301-one witness and the extension design then yield the exact infinite family.

## What I cannot claim yet

I found no indexed refutation of Sadhu's Conjecture 9.1 in the arXiv searches performed. The Crossref record returned zero indexed citations during this investigation.

Those facts do not establish worldwide priority. OpenAlex and Semantic Scholar searches were partly rate-limited, and a comprehensive MathSciNet and zbMATH review remains outstanding.

Furthermore, the larger symmetric counterexamples follow from the existing pair-incidence inequalities. I would avoid claiming that the universal conjecture was previously beyond all published techniques.

Before public submission, the priority checks should include:

- MathSciNet and zbMATH searches for exact unbalanced Zarankiewicz numbers with \(s=3\).
- A citation search for Sadhu's published DOI and both arXiv versions.
- Searches for mixed-block triple packings on ten points with block sizes 4, 5 and 6.
- Searches for equivalent extremal multihypergraph formulations.
- Independent replay of the two verification programs.
- Comparison against any unpublished tables maintained by the authors of the cited papers.

---

# Final assessment

The mathematical result is stronger than an isolated numerical witness.

\[
\boxed{
\begin{gathered}
z(10,61;3,6)=301<302,\\[2mm]
z(10,61+36j;3,6+3j)=301+180j
\quad\text{for every }j\ge0.
\end{gathered}
}
\]

**The counterexample is rigorously established. The infinite family is formally proved. Worldwide novelty remains a bibliographic question.**