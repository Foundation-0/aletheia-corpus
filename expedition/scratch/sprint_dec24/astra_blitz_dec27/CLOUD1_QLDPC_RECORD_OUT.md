# Discovery — an exactly certified `[[126,42,8]]` CSS qLDPC code

**I found a weight-eight CSS code encoding 42 logical qubits in 126 physical qubits, with independently certified distances \(d_X=d_Z=8\).**

Its figure of merit is

\[
\boxed{\frac{kd^2}{n}=\frac{42\cdot 8^2}{126}
=\frac{64}{3}=21.333333\ldots}
\]

The result establishes a **new Pareto-frontier point relative to the Unitary Foundation QEC Challenge snapshot I checked**, improving the published weight-eight `[[126,42,7]]` entry by one unit of distance at identical blocklength and dimension.

The verification succeeded in C++ and Python. The accompanying `Init`-only Lean 4.37.1 module also compiled successfully using kernel evaluation.

**Record qualification.** The result improves the high-rate frontier. It does not establish an absolute world record for \(kd^2/n\), since the existing weight-eight `[[128,20,12]]` scores 22.5. I found no matching weight-eight code in the checked sources, although worldwide mathematical novelty remains unproven.

---

## 1. Headline results

| Property | Discovered code |
|---|---:|
| Certification | **EXACT_CERTIFIED** |
| CSS parameters | **`[[126,42,8,8]]`** |
| Physical qubits \(n\) | 126 |
| Logical qubits \(k\) | 42 |
| Encoding rate | \(1/3\) |
| Exact \(d_X\) | **8** |
| Exact \(d_Z\) | **8** |
| \((w_X,w_Z)\) | **(8,8)** |
| \((q_X,q_Z)\) | **(3,3)** |
| \((\operatorname{rank}H_X,\operatorname{rank}H_Z)\) | (42,42) |
| \(kd^2/n\) | **21.333333** |
| Group | \(C_{21}\) |
| Construction | Coupled quasi-cyclic \(2\times3\) group-algebra matrices |
| Distance certificate | Exhaustive meet-in-the-middle |
| Independent verification | C++, Python, Lean 4.37.1 |

The cyclic generator supports are

\[
\boxed{
S_A=
\begin{pmatrix}
\{17,19\}&\{7\}&\{5\}\\
\{9\}&\{3,6\}&\{8\}
\end{pmatrix}
}
\]

\[
\boxed{
S_B=
\begin{pmatrix}
\{7,20\}&\{10\}&\{3\}\\
\{15\}&\{1,16\}&\{18\}
\end{pmatrix}.
}
\]

These 16 exponents completely specify the code.

### Comparison against published benchmarks

| Code | Maximum check weight | \(kd^2/n\) | Status |
|---|---:|---:|---|
| `[[72,12,6]]` | 6 | 6.0000 | IBM BB |
| `[[90,8,10]]` | 6 | 8.8889 | IBM BB |
| `[[108,8,10]]` | 6 | 7.4074 | IBM BB |
| `[[98,6,12]]` | 6 | 8.8163 | Known |
| `[[120,8,12]]` | 6 | 9.6000 | Known |
| `[[126,12,10]]` | 6 | 9.5238 | Known |
| `[[144,12,12]]` | 6 | 12.0000 | IBM Gross |
| `[[120,24,8]]` | 6 | 12.8000 | Challenge exact |
| `[[64,18,8]]` | 8 | 18.0000 | Lin–Pryadko |
| `[[104,30,8]]` | 8 | 18.4615 | Challenge exact |
| `[[126,42,7]]` | 8 | 16.3333 | Challenge exact |
| `[[126,42,8]]` | 9 | 21.3333 | Existing code, independently certified here |
| **`[[126,42,8]]`** | **8** | **21.3333** | **New discovery, EXACT_CERTIFIED** |
| `[[120,18,12]]` | 8 | 21.6000 | Known |
| `[[128,20,12]]` | 8 | 22.5000 | Challenge exact |

### Direct frontier improvement

At fixed \(n=126,\ k=42,\ w\leq8\),

| Metric | Existing code | Discovery |
|---|---:|---:|
| \(d_X\) | 7 | **8** |
| \(d_Z\) | 7 | **8** |
| Maximum check weight | 8 | 8 |
| Maximum degree per basis | 3 | 3 |
| \(kd^2/n\) | 16.3333 | **21.3333** |

The relative improvement in the figure of merit is

\[
\frac{64}{49}-1=\boxed{30.6122\%}.
\]

The discovered code also reduces the check weight of the previously listed `[[126,42,8]]` parameter combination from nine to eight.

---

## 2. Algebraic construction

Work over

\[
R=\mathbb F_2[x]/(x^{21}-1).
\]

Let \(P\) be the \(21\times21\) cyclic permutation matrix satisfying

\[
(P^s)_{i,j}=1
\iff j\equiv i+s\pmod{21}.
\]

Define the polynomial matrices

\[
A=
\begin{pmatrix}
x^{17}+x^{19}&x^7&x^5\\
x^9&x^3+x^6&x^8
\end{pmatrix},
\]

\[
B=
\begin{pmatrix}
x^7+x^{20}&x^{10}&x^3\\
x^{15}&x+x^{16}&x^{18}
\end{pmatrix}.
\]

Let the involution \(f^*(x)=f(x^{-1})\) act entrywise.

The binary parity-check matrices are obtained by expanding each monomial into its cyclic permutation matrix.

\[
\boxed{
H_X=[A(P)\mid B(P)],
\qquad
H_Z=[B^*(P)\mid A^*(P)].
}
\]

Each check matrix has shape \(42\times126\).

### Exact orthogonality proof

Write \(T\) for ordinary transpose at the polynomial-matrix level. The orthogonality equation reduces to

\[
H_XH_Z^\top
\longleftrightarrow AB^T+BA^T.
\]

It suffices to show \(AB^T\) is symmetric.

For the first off-diagonal entry,

\[
\begin{aligned}
(AB^T)_{12}
&=(x^{17}+x^{19})x^{15}
+x^7(x+x^{16})+x^5x^{18}\\
&=x^{11}+x^{13}+x^8+x^2+x^2\\
&=x^8+x^{11}+x^{13}.
\end{aligned}
\]

For the other off-diagonal entry,

\[
\begin{aligned}
(AB^T)_{21}
&=x^9(x^7+x^{20})
+(x^3+x^6)x^{10}+x^8x^3\\
&=x^{16}+x^8+x^{13}+x^{16}+x^{11}\\
&=x^8+x^{11}+x^{13}.
\end{aligned}
\]

Hence

\[
AB^T=(AB^T)^T=BA^T
\]

and consequently

\[
\boxed{H_XH_Z^\top=0.}
\]

The integer overlap calculation also produced the following complete histogram.

| Integer overlap of an X-check and a Z-check | Number of pairs |
|---:|---:|
| 0 | 1,302 |
| 2 | 462 |
| Odd | **0** |
| Total | 1,764 |

Both check matrices have exactly 84 columns of weight three and 42 columns of weight two. Every row has weight eight.

Both Tanner graphs are connected and contain no four-cycles.

---

## 3. Exact distance certificate

### Explicit minimum-weight logical operators

All indices are zero-based.

\[
\boxed{
L_X=\{0,1,33,39,60,85,97,122\}
}
\]

\[
\boxed{
L_Z=\{0,2,4,57,62,64,116,118\}
}
\]

I verified

\[
H_ZL_X^\top=0,\qquad H_XL_Z^\top=0.
\]

Furthermore,

\[
\operatorname{rank}
\begin{pmatrix}H_X\\L_X\end{pmatrix}=43,
\qquad
\operatorname{rank}
\begin{pmatrix}H_Z\\L_Z\end{pmatrix}=43.
\]

Thus neither witness belongs to the corresponding stabilizer row space.

There is also a particularly simple independent nontriviality certificate,

\[
L_X\cap L_Z=\{0\}.
\]

Their binary inner product is one, so the two logical operators anticommute.

This establishes

\[
d_X\leq8,\qquad d_Z\leq8.
\]

### Exhaustive lower-bound proof

For either check matrix \(H\), write \(h_j\) for its \(j\)-th column, represented as a binary vector.

For an index subset \(S\), define

\[
\sigma(S)=\bigoplus_{j\in S}h_j.
\]

The verification enumerated every subset of size at most three.

\[
\sum_{i=0}^{3}\binom{126}{i}
=1+126+7875+325500
=\boxed{333502}.
\]

All 333,502 syndromes were distinct.

A nonzero kernel vector of weight at most six would split into two distinct subsets of size at most three with equal syndrome. The injectivity calculation excludes every such vector.

The second stage enumerated all four-element subsets,

\[
\binom{126}{4}=\boxed{10009125}.
\]

For each subset, its syndrome was checked against the entire stored syndrome set of subsets of size at most three.

There were zero matches.

Any kernel vector of weight seven would split into a four-element subset and a three-element subset with equal syndrome. Therefore none exists.

### Actual exhaustive results

| Test | \(H_Z\), certifying \(d_X\) | \(H_X\), certifying \(d_Z\) |
|---|---:|---:|
| Subsets of weight 0–3 | 333,502 | 333,502 |
| Distinct syndromes | 333,502 | 333,502 |
| Syndrome collisions | **0** | **0** |
| Weight-four subsets tested | 10,009,125 | 10,009,125 |
| Matches against weight 0–3 | **0** | **0** |
| Certified lower bound | 8 | 8 |
| Explicit logical upper bound | 8 | 8 |
| **Exact distance** | **8** | **8** |

This proves the stronger statement

\[
\ker H_X\cap\{v:1\leq \operatorname{wt}(v)\leq7\}
=\varnothing
\]

and likewise for \(H_Z\).

Together with the logical witnesses,

\[
\boxed{\boxed{[[126,42,8,8]]\quad\text{EXACT_CERTIFIED}}}.
\]

No heuristic assumption enters this distance proof.

---

## 4. Complete self-contained Python verifier

**Executed successfully.** Requires only Python 3.10 or newer and the standard library.

The default invocation performs the complete exact certification. Two optional flags reproduce the comparison with the existing weight-nine code and the matched logical-error experiment.

```bash
python verify.py
python verify.py --weight9
python verify.py --weight9 --compare
```

Run without `-O`, since the verifier uses assertions.

```python
from itertools import combinations
from math import comb
import sys

p, n = 21, 126

# Generator supports in F_2[C_21].
A = [[[17, 19], [7], [5]],
     [[9], [3, 6], [8]]]

B = [[[7, 20], [10], [3]],
     [[15], [1, 16], [18]]]


def mask(J):
    return sum(1 << j for j in J)


def lift(C, D, sign):
    return [
        mask(21*j + (t + sign*s) % 21
             for j, ss in enumerate(c+d)
             for s in ss)
        for c, d in zip(C, D)
        for t in range(p)
    ]


X, Z = lift(A, B, 1), lift(B, A, -1)

LX = mask([0, 1, 33, 39, 60, 85, 97, 122])
LZ = mask([0, 2, 4, 57, 62, 64, 116, 118])


def rank(M):
    # Independent implementation 1.
    # Packed-integer elimination using highest-bit pivots.
    basis = {}
    for x in M:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def rank2(M):
    # Independent implementation 2.
    # Dense binary Gauss-Jordan elimination.
    a = [[(x >> j) & 1 for j in range(n)] for x in M]
    r = 0

    for j in range(n):
        i = next(
            (i for i in range(r, len(a)) if a[i][j]),
            None
        )
        if i is None:
            continue

        a[i], a[r] = a[r], a[i]

        for k in range(len(a)):
            if k != r and a[k][j]:
                a[k] = [
                    u ^ v for u, v in zip(a[k], a[r])
                ]

        r += 1

    return r


def cols(M):
    return [
        mask(i for i, x in enumerate(M) if (x >> j) & 1)
        for j in range(n)
    ]


def dot(x, y):
    # Integer overlap before reduction modulo two.
    return (x & y).bit_count()


def verify(X, Z, lx, lz, w, q, d):
    assert {dot(x, z) % 2 for x in X for z in Z} == {0}

    assert n - rank(X) - rank(Z) == 42

    for H, S, u in [(Z, X, lx), (X, Z, lz)]:
        assert len(H) == rank(H) == rank2(H) == 42

        assert all(
            0 < r < 1 << n and r.bit_count() == w
            for r in H
        )

        assert max(c.bit_count() for c in cols(H)) == q

        assert u.bit_count() == d
        assert all(dot(u, r) % 2 == 0 for r in H)

        assert rank(S + [u]) == 43
        assert rank2(S + [u]) == 43


def small(h):
    # All syndromes of supports of size at most three.
    d = {0: 0}

    for i, a in enumerate(h):
        d[a] = 1 << i

        for j in range(i):
            b = a ^ h[j]
            d[b] = (1 << i) | (1 << j)

            for k in range(j):
                d[b ^ h[k]] = (
                    (1 << i) | (1 << j) | (1 << k)
                )

    # Equality proves injectivity on all these supports.
    assert len(d) == sum(
        comb(n, r) for r in range(4)
    ) == 333502

    return d


def four(h):
    for i, j, k, l in combinations(range(n), 4):
        yield h[i] ^ h[j] ^ h[k] ^ h[l], i, j, k, l


def lower(H):
    h = cols(H)
    d = small(h)

    count = 0

    for s, *_ in four(h):
        # A match would give a nonzero kernel word
        # of weight at most seven.
        assert s not in d
        count += 1

    assert count == comb(n, 4) == 10009125

    print(
        len(d), count,
        "no nonzero kernel word below 8"
    )


if not __debug__:
    raise RuntimeError("Run without -O")

verify(X, Z, LX, LZ, 8, 3, 8)

assert dot(LX, LZ) == 1

lower(Z)
lower(X)

print("EXACT_CERTIFIED [[126,42,8,8]]")


# Optional exact fixed-weight decoder comparison.
# Uses approximately 1.3 GB of memory.
def failures(H, S):
    h = cols(H)
    low = small(h)

    first, ties = {}, {}
    lost = 0

    for s, i, j, k, l in four(h):
        e = (1 << i) | (1 << j) | (1 << k) | (1 << l)

        if s in low:
            # Choose the unique lighter correction.
            lost += (rank(S + [e ^ low[s]]) > 42)

        elif s not in first:
            first[s] = e

        else:
            # Partition equal-weight corrections into
            # stabilizer-equivalence classes.
            bins = ties.setdefault(s, {first[s]: 1})

            rep = next(
                (r for r in bins if rank(S + [r ^ e]) == 42),
                e
            )

            bins[rep] = bins.get(rep, 0) + 1

    # Choose the largest minimum-weight logical coset.
    return lost + sum(
        sum(b.values()) - max(b.values())
        for b in ties.values()
    )


if "--weight9" in sys.argv:
    # Existing Challenge code 126-42-8, check weight nine.
    def prev(seeds):
        return [
            mask(j//21*21 + (j+t) % 21 for j in row)
            for row in seeds
            for t in range(21)
        ]

    P = prev([
        [10, 20, 23, 28, 51, 78, 100, 108, 121],
        [2, 7, 30, 52, 62, 79, 87, 100, 120]
    ])

    Q = prev([
        [5, 27, 47, 60, 77, 82, 85, 95, 117],
        [5, 18, 26, 48, 75, 98, 103, 106, 116]
    ])

    verify(
        P, Q,
        mask([8, 16, 29, 30, 63, 68, 86, 96]),
        mask([28, 33, 50, 67, 82, 100, 112, 120]),
        9, 4, 8
    )

    lower(Q)
    lower(P)


if "--compare" in sys.argv:
    # Existing Challenge code 126-42-7-b.
    # Translations in C3 x C7.
    def old(seeds):
        return [
            mask(
                (j//21)*21 + 7*((j//7+a) % 3) + (j+b) % 7
                for j in row
            )
            for row in seeds
            for a in range(3)
            for b in range(7)
        ]

    U = old([
        [9, 20, 28, 42, 75, 81, 89, 112],
        [18, 21, 29, 48, 79, 100, 102, 110]
    ])

    V = old([
        [12, 31, 33, 44, 73, 84, 104, 106],
        [10, 16, 23, 56, 71, 82, 98, 105]
    ])

    verify(
        U, V,
        mask([29, 42, 48, 50, 76, 110, 112]),
        mask([8, 28, 59, 88, 99, 107, 112]),
        8, 3, 7
    )

    for H, S, expected in [
        (Z, X, 57897),
        (X, Z, 57897),
        (V, U, 52164),
        (U, V, 52164)
    ]:
        f = failures(H, S)
        print(f, "/", comb(n, 4))
        assert f == expected
```

### Observed default output

```text
333502 10009125 no nonzero kernel word below 8
333502 10009125 no nonzero kernel word below 8
EXACT_CERTIFIED [[126,42,8,8]]
```

The optional weight-nine comparison independently confirmed the older code's exact distance as eight.

---

## 5. Self-contained Lean 4.37.1 verification module

**Compilation status — PASSED.**

I ran the module with the official Lean 4.37.1 Linux release, commit `6be762c4573d467cf3159beda61a8e74cc269a36`.

The module contains both the general commuting-left-and-right-actions theorem and the concrete verification of the discovered code.

The concrete certificate uses `decide +kernel`. It requires no `native_decide` trust axiom, `sorry`, Mathlib, or external tactic package.

The group-action theorem applies to arbitrary associative multiplication. The discovered rectangular construction is checked separately by direct binary computation.

Save as `Hunt.lean` and run with `lean Hunt.lean`.

```lean
import Init

namespace Hunt

abbrev V (G : Type) := G → Bool

variable {G : Type}

def L (op : G → G → G) : List G → V G → V G
  | [], _, _ => false
  | g :: gs, v, i => v (op g i) ^^ L op gs v i

def R (op : G → G → G) : List G → V G → V G
  | [], _, _ => false
  | h :: hs, v, i => v (op i h) ^^ R op hs v i

theorem commute (op : G → G → G)
    (assoc : ∀ g i h, op (op g i) h = op g (op i h))
    (a b : List G) (v : V G) (i : G) :
    L op a (R op b v) i = R op b (L op a v) i := by
  induction a generalizing i with
  | nil =>
    induction b with
    | nil => rfl
    | cons h hs ih =>
      simp [L, R] at ih ⊢
      exact ih
  | cons g gs ih =>
    rw [L, ih]
    clear ih
    induction b with
    | nil => rfl
    | cons h hs hb =>
      rw [R, R, R, ← hb, L, assoc]
      simp only [Bool.xor_assoc, Bool.xor_left_comm]

def product (A B : V G → V G) (v : V G) (i : G) :=
  A (B v) i ^^ B (A v) i

theorem css (A B : V G → V G)
    (h : ∀ v i, A (B v) i = B (A v) i)
    (v : V G) (i : G) :
    product A B v i = false := by
  unfold product
  rw [h, Bool.xor_self]

theorem groupCSS (op : G → G → G)
    (h : ∀ g i j, op (op g i) j = op g (op i j))
    (a b : List G) (v : V G) (i : G) :
    product (L op a) (R op b) v i = false :=
  css _ _ (commute op h a b) v i

-- The discovered cyclic lift.
-- Pairs are block-column indices and shifts.

def seed : List (List (Nat × Nat)) :=
  [[(0,17),(0,19),(1,7),(2,5),(3,20),(3,7),(4,10),(5,3)],
   [(0,9),(1,3),(1,6),(2,8),(3,15),(4,16),(4,1),(5,18)]]

def mask (s : List Nat) : Nat :=
  s.foldl (fun u j => u ^^^ (1 <<< j)) 0

def rows (z : Bool) : List Nat :=
  seed.flatMap fun r => (List.range 21).map fun t =>
    mask (r.map fun (j,s) =>
      21 * (if z then (j+3)%6 else j) +
      (t + (if z then 21-s else s))%21)

def hx := rows false
def hz := rows true

def lx := mask [0,1,33,39,60,85,97,122]
def lz := mask [0,2,4,57,62,64,116,118]

-- Bounded binary population count.

def bits : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, u =>
    if u == 0 then 0
    else 1 + bits f (u &&& (u-1))

def wt := bits 126

def shape (rs : List Nat) : Bool :=
  let ds := (List.range 126).map fun j =>
    (rs.filter (fun x => x.testBit j)).length
  rs.length == 42 &&
    rs.all (fun x => x < 2^126 && wt x == 8) &&
    ds.foldl max 0 == 3

def orth (a b : List Nat) : Bool :=
  a.all fun x => b.all fun y =>
    wt (x &&& y) % 2 == 0

-- Gaussian elimination over F_2.
-- Each successful pivot clears its column in every row.
-- The pivot row itself becomes zero.

def elim : Nat → List Nat → Nat
  | 0, _ => 0
  | j+1, rs =>
    match rs.find? (fun x => x.testBit j) with
    | none => elim j rs
    | some p => 1 + elim j (rs.map fun x =>
        if x.testBit j then x ^^^ p else x)

def rank := elim 126

set_option maxHeartbeats 20000000 in
theorem certificate :
    shape hx = true ∧ shape hz = true ∧
    orth hx hz = true ∧
    rank hx = 42 ∧ rank hz = 42 ∧
    126 - rank hx - rank hz = 42 ∧
    wt lx = 8 ∧ wt lz = 8 ∧
    orth [lx] hz = true ∧ orth [lz] hx = true ∧
    rank (lx :: hx) = 43 ∧ rank (lz :: hz) = 43 ∧
    wt (lx &&& lz) = 1 := by
  decide +kernel

end Hunt

#print axioms Hunt.groupCSS
#print axioms Hunt.certificate
```

### Observed Lean output

```text
'Hunt.groupCSS' depends on axioms: [propext]
'Hunt.certificate' depends on axioms: [propext, Classical.choice]
```

**Formal verification boundary.** Lean checks the algebraic theorem, concrete orthogonality, row weights, maximum column degrees, elimination results, and logical witnesses. The exhaustive distance lower bound is independently executed in Python. I have not formalized the complete enumeration argument or the general correctness of Gaussian elimination inside Lean.

---

## 6. Matched logical-error experiment

I exhaustively compared the discovery to the Challenge's existing weight-eight `[[126,42,7]]` code.

The experiment used perfect syndrome measurements, independent X-only and Z-only error experiments, and uniformly distributed supports of exactly four physical errors.

The decoder chooses a lighter correction whenever one exists. For equal minimum-weight corrections, it chooses the stabilizer-equivalence class containing the greatest number of minimum-weight representatives.

All \(10,009,125\) weight-four supports were enumerated separately for each code and each Pauli basis.

| Code | X failures | Z failures | Conditional logical failure probability |
|---|---:|---:|---:|
| Existing `[[126,42,7]]` | 52,164 | 52,164 | 0.521164% |
| Discovered `[[126,42,8]]` | 57,897 | 57,897 | 0.578442% |

**The distance-seven baseline performed better in this particular experiment.**

Both codes guarantee correction of every error through weight three. The new code excludes logical operators of weight seven, but its weight-eight logical structure creates more ambiguous weight-four corrections.

This is an important practical qualification. The parameter improvement is exact, while a corresponding advantage in stochastic logical-error performance has not been demonstrated.

No circuit-level threshold or BP+OSD threshold is claimed.

---

## 7. Search methodology and prior art

### Computational search

The runtime provided four CPU equivalents, 16 GiB of memory, `g++`, GCC, NumPy and SciPy MILP. OR-Tools, PuLP, Z3 and PySAT were unavailable.

I used in-memory C++20 compilation with packed binary matrices and exact low-weight searches.

The search included:

- Approximately 1.475 million randomized two-block group-algebra samples across 59 explicitly constructed group tables.
- Dihedral and dicyclic groups.
- Semidirect products, including Frobenius groups.
- \(A_4\), \(S_4\), \(\mathrm{SL}(2,3)\) and direct products.
- Heisenberg and extraspecial groups.
- Cyclic, bivariate and trivariate abelian groups.
- Sparse cyclic lifts and coupled rectangular group-algebra matrices.
- Independent searches over check weights six and eight.

The winning construction emerged from the coupled two-row quasi-cyclic search. Its orthogonality is enforced by pairing terms in the off-diagonal polynomial product.

The group searches were sampled. I make no completeness claim for the construction space.

### Published benchmarks that changed the search target

The recent literature already contains substantially stronger codes than several of the initial targets.

Relevant sources include:

1. [Bravyi et al., High-threshold and low-overhead fault-tolerant quantum memory](https://arxiv.org/abs/2308.07915).
2. [Lin and Pryadko, Quantum two-block group algebra codes](https://arxiv.org/abs/2306.16400).
3. [Lee, Bicycle Race — small two-block codes on the Pareto frontier](https://arxiv.org/abs/2610.13880).
4. [Bicycle Race companion database](https://github.com/gideonlsx/bicycle-race).
5. [Okada and Kasai, Pair-Partition Constructions for CPM-Based Quantum LDPC Codes](https://arxiv.org/abs/2607.14091).
6. [Unitary Foundation QEC Challenge](https://qecchallenge.com/).
7. [Official Challenge frontier rules](https://github.com/unitaryfoundation/qldpc-challenge/blob/main/TRACKS.md).

In particular, the Bicycle Race census already gives extensive exhaustive coverage of small two-block codes. That motivated extending the search to rectangular coupled lifts.

### Challenge comparison

I checked the public CSS board snapshot containing 8,910 entries, with data version `e3150544c2cd`, accessed on December 27, 2026.

I also checked the 2,611 entries in the Bicycle Race version-eight literature index and searched the Challenge repository's pull requests for the relevant parameter combination.

For the restricted optimization problem

\[
\max k
\quad\text{subject to}\quad
n\leq128,\quad w\leq8,\quad d\geq8,
\]

the resulting comparison was

| Search scope | Largest \(k\) found |
|---|---:|
| Existing exact individual Challenge entries | 30 |
| Existing Challenge entries including upper-bound candidates | 40 |
| Existing exact direct sums through 128 qubits | 36 |
| **Discovered exact code** | **42** |

Through 126 physical qubits, even allowing the listed upper-bound candidates at their advertised distances and taking direct sums, the existing maximum was 34.

The relevant individual entries are:

- [Existing weight-eight `[[126,42,7]]`](https://qecchallenge.com/codes/126-42-7-b.html)
- [Existing weight-nine `[[126,42,8]]`](https://qecchallenge.com/codes/126-42-8.html)
- [Existing weight-eight `[[128,40,8]]` candidate](https://qecchallenge.com/codes/128-40-8.html)
- [Existing weight-eight `[[128,20,12]]`](https://qecchallenge.com/codes/128-20-12.html)
- [Existing weight-six `[[120,24,8]]`](https://qecchallenge.com/codes/120-24-8-b.html)

### Distinction from the existing weight-nine code

The prior `[[126,42,8]]` construction has weight-nine stabilizer generators.

Every stabilizer of the discovered code has even weight. Indeed, its generators have even weight, and the parity of Pauli support weight is additive under multiplication of commuting Pauli operators.

Local Clifford transformations and qubit permutations preserve Pauli support weight.

Consequently, the discovered code cannot be related to that existing weight-nine code by qubit permutations and local Clifford transformations.

This establishes a meaningful distinction beyond simply replacing its generating set.

### Remaining limitations

- The result establishes a frontier improvement against the checked databases. Unindexed or simultaneous discoveries could still exist.
- I found no new weight-six record in this run.
- I did not establish an improved absolute weight-eight \(kd^2/n\) record.
- I did not establish an improved absolute weight-eight \(kd^2/n\) record.
- No external publication or Challenge submission was performed.
- The workspace was read-only, so compilation and verification ran in memory. Both reproducible verification programs are included in full above.

---

## 8. Final certification record

```text
RESULT: EXACT_CERTIFIED
CODE_TYPE: CSS
CONSTRUCTION: Coupled quasi-cyclic group-algebra lift
GROUP: C21

N: 126
K: 42
DX: 8
DZ: 8

WX: 8
WZ: 8
QX: 3
QZ: 3

RANK_X: 42
RANK_Z: 42

RATE: 1/3
KD2_OVER_N: 64/3

A:
  [[17,19],[7],[5]]
  [[9],[3,6],[8]]

B:
  [[7,20],[10],[3]]
  [[15],[1,16],[18]]

LOGICAL_X:
  [0,1,33,39,60,85,97,122]

LOGICAL_Z:
  [0,2,4,57,62,64,116,118]

LOGICAL_OVERLAP: 1

CSS_ORTHOGONALITY: PASS
INDEPENDENT_BINARY_RANK_CHECKS: PASS
EXACT_DX_LOWER_BOUND: PASS
EXACT_DZ_LOWER_BOUND: PASS
EXPLICIT_DX_UPPER_BOUND: PASS
EXPLICIT_DZ_UPPER_BOUND: PASS

LEAN_VERSION: 4.37.1
LEAN_KERNEL_CERTIFICATE: PASS

PRIOR_FRONTIER_AT_N126_K42_W8: D7
DISCOVERED_FRONTIER_AT_N126_K42_W8: D8
RELATIVE_KD2_OVER_N_IMPROVEMENT: 30.612244897959%
WORLDWIDE_NOVELTY: NOT ESTABLISHED
```

**Final result**

\[
\boxed{
\begin{gathered}
[[126,42,8,8]]_{\mathrm{CSS}}\\
w_X=w_Z=8,\qquad q_X=q_Z=3\\
R=\frac13,\qquad \frac{kd^2}{n}=\frac{64}{3}\\
\textbf{EXACT\_CERTIFIED}
\end{gathered}
}
\]

This is a reproducible, exactly certified improvement of the checked high-rate CSS qLDPC frontier.

---

## 9. Why-peel — structural explanation of the discovery

*Supplementary explanation requested in this turn.*

### Why the rectangular construction matters

The rectangular \(2\times3\) block structure provides a direct mechanism for obtaining a high encoding rate.

For a cyclic lift of order \(m\), the construction produces \(6m\) physical qubits and \(2m\) checks of each type. Consequently,

\[
k=6m-\operatorname{rank}(H_X)-\operatorname{rank}(H_Z)
\geq 2m.
\]

At \(m=21\), this guarantees at least 42 encoded qubits. Both check matrices attain full row rank, giving exactly 42.

The principal remaining challenge is attaining distance eight with such sparse checks.

### Why the CSS constraint is economical

The rectangular construction requires

\[
AB^T=BA^T.
\]

For two block rows, this reduces to a single off-diagonal polynomial identity. The diagonal constraints hold automatically in characteristic two.

The discovered supports satisfy that identity through paired cancellations modulo 21.

This permits considerable freedom in selecting the remaining cyclic shifts while maintaining exact commutation.

### Why the distance certificate is especially strong

A CSS code can have low-weight stabilizers in its classical kernels, making distance certification a quotient-space problem.

Here the exhaustive calculation establishes that both classical kernels contain **no nonzero word whatsoever below weight eight**.

Consequently, the lower-bound argument needs no stabilizer-membership classification at weights one through seven. Stabilizer membership is needed for the explicit weight-eight witnesses.

### Why peeling alone would be insufficient

In an erasure-peeling interpretation, a parity check containing exactly one unresolved variable permits that variable to be recovered. If this process stalls, a stopping set remains.

A stopping set need not support a nonzero kernel vector, and a kernel vector need not represent a nontrivial logical operator.

For that reason, a peeling outcome alone would not certify the claimed quantum distance. The exhaustive syndrome calculation supplies the decisive lower bound.

No separate peeling-decoder benchmark was performed in the original run.

### Why the decoder comparison remains important

Both distance seven and distance eight imply the same guaranteed unique-correction radius,

\[
\left\lfloor\frac{d-1}{2}\right\rfloor=3.
\]

The improvement to distance eight removes collisions between weight-three and weight-four error supports. Equal-weight collisions between two weight-four supports remain possible.

Their multiplicity and stabilizer-equivalence structure determine the observed conditional failure probability. This explains how the new code can achieve a strictly stronger distance parameter while performing worse in the particular weight-four experiment.

The defensible discovery is therefore the combination of **rate \(1/3\), exact distance eight, maximum check weight eight, and maximum degree three per basis**, with a reproducible verification certificate and a documented improvement over the checked Challenge frontier.