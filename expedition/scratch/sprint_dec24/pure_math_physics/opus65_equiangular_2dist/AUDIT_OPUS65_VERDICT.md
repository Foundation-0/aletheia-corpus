VERDICT: FAIL

**The numerical bounds survive independent verification.** I found no counterexample to Theorems 1.1–1.3 or to the stated upper bounds at angles \(1/9\) and \(1/11\). However, the package has release-blocking defects in its verification guarantees, mathematical exposition, and novelty attribution.

The most significant findings are that the verifier accepts duplicated spectra in both headline computational proofs, the cubic obstruction has substantially closer antecedents than acknowledged, and the explicit 18-line construction follows from an earlier tensor construction.

## 1. Integrity and reproducibility

All tests used Python 3.14.8, with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`.

| Test | Result |
|---|---|
| `sha256sum -c SHA256SUMS.txt` | PASS, all six files |
| `python3 -I -B run_r4.py --check` | PASS, all three interpreter modes |
| `python3 -I -B verify_equiangular.py` | PASS, 21 checks |
| `python3 -I -B verify_equiangular.py --json` | PASS, empty failure list |
| Unmodified `mutate_equiangular.py` | Environment-blocked |
| In-memory execution of all 87 supplied mutations | PASS, 87 killed, zero survivors, zero misattributions |
| Independent AST inspection of all three programs | PASS |
| Final checksum and directory inspection | PASS |

The reproduced output digests match `R4_RECEIPT.json:2-13`.

```text
stdout  4d3f99501c96592afc5d9ddad73724cb0a702542d9768a7a8ad1db87cb0e610e
json    6f6ffd70d245cd3af611fc37f5f9bd027737da07a6199b4418b01f55c409978f
```

I found no executable bare assertions, true division, floating-point literals, complex literals, or floating-point arithmetic in the supplied verification programs. The intentional source strings used to create malformed mutants are excluded from that statement.

**Environment limitation.** The stock mutation runner requires writable temporary storage at `mutate_equiangular.py:119-145`. It failed with `FileNotFoundError: No usable temporary directory`. Escalated execution was rejected because the approval request failed. I therefore ran the original mutation manifest and attribution logic with an in-memory source transport. This verifies the mutations but does not constitute a successful execution of the unmodified filesystem-based runner.

No audit file was modified. The final directory contained exactly the original seven files and no `__pycache__` or temporary artifacts.

## 2. Blockers

### B1 — The completeness guard accepts omitted headline spectra

**References:** `REPORT.md:48`, `verify_equiangular.py:194-204, 469-474, 648-667, 710-727, 951-980`, `mutate_equiangular.py:104-115`.

The report claims missing, duplicated, or shortened checks fail `manifest_guard`. That guarantee is false.

I replaced the 32 distinct spectra for dimension 38 with copies of one spectrum, and the 44 distinct spectra for dimension 36 with copies of the spectrum attaining the maximum trace. I also registered an existing check twice.

The resulting verifier returned **PASS, 21 checks**, with exit status zero.

Read-only reproduction:

```bash
python3 -I -B - <<'PY'
import runpy, sys

v = runpy.run_path("verify_equiangular.py")
g = v["main"].__globals__
original = g["spectra"]

def duplicate(n, d, a):
    rows = original(n, d, a)
    if (n, d, a) == (165, 38, 7):
        return rows[:1] * len(rows)
    if (n, d, a) == (132, 36, 7):
        return rows[1:2] * len(rows)
    return rows

g["spectra"] = duplicate
g["check"](g["source_lint"])

for args in ((165, 38, 7), (132, 36, 7)):
    rows = duplicate(*args)
    print(len(rows), len(set(rows)))

sys.exit(g["main"]())
PY
```

Observed output:

```text
32 1
44 1
...
VERDICT PASS (21 checks)
```

I separately reproduced the same vulnerability with textual mutations to `spectra`, including the verifier's normal source lint.

Other surviving mutations included:

- Returning `32` immediately from `kappa_three_1_7`.
- Returning `18` immediately from `exact_value_14`.
- Reducing the three parameter pairs tested in `lemma_even_parity` to one.
- Removing the odd-order quadratic congruence check.
- Disabling the entire \(\kappa_1\) branch.

The original files do enumerate the correct spectra. The defect concerns the claimed ability to detect lost coverage.

**Required fix**

1. Reject duplicate check registrations before assigning to `CHECKS`.
2. Check uniqueness and exact membership of spectra, including multiplicities.
3. Record individual case identifiers actually visited by each critical proof.
4. Compare these identifiers against independently generated or independently certified expected sets.
5. Add the surviving mutations above to the suite.
6. Narrow the guarantee in `REPORT.md:48` to precisely what is enforced.

Case counts alone are insufficient evidence of exhaustive coverage.

### B2 — False lattice assertion in the report

**References:** `REPORT.md:33-35`, `MANUSCRIPT.md:67-75, 91-97`.

The report claims that integrality places the Seidel eigenvalues on \(2\mathbb Z+1\) for even order. This is false. Algebraic integrality does not imply rational integrality.

A concrete counterexample uses the graph

\[
2K_4\sqcup4K_1
\]

and its order-12 Seidel matrix \(S=J-I-2A\). Its spectrum is

\[
-7,\quad 1^{(6)},\quad -1^{(3)},\quad 2+\sqrt{33},\quad 2-\sqrt{33}.
\]

The smallest eigenvalue is \(-7\), so this is an actual example in the prescribed-angle setting.

The two irrational eigenvalues arise from the quotient matrix

\[
\begin{pmatrix}1&4\\8&3\end{pmatrix}.
\]

The manuscript's Lemma 2.1 correctly establishes the weaker algebraic-integrality statement.

**Required fix:** Replace `REPORT.md:33` with a statement explaining that the shifted eigenvalues are algebraic integers for even order, and that the product over exceptional roots supplies the integrality obstruction. Remove the assertion that every eigenvalue belongs to an odd-integer lattice.

Also qualify the tiny-diagonal heuristic at line 35. Several of the package's own examples have odd diagonal \(5\).

### B3 — The justification for the two-distance sign restriction is invalid

**References:** `MANUSCRIPT.md:254-258`, `verify_equiangular.py:943-947`, `mutate_equiangular.py:103`.

Corollary 7.1 itself is correct. The subsequent simplex example does not establish the claimed necessity of its sign hypothesis.

For simplex edge midpoints,

\[
s=\frac{D-3}{2(D-1)},\qquad
t=-\frac2{D-1}.
\]

Consequently,

\[
\frac{2-s-t}{s-t}=3,
\]

whereas the corollary fixes this ratio at \(7\).

Reproduction:

```bash
python3 -I -B - <<'PY'
from fractions import Fraction as F

for D in (13, 18, 22, 28, 30, 31, 35, 37):
    s = F(D-3, 2*(D-1))
    t = F(-2, D-1)
    print(D, F(2-s-t, s-t))
PY
```

Every output ratio is \(3\).

There is a further distinction worth preserving. The eight numerical conclusions in the corollary remain valid for \(s+t\geq0\) by an independent argument.

Set

\[
B=\frac{2G-(s+t)J}{s-t},
\]

where \(G\) is the original Gram matrix. The diagonal of \(B\) is \(7\), and its off-diagonal entries are \(\pm1\). When \(s+t\geq0\), \(B\) has at most \(D\) positive eigenvalues. Their sum is at least \(7n\). Cauchy–Schwarz gives

\[
49n^2\leq Dn(n+48).
\]

Thus, for \(D<49\),

\[
n\leq\left\lfloor\frac{48D}{49-D}\right\rfloor.
\]

For the eight dimensions, this gives respectively

\[
17,\ 27,\ 39,\ 64,\ 75,\ 82,\ 120,\ 148.
\]

**Required fix:** Delete the simplex justification or replace it with a valid ratio-7 example.

For the general comparison with \(N_{1/7}(D+1)\), use normalized characteristic vectors of affine lines in \(\mathrm{AG}(k,4)\). With \(D=4^k\), these give \(D(D-1)/12\) vectors with inner products \(1/4\) and \(0\), hence ratio \(7\) and positive sum. Their quadratic cardinality eventually exceeds the linear fixed-angle maximum established by [Jiang, Tidor, Yao, Zhang and Zhao, Theorem 1.2](https://arxiv.org/pdf/1907.12466).

The boundary case \(s+t=0\) already consists of equiangular vectors with inner products \(\pm1/7\).

### B4 — Material overstatement of novelty

**References:** `MANUSCRIPT.md:8-9, 51-55, 143-153, 191-195, 239-242, 246-252`, `REPORT.md:19-29`.

Several results have earlier derivations that are closer than the report acknowledges.

#### B4.1 — The cubic obstruction and dimension 29

[Greaves 2018, Lemma 4.5 and Corollary 4.6](https://arxiv.org/pdf/1612.03644#page=9) already use a positive-semidefinite cubic polynomial in a Seidel matrix and diagonal parity to exclude four-integral-eigenvalue spectra.

Both dimension-29 spectra at `MANUSCRIPT.md:195` satisfy the hypotheses of that corollary. The exceptional eigenvalues are respectively \(12\) and \(8\), each simple and even. The cubic traces are \(57\) and \(45\).

Moreover, the requisite spectral reduction at defect \(3/4\) can be recovered using the earlier coefficient-divisibility and arithmetic–geometric-mean method of [Greaves–Syatriadi–Yatsyna 2021, Lemmas 2.7–2.8 and Section 3](https://arxiv.org/pdf/2002.08085).

For completeness, let \(g\) be the exceptional degree and \(t\) the exceptional root sum. Applying AM–GM separately to the products at zero and one yields

\[
t+\frac34\geq g4^{-1/g},\qquad
g-t+\frac34\geq g4^{-1/g}.
\]

Since \(g4^{-1/g}>g-\ln4\) and \(t\) is half-odd integral, both \(t\) and \(g-t\) are at most \(3/2\). Hence \(g\leq3\).

- For \(g=3\), the polynomial is \(2x^3-3x^2+k\). Real-rootedness requires \(k=0\) or \(1\), introducing a forbidden root.
- For \(g=2\), the two possibilities have a root at zero or one.
- For \(g=1\), the roots are precisely \(-1/2\) and \(3/2\).

Thus the dimension-29 exclusion has a short derivation using existing machinery.

The same applies to every reported cubic-trace row at \(1/9\) and \(1/11\).

**Required fix:** Cite Greaves's cubic obstruction explicitly. Describe Theorem 5.2 as a generalization or reformulation of that argument. Reclassify the seven numerical cubic-trace applications as `N0`-derivable under the report's own definition. The possibility that individual numerical values were previously unprinted can be recorded separately.

#### B4.2 — The odd-diagonal result has a stronger earlier antecedent

[Greaves 2018, Corollary 2.8](https://arxiv.org/pdf/1612.03644#page=5) supplies the relevant modulo-four congruence for even-order Seidel matrices with three distinct eigenvalues.

At defect zero, the corresponding matrix is, up to sign, \(2F\). When \(\gamma\) is odd, that congruence makes every entry of \(F\) odd after switching. The row-norm argument of Theorem 4.3 then immediately gives

\[
\rho(n+\gamma^2-1)\leq \gamma^2n.
\]

This antecedent covers diagonals larger than three. It also avoids the manuscript's extra assumption \(n\equiv2\pmod4\) in the three-eigenvalue setting.

The affected additional rows include the diagonal-five cases

\[
(9,43),\ (9,47),\ (11,52),\ (11,58).
\]

**Required fix:** Treat Theorem 4.3 as a self-contained proof of a consequence of Greaves's congruence. Classify all five additional-angle D rows as `N0`-derivable.

#### B4.3 — The \(1/11\), dimension-84 row is already excluded

The hypothetical spectrum is

\[
(-11)^{188},\quad23^{16},\quad25^{68}.
\]

Apply [Greaves–Koolen–Munemasa–Szöllősi 2016, Theorem 5.25](https://arxiv.org/pdf/1403.2155#page=19) with \(\lambda=-11,\mu=25,\nu=23\).

Its conditions hold:

\[
\lambda+\mu=14\equiv270\pmod4,\qquad
|271+\lambda\mu|=4.
\]

The theorem requires

\[
23\leq\frac{272}{16}-1=16,
\]

a contradiction.

**Required fix:** Reclassify \(N_{1/11}(84)\leq271\) as `N0`-derivable.

#### B4.4 — The 18-line construction follows from an existing tensor method

The tensor construction in [GKMS 2016, Proposition 5.11 and the proof of Lemma 5.12](https://arxiv.org/pdf/1403.2155#page=14) gives a short alternative derivation.

Take a symmetric conference matrix of order 10. Delete one row and the corresponding column to obtain a Seidel matrix \(C\) with spectrum

\[
-3^{(4)},\quad0,\quad3^{(4)}.
\]

Apply the same tensor formula

\[
S'=I_{18}+(C-I_9)\otimes J_2.
\]

Its spectrum is

\[
-7^{(4)},\quad-1,\quad1^{(9)},\quad5^{(4)}.
\]

This gives 18 lines in dimension 14.

I additionally verified that the submitted 18-line witness is switching-equivalent to the corresponding construction from the \(3\times3\) rook graph.

The upper bound follows from [Djaljapayan–Liao–Yu, Lemma 2.4](https://arxiv.org/pdf/2611.34855#page=5).

**Required fix:** Attribute both ingredients. The exact value may still be previously unrecorded, but its derivability from existing methods should be stated explicitly.

---

## 3. Independent mathematical verification

The following checks used fresh pure-Python implementations independent of the supplied verifier. I subsequently compared the resulting factor sets with those generated by the package.

### 3.1 Theorem 1.1 — Infinite family

**References:** `MANUSCRIPT.md:21-23, 224-237`, `verify_equiangular.py:814-868`.

**Result: PASS**, with the intended positive-\(a\) convention.

Writing \(a=18t+7\), \(t\geq0\), I obtained

\[
\begin{aligned}
d&=216t^2+166t+32,\\
n&=648t^2+486t+90,\\
m&=27t+9,\\
c&=2a-3,\\
T&=216t^2+153t+27,\\
d-T&=13t+5,\\
\delta&=27t^2+9t.
\end{aligned}
\]

These establish all required integrality and parity conditions. In particular, \(\delta=9t(3t+1)\) is even.

The identities

\[
\alpha=a-1,\quad\beta=1,\quad
\delta=\frac{(a-1)(a-7)}{12}
\]

are correct.

The relative-bound denominator and remainder satisfy

\[
a^2-d=\frac{3a^2+a-1}{9}>0,
\]

\[
d(a^2-1)-n(a^2-d)=\frac{a^2+a-2}{9},
\]

and their difference is \((2a^2+1)/9>0\).

The lower-rank exclusion is also correct:

\[
na^2-(d-1)(n+a^2-1)
=\frac{(a-1)(26a+16)}9>0.
\]

For the final inequality, the square-root estimate is valid because \(a\geq7\), and

\[
216(2a+1)(2a-5)-5(11a-17)^2
=259a^2+142a-2525>0.
\]

I independently tested the unsimplified radical inequality by exact squaring for \(0\leq t\leq1000\), checking positivity before squaring.

| \(a\) | \(d\) | \(n\) | \(\delta\) | \(T\) | Lower-rank gap | Bound |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 32 | 90 | 0 | 27 | 132 | 89 |
| 25 | 414 | 1224 | 36 | 396 | 1776 | 1223 |
| 43 | 1228 | 3654 | 126 | 1197 | 5292 | 3653 |
| 61 | 2474 | 7380 | 270 | 2430 | 10680 | 7379 |

At \(a=7\), the radical contribution vanishes. There is no division by \(\delta\) and no missing boundary argument.

Remark 6.1 is correct because \(0\leq T\leq d\), and

\[
\delta(m+j)-\delta(m)=dj(j+1)-2Tj
\]

is nonnegative for integer \(j\).

### 3.2 Lemmas 2.1–2.3 and Theorem 2.4

**References:** `MANUSCRIPT.md:61-103`.

**Result: PASS.**

The adjugate argument correctly proves the required coefficient integrality. The even-order derivative argument uses the fact that odd-order alternating matrices over \(\mathbb F_2\) are singular.

For each exceptional root \(x\),

\[
y=x(x-1)\geq-\frac14.
\]

The logarithmic inequality holds on both components of its domain. The product satisfies

\[
\prod_{\mathrm{exc}}y_i=q(0)q(1).
\]

For even order its absolute value is at least \(1\), and for odd order at least \(1/4\). Hence the stated degree bounds follow.

For odd order, the half-odd root sum and integral \(2e_2\) give

\[
\delta\equiv-\frac14\pmod1.
\]

At \(\delta=-1/4\), there is exactly one exceptional root, namely \(1/2\). The positive-semidefinite cubic argument gives the required \(n\leq2m+1\).

#### Independent factor enumeration

I used Hermite moment matrices and exact positive-semidefiniteness tests for real-rootedness, with a full coefficient scan. This differs from the supplied Sturm-chain and interval-termination implementation.

All independently generated factor sets agreed exactly with the package.

| Order | Defect | Counts by degree, starting at degree 1 | Total |
|---|---:|---|---:|
| Even | 0 | Constant factor only | 1 |
| Even | 2 | 2, 1 | 3 |
| Even | 4 | 0, 7, 4, 1 | 12 |
| Even | 6 | 2, 3, 20, 14, 4, 1 | 44 |
| Odd | \(-1/4\) | 1 | 1 |
| Odd | \(3/4\) | 2 | 2 |
| Odd | \(7/4\) | 0, 4, 1 | 5 |
| Odd | \(11/4\) | 0, 6, 6 | 12 |
| Odd | \(15/4\) | 2, 2, 17, 10, 1 | 32 |

The explicit small lists in `MANUSCRIPT.md:97` are complete.

### 3.3 Parity lemmas and structural obstructions

I independently tested all labelled Seidel matrices of orders 2 through 6, together with 21,621 order-7 matrices. The checks used adjacency bitsets, direct square and cube calculations, and included negative choices of \(m\).

| Result | References in manuscript | Finding |
|---|---|---|
| Lemma 3.1 | 113-125 | PASS. Both quadratic congruences and diagonal parity of \(H\) hold. |
| Theorem 4.1 | 129-137 | PASS. Both trace identities and the Frobenius lower bound are correct. |
| Theorem 4.2 | 139-141 | PASS. The sign split accounts for \(y<0\), \(0<\nu<1\), and \(\nu\geq1\). |
| Theorem 4.3 | 143-153 | PASS mathematically. Earlier derivability is addressed in B4. |
| Theorem 4.4 | 155-179 | PASS. The projection, parity, row-capacity and multiplicity arguments hold. |
| Lemma 5.1 | 183-189 | PASS. Odd-degree switching works without connectivity. |
| Theorem 5.2 | 191-195 | PASS mathematically. See B4 for attribution. |
| Theorem 5.3 | 197-203 | PASS. The entrywise quadratic inequality and Rayleigh bound have the correct directions. |

Specific edge cases:

- Neither parity class has to be nonempty.
- No connectedness or irreducibility assumption is required.
- The zero diagonal of a PSD matrix forces the corresponding row and column to vanish.
- In Theorem 4.4, a zero-weight coordinate and diagonal \(2\) force the relevant projection to have positive rank and \(\Theta>0\).
- The signed row inequality remains valid when \(c\) or \(c+2\) is negative. Using the absolute value would give a stronger necessary condition.
- The maximal-\(W\) choice at line 167 provides a uniform capacity bound over all projection classes.
- The spectral-zero cases in Theorem 5.3 cause no difficulty because the strict contradictions have positive slack.

### 3.4 Headline \(1/7\) bounds

**Result: all four independently confirmed.**

| Dimension | Excluded \(n\) | Independent certificate |
|---:|---:|---|
| 29 | 69 | Two cubic traces \(57,45<69\) |
| 31 | 82 | Three zero-weight profiles, all impossible |
| 36 | 132 | Maximum quadratic trace \(8208<8712\) over 44 spectra |
| 38 | 165 | All 32 spectra violate Theorem 5.3 |

For dimension 31, I independently relaxed the integer profile conditions to real inequalities. Even this relaxation is infeasible.

| Exceptional factor | \(\rho\) | \(\tau\) | Minimum violation of (6) |
|---|---:|---:|---:|
| \(x+1\) | 9 | 32 | 8 |
| \(x-2\) | 6 | 44 | 32 |
| \(x^2-x-1\) | 7 | 38 | 26 |

For dimension 36, the independent trace range is exactly \([5328,8208]\), with the maximum attained by \(x-3\).

For dimension 38, I used companion matrices and positivity of the coefficients of the shifted characteristic polynomial to verify the required eigenvalue inequality independently of Sturm root counting. The slack

\[
\frac{3n^2-\operatorname{tr}M_0^2}{2n}
\]

ranges from \(14869/165\) to \(19477/165\). The supplied rational-floor test uses \(-7/4\) in 30 cases and \(-1\) in two cases. All pass.

### 3.5 Remaining dimensions at \(1/7\)

The complete independently verified upper-bound table is:

| \(d\) | Bound | \(d\) | Bound | \(d\) | Bound |
|---:|---:|---:|---:|---:|---:|
| 14 | 18 | 23 | 41 | 32 | 89 |
| 15 | 21 | 24 | 45 | 33 | 98 |
| 16 | 23 | 25 | 50 | 34 | 108 |
| 17 | 25 | 26 | 53 | 35 | 120 |
| 18 | 27 | 27 | 58 | 36 | 131 |
| 19 | 29 | 28 | 64 | 37 | 148 |
| 20 | 32 | 29 | 68 | 38 | 164 |
| 21 | 36 | 30 | 75 | 39 | 186 |
| 22 | 38 | 31 | 81 | 40 | 212 |

The eight first-order defects match `MANUSCRIPT.md:209-216`. The three odd-diagonal rank inequalities have strict violation margins \(72,72,360\).

Every improved row passes the smaller-rank exclusion. The statement that 18 of 32 spectra have been excluded in dimension 30, at `REPORT.md:42`, also independently checks out.

### 3.6 Explicit construction \(N_{1/7}(14)=18\)

**References:** `MANUSCRIPT.md:246-250`, `verify_equiangular.py:760-786`.

**Result: PASS.**

I reconstructed the polar form by direct coordinate pairing, independently of the package's quadratic-form evaluation method.

The selected binary integers are

```text
1, 5, 6, 11, 12, 19, 23, 25, 26,
33, 34, 38, 43, 44, 48, 52, 61, 62
```

The ambient shifted matrix satisfies \(A_{36}^2=12A_{36}\).

For the principal submatrix \(A=S+7I\), I independently obtained

\[
\operatorname{spec}(A)=
\{0^{(4)},6^{(1)},8^{(9)},12^{(4)}\}.
\]

Consequently,

\[
\operatorname{spec}(G)=
\left\{0^{(4)},\frac67,
\left(\frac87\right)^{(9)},
\left(\frac{12}7\right)^{(4)}\right\}.
\]

The Gram matrix is PSD, has rank exactly 14, has unit diagonal and has every off-diagonal entry equal to \(\pm1/7\).

A separate rational \(LDL^\mathsf T\) elimination produced 14 positive pivots and four zero pivots.

Independent reproduction:

```bash
python3 -I -B - <<'PY'
from fractions import Fraction as F
from itertools import product

points = [
    (f,e,d,c,b,a)
    for a,b,c,d,e,f in product((0,1), repeat=6)
    if (f*e+d*c+b*a+f+e) % 2
]
indices = (0,3,4,8,9,12,15,16,17,20,21,24,28,29,30,31,33,34)

def entry(x,y):
    if x == y:
        return 7
    return 2*(sum(x[i]*y[i^1] for i in range(6)) % 2)-1

G = [[F(entry(points[i],points[j]),7)
      for j in indices] for i in indices]

if len(points) != 36 or len(set(indices)) != 18:
    raise ValueError("construction size")

for i,row in enumerate(G):
    for j,v in enumerate(row):
        if v != G[j][i] or abs(v) != (1 if i==j else F(1,7)):
            raise ValueError("Gram entries")
    if row[i] != 1:
        raise ValueError("diagonal")

pivots = []
while G:
    h = G[0][0]
    if h < 0 or (h == 0 and any(G[0])):
        raise ValueError("not PSD")
    pivots.append(h)
    G = [[u-r[0]*w*F(1,h) if h else u
          for u,w in zip(r[1:],G[0][1:])]
         for r in G[1:]]

print("rank",sum(h>0 for h in pivots))
print("nullity",sum(h==0 for h in pivots))
PY
```

The upper and lower bounds therefore establish the exact value.

### 3.7 Additional angles

All 18 reported additional-angle improvements independently pass.

| Cosine | Cubic trace | Odd diagonal | Unit diagonal | Zero weight |
|---|---|---|---|---|
| \(1/9\) | 37→66, 53→150, 58→200 | 43→89, 47→109 | 48→115, 60→227 | 49→121 |
| \(1/11\) | 51→86, 89→332, 94→416 | 52→89, 58→109, 73→181 | 47→75, 82→251 | 71→169, 84→271 |

The independent maximum unit-diagonal traces were \(3376,18288,1936,10512\), respectively, for \((9,48),(9,60),(11,47),(11,82)\).

The relaxed zero-weight inequalities have strictly positive minimum violation margins in every applicable spectrum.

### 3.8 Corollary 7.1

**Result: PASS for the stated theorem.**

The lift multiplies the original coordinates by \(\sqrt{2/(2-s-t)}\) and appends a common coordinate of squared magnitude \(-(s+t)/(2-s-t)\). Its Gram matrix is

\[
G'=\frac{2G-(s+t)J}{2-s-t}.
\]

This is PSD of rank at most \(D+1\). The off-diagonal entries are exactly

\[
\pm\frac{s-t}{2-s-t}=\pm\frac17.
\]

Distinct lifted vectors cannot become antipodal, and a lower-dimensional original span is harmless.

The construction is classical. [Glazyrin and Yu, proof of Theorem 1](https://arxiv.org/pdf/1611.09479#page=14) explicitly attribute the lifting observation to Delsarte, Goethals and Seidel.

All eight numerical corollary values are correct. The subsequent necessity argument requires the B3 correction.

---

## 4. Novelty and prior-art disposition

The following is my recommended classification under `REPORT.md:4-5`.

| Report reference | Result | Recommended disposition |
|---|---|---|
| 19 | Lemma 2.3 | `N1` plausible, with earlier AM–GM and coefficient methods acknowledged |
| 20 | Theorems 4.1, 4.2, 4.4, 5.3 | `N1` plausible |
| 20 | Theorem 5.2 | Existing cubic-parity argument generalized. Cite Greaves 2018 |
| 21 | Theorem 4.3 | `N0`-derivable, self-contained alternative proof |
| 22 | Infinite family | Retain `N2_provisional`, first member `N0` |
| 23 | Dimensions 31, 36, 38 | Retain `N2_provisional` |
| 23 | Dimension 29 | `N0`-derivable |
| 24 | Dimensions 19, 23, 32 | `N0` correct |
| 25 | Eight first-order rows | `N0` correct |
| 26 | Exact value in dimension 14 | Existing-tool derivation. First explicit publication remains uncertain |
| 27 | Additional-angle C and D rows | `N0`-derivable |
| 27 | Additional-angle U rows | Retain `N2_provisional` |
| 27 | Z rows at \((9,49),(11,71)\) | Retain `N2_provisional` |
| 27 | Z row at \((11,84)\) | `N0` |
| 28 | Two-distance corollary | Classical lift applied to the numerical results |
| 29 | Angle \(1/5\) controls | `N0` correct |

The literature search supports the following additional conclusions.

- The first-order attribution is broadly correct. [GKMS 2016, Theorem 5.21](https://arxiv.org/pdf/1403.2155#page=17) and [Greaves 2018, Theorem 6.2](https://arxiv.org/pdf/1612.03644#page=15) establish the relevant earlier spectral refinement.
- The numerical claims concerning dimensions 14, 16 and 17 agree with [GSY 2021](https://arxiv.org/abs/2002.08085) and [GSY 2023](https://arxiv.org/abs/2104.04330).
- The reported preprints concerning dimensions 18–20 are genuine. [Djaljapayan–Liao–Yu, version 2](https://arxiv.org/abs/2611.34855) reports the three exact values. [Greaves–Phan–Zhu](https://arxiv.org/abs/2612.07140) independently reports the dimension-19 result.
- The citation to [DLY version 1, Proposition 5.3](https://arxiv.org/pdf/2611.34855v1#page=69) for \(N_{1/7}(10)=12\) and \(N_{1/7}(11)=13\) is correct.
- [Lin–Yu, Table 3](https://arxiv.org/pdf/1801.04502#page=5) indeed lists the plain relative bounds in dimensions 39–42 and the stated constructions.
- [Balla–Dräxler–Keevash–Sudakov](https://arxiv.org/abs/1606.06620) and [Jiang–Tidor–Yao–Zhang–Zhao](https://arxiv.org/abs/1907.12466) concern sufficiently large dimensions at fixed angle. Their results do not directly eliminate the surviving small-dimensional claims or the varying-angle infinite family.

I found no earlier result establishing the entire infinite family or all three surviving headline bounds. This is a provisional literature finding, not a proof of priority.

## 5. Warnings and hardening recommendations

### W1 — Incorrect attribution of the earlier dimension-18 upper bound

**References:** `REPORT.md:11`, `MANUSCRIPT.md:49, 271-272`.

The upper bound 59 is incorrectly attributed to GSY 2023.

[GSY 2023, Table 1](https://arxiv.org/pdf/2104.04330#page=2) lists \(57\)–\(60\). The improvement to 59 is due to [Greaves and Syatriadi, JCTA 201 (2024), 105812](https://arxiv.org/abs/2206.04267).

**Fix:** Add the two-author reference and correct the report.

### W2 — Overbroad statement of open dimensions

**References:** `REPORT.md:13`, `MANUSCRIPT.md:252`.

The interval \(21\leq d\leq43\) contains known exact fixed-angle values in dimensions 21, 25, 28, 35 and 43. The statement that the entire interval is open conflicts with the manuscript itself.

**Fix:** State that several dimensions in this interval remain open and list the known tight cases. Add explicit references for the Taylor construction and the classical tight frames.

### W3 — Silent command-line handling and accidental receipt overwrite

**References:** `verify_equiangular.py:961-989`, `run_r4.py:47-72`, `mutate_equiangular.py:129-169`.

Both of these commands returned PASS during the audit:

```bash
python3 -I -B verify_equiangular.py --jsno
python3 -I -B run_r4.py --check --typo
```

A misspelling of `--check` alone would select the receipt-writing branch in a writable environment. I did not execute that branch.

The mutation program ignores command-line arguments altogether.

**Fix:** Use `argparse.ArgumentParser(allow_abbrev=False)` in all three programs. Reject unknown arguments with exit status 2. Require a deliberate `--write` option for receipt generation.

### W4 — Unnecessary approximate endpoints in exact root checks

**References:** `verify_equiangular.py:226-230, 298-322`.

The open-interval root predicate uses an arbitrary rational epsilon. It fails as a general predicate.

```bash
python3 -I -B - <<'PY'
import runpy
v = runpy.run_path("verify_equiangular.py")
print(v["has_root_between_0_and_1"]((2,-2000007,1)))
PY
```

Output:

```text
False
```

The polynomial \(2x^2-2000007x+1\) has a root strictly between zero and the chosen epsilon.

The artificial upper endpoint \(10^6\) in `kappa_three` has a related issue.

Neither defect affects the enumerated small factors in this release.

**Fix:** Use exact Sturm variations at zero and one, since admissible exceptional factors have neither endpoint as a root. Use variations at positive infinity for the upper-tail test. Replace the stepping search with certified rational inequalities, and test both quadratic branches independently.

### W5 — Weak source lint and tautological arithmetic checks

**References:** `verify_equiangular.py:478-489, 810-868`, `run_r4.py:31-38`.

The current sources use exact arithmetic. The lint does not enforce that invariant comprehensively.

For example, introducing the expression

```python
_unused = 2 ** -1
```

in an in-memory source mutation passes all 21 checks while performing floating-point arithmetic.

The check `need(45 <= 48, ...)` at line 852 is a constant truth. It verifies no dependency between the implemented square-root estimate and its parameters.

**Fix:** Check exponent types and signs, reject explicit complex construction and indirect true division, and derive the square-root inequality from the same symbolic expressions used in the family proof. Add mutants for negative integer exponents and complex constructors.

The analytic helper should explicitly require nonnegative integral defect before its `int(5 * delta)` conversion.

### W6 — Enumeration completeness requires additional documentation

**References:** `MANUSCRIPT.md:95-97, 262`, `verify_equiangular.py:115-171, 584-606`.

The supplied enumeration passed an independent complete scan. However, its early exit after the first failed coefficient following a successful run relies on the admissible constant terms forming an interval. This follows from interlacing and the extrema of the antiderivative, but the manuscript does not explain it.

The independent discriminant oracle covers only monic factors of degrees at most three.

**Fix:** Document the coefficient interval argument or remove the early exit. Add a separate Hermite-matrix enumeration covering the degree-five and degree-six cases and both leading coefficients. Pin the degree histograms, not just the totals.

### W7 — Controls and external data need clearer boundaries

**References:** `MANUSCRIPT.md:262`, `verify_equiangular.py:539-557, 742-748, 871-926, 930-948`.

The tables `TABLE_7` and `OTHER` are recomputed against the obstruction engine. They are not blindly accepted as proofs.

However:

- `KNOWN_5` is imported mathematical knowledge encoded as constants.
- The 344-line Taylor system is a parameter control, without a reconstructed Gram matrix.
- `lemma_odd_congruence` tests \(M_0\) directly but omits the corresponding \(M_1\) congruence.
- Only one of the four numerical lifting pairs has ratio 7.
- The unrestricted two-distance maxima are external results.
- The defect cutoffs at `verify_equiangular.py:340,355` limit the search performed by the generic engine.

**Fix:** Separate independently certified constructions from external consistency controls in the JSON output. Add direct \(M_1\) checks, multiple ratio-7 inputs, explicit tests of the dimension-30 \(\kappa_1\) exclusions, and documentation of the search cutoffs.

### W8 — Mutation transport is incompatible with a fully read-only environment

**References:** `mutate_equiangular.py:119-145`.

The current implementation correctly uses self-cleaning temporary directories on an ordinary writable system. It cannot run unchanged in this audit environment.

My successful read-only reproduction was:

```bash
python3 -I -B - <<'PY'
import contextlib, json, runpy, subprocess, sys

m = runpy.run_path("mutate_equiangular.py")

def ram(src, folder):
    code = """import sys, io
s=sys.stdin.read()
__file__='<memory>'
open=lambda *a,**k: io.StringIO(s)
exec(compile(s,__file__,'exec'))"""
    r = subprocess.run(
        [sys.executable, "-I", "-B", "-c", code,
         "--json", "--fail-fast"],
        input=src, text=True, capture_output=True, timeout=240
    )
    if r.stderr:
        raise RuntimeError(r.stderr)
    return r.returncode, json.loads(r.stdout)["failed"]

m["tempfile"].TemporaryDirectory = contextlib.nullcontext
m["main"].__globals__["run"] = ram
sys.exit(m["main"]())
PY
```

Result:

```text
mutants=87 killed=87 survivors=0 misattributed=0
```

**Fix:** Add an officially supported in-memory execution option, preserving source lint, subprocess isolation and first-failure attribution.

### W9 — Minor statement and reference issues

**References:** `MANUSCRIPT.md:5-7, 21, 51, 57, 123`, `verify_equiangular.py:816`.

- State \(a\geq7\) explicitly in Theorem 1.1 and the abstract to exclude negative residue representatives.
- Describe Theorem 2.4 as a formulation obtained from earlier arguments, noting the hypotheses in the cited original statements.
- In the triangle-counting proof, explicitly restrict \(j,k\neq i\).
- The value 276 at \(D=23\) equals \(D(D+1)/2\), so it is redundant as a numerical exception.
- The infinite-family verifier docstring refers to Theorem 6.1 instead of Theorem 1.1.

**Fix:** Correct these statements and regenerate the receipt and checksum manifest after any source changes.

## 6. Final assessment

| Component | Disposition |
|---|---|
| Infinite-family theorem | PASS |
| Defect lemma and all small factor lists | PASS |
| Structural obstruction proofs | PASS |
| All fifteen \(1/7\) improvements | PASS |
| Explicit 18-line construction | PASS |
| All eighteen additional-angle improvements | PASS |
| Corollary 7.1 itself | PASS |
| Sign-necessity justification | FAIL |
| Report's spectral-integrality explanation | FAIL |
| Novelty classification | FAIL |
| Verifier completeness guarantee | FAIL |
| Original mutation manifest under in-memory execution | PASS |
| Unmodified mutation execution | Environment-blocked |

**Release recommendation:** Hold the current package until B1–B4 are corrected. The mathematical core is substantially sound, and none of the independently checked numerical upper bounds needs withdrawal. The principal revisions concern verification integrity, precise scope, and attribution of existing mathematical methods.
