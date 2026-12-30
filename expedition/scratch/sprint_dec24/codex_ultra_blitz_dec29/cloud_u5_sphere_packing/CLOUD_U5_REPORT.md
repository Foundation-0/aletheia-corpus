# CLOUD-U5 — Certified spherical-code improvements

**Result: 21 strict improvements over Henry Cohn’s live spherical-code table, in dimensions 22 and 23.**

The certificates include explicit algebraic constructions and fully rational unit-vector realizations. Every reported improvement survives the table’s twelve-decimal-place acceptance criterion.

| Verification item | Result |
|---|---:|
| Improved dimension–cardinality entries | **21** |
| Explicit parameterized constructions | 13 |
| Additional improvements by deletion | 8 |
| Pairwise comparisons per realization | 85,491 |
| Total algebraic and rational pair checks | 170,982 |
| Isolated Python verification modes | **3/3 PASS** |
| Adversarial corruptions rejected | **10/10** |
| Bare `assert` statements | 0 |
| External verifier dependencies | 0 |

The strongest improvement in this batch is \((d,N)=(23,88)\), where the published cosine bound decreases from \(0.090895083541\) to \(0.090862910761\).

These are explicit spherical-code construction records relative to the inspected table. I have not established global optimality, an improved kissing number, or an improved Euclidean sphere-packing density.

The completed exact verifier is written in Python. No Lean formalization was produced or compiled.

---

## 1. Live baselines and Law 4 accounting

### 1.1 Sources inspected

The primary comparison is against the live [Table of spherical codes](https://spherical-codes.org/), maintained by Henry Cohn, and its [machine-readable table](https://spherical-codes.org/plain).

The table explicitly specifies that its cosines are rigorous upper bounds rounded upward to twelve decimal places. Its [submission criteria](https://spherical-codes.org/upload-code) require a strictly smaller rounded-up cosine, including comparisons against values inherited from larger configurations.

The appropriate archival citation is Henry Cohn, [Table of spherical codes, DSpace@MIT](https://dspace.mit.edu/handle/1721.1/153543).

I inspected the table on **2026-12-29 UTC**. The machine-readable snapshot had a reported last-modified time of 16:17:37 UTC. A subsequent live recheck reproduced its SHA-256 hash.

Additional sources inspected include the following.

| Source | Relevance |
|---|---|
| [Foundation-0/quotient-lp-bounds](https://github.com/Foundation-0/quotient-lp-bounds) | Target integration repository |
| [PR #31](https://github.com/Foundation-0/quotient-lp-bounds/pull/31) | Public, open, complementary-cap LP presolving and CUT certificates |
| [PR #12](https://github.com/Foundation-0/quotient-lp-bounds/pull/12) | Existing exact spherical Delsarte precedent |
| [Henry Cohn’s kissing-number table](https://cohn.mit.edu/kissing-numbers/) | Current kissing-number baselines |
| [Henry Cohn’s packing table](https://cohn.mit.edu/sphere-packing/) | Current packing-density baselines |
| [Sloane, Hardin and Smith](https://www.neilsloane.com/packings/) | Historical spherical-code library |
| [Icosahedral codes](https://www.neilsloane.com/icosahedral.codes/) | Three-dimensional restricted-symmetry library |
| [Crawford’s spherical-code records](https://github.com/jrc-exp/spherical-codes-records/tree/dd944ab9d90b71a17df0750e1f59e6ba0a58b03b) | Prior computational constructions and optimization methods |
| [Cohn–de Laat–Leijenhorst](https://arxiv.org/abs/2403.16874) | Exact SDP optimality results and known base configurations |
| [Bachoc–Vallentin](https://arxiv.org/abs/math/0608426) | Three-point SDP bounds |
| [Machado–de Oliveira Filho](https://doi.org/10.1080/10586458.2017.1286273) | Symmetry-reduced SDP bounds |
| [Ganzhinov](https://arxiv.org/abs/2207.08266) | Highly symmetric constructions |
| [Cohn–Li](https://arxiv.org/abs/2411.04916) | Kissing configurations in dimensions 17–21 |
| [Afkhami-Jeddi et al.](https://arxiv.org/abs/2006.02560) | High-dimensional packing bounds |

I selected Track B because the live spherical-code table offered a concrete opportunity for exact improvements through finite-geometry constructions.

### 1.2 Executive summary of all 21 certified results

Define

\[
s(d,N)=
\inf_{\substack{X\subset S^{d-1}\\|X|=N}}
\max_{\substack{x,y\in X\\x\ne y}}\langle x,y\rangle.
\]

Smaller is better.

All decimal entries below are rounded **upward**, including the new results. Each decimal is an exact rational upper bound with denominator \(10^{12}\).

The certificate identifiers in the final column refer to the exact fractions in Section 1.3.

| \(d\) | \(N\) | Published bound | New certified bound | Improvement in \(10^{-12}\) units | Certificate |
|---:|---:|---:|---:|---:|---|
| 22 | 75 | 0.083333321211 | **0.083333320701** | 510 | A75 |
| 22 | 76 | 0.083333330851 | **0.083333330767** | 84 | A76 |
| 22 | 77 | 0.083333333330 | **0.083333332263** | 1,067 | A77 |
| 22 | 78 | 0.083333333333 | **0.083333333136** | 197 | A79 |
| 22 | 79 | 0.083333333334 | **0.083333333136** | 198 | A79 |
| 23 | 87 | 0.090831494318 | **0.090812346978** | 19,147,340 | B87 |
| 23 | 88 | 0.090895083541 | **0.090862910761** | 32,172,780 | B88 |
| 23 | 89 | 0.090905600462 | **0.090905416822** | 183,640 | B90 |
| 23 | 90 | 0.090908501782 | **0.090905416822** | 3,084,960 | B90 |
| 23 | 91 | 0.090908933437 | **0.090908268032** | 665,405 | B92 |
| 23 | 92 | 0.090909075073 | **0.090908268032** | 807,041 | B92 |
| 23 | 93 | 0.090909084227 | **0.090909019067** | 65,160 | B94 |
| 23 | 94 | 0.090909090908 | **0.090909019067** | 71,841 | B94 |
| 23 | 95 | 0.090909090909 | **0.090909075091** | 15,818 | B96 |
| 23 | 96 | 0.090909090910 | **0.090909075091** | 15,819 | B96 |
| 23 | 97 | 0.090909090910 | **0.090909089501** | 1,409 | B98 |
| 23 | 98 | 0.090909090910 | **0.090909089501** | 1,409 | B98 |
| 23 | 99 | 0.090909090910 | **0.090909090602** | 308 | B100 |
| 23 | 100 | 0.090909090910 | **0.090909090602** | 308 | B100 |
| 23 | 101 | 0.090909090910 | **0.090909090901** | 9 | B102 |
| 23 | 102 | 0.090909090910 | **0.090909090901** | 9 | B102 |

### 1.3 Exact rational inner-product bounds

The following are the exact maximum normalized inner products of the algebraic-coordinate constructions, expressed as reduced rational numbers.

The fully rational unit-coordinate realizations are separately checked to have the same upward-rounded scores and to differ from these fractions by less than \(10^{-20}\).

| Certificate | Sizes \(N\) | Exact maximum cosine |
|---|---|---|
| A75 | 75 | `2047999661312225792441/24575999661312225792441` |
| A76 | 76 | `12499999580000056889/149999999580000056889` |
| A77 | 77 | `12799999820610356801685114601/153599999820610356801685114601` |
| A79 | 78, 79 | `8388607978323968225792441/100663295978323968225792441` |
| B87 | 87 | `499414761497/5499414761497` |
| B88 | 88 | `124930156073/1374930156073` |
| B90 | 89, 90 | `7812152685344533364591208593/85937152685344533364591208593` |
| B92 | 91, 92 | `30517274267366051391542513/335693055517366051391542513` |
| B94 | 93, 94 | `7812493208642288598053845073/85937493208642288598053845073` |
| B96 | 95, 96 | `78124985046790111798515158724113/859374985046790111798515158724113` |
| B98 | 97, 98 | `48828124168046981077548927282020273/537109374168046981077548927282020273` |
| B100 | 99, 100 | `1249999995354484234866815694660353/13749999995354484234866815694660353` |
| B102 | 101, 102 | `31249999996633250005984882937/343749999996633250005984882937` |

In particular, if \(C\) is the corresponding fraction in this table, the rational-coordinate construction satisfies the exact rational bound

\[
\boxed{
\max_{i<j}q_i\cdot q_j<C+\frac1{10^{20}}.
}
\]

The verifier evaluates the actual rational maximum as well.

### 1.4 Published baseline attribution

| Dimension and sizes | Published attribution |
|---|---|
| [22/75](https://spherical-codes.org/code/22/75) | Joseph Ryan Crawford, 2026 |
| [22/76](https://spherical-codes.org/code/22/76) | Antoine Jay, 2026 |
| [22/77](https://spherical-codes.org/code/22/77) | Henry Cohn, 2026 |
| [22/78](https://spherical-codes.org/code/22/78) | Joseph Ryan Crawford, 2026 |
| [22/79](https://spherical-codes.org/code/22/79) | Orthogonal extension of the 77-point code, Ericson and Zinoviev |
| [23/87](https://spherical-codes.org/code/23/87) | Henry Cohn, 2026 |
| [23/88](https://spherical-codes.org/code/23/88) | Antoine Jay, 2026 |
| [23/89](https://spherical-codes.org/code/23/89) through [23/93](https://spherical-codes.org/code/23/93) | Henry Cohn, 2026 |
| [23/94](https://spherical-codes.org/code/23/94) | Henry Cohn and Ilmari Vahteristo, 2026, degree-36 minimal polynomial |
| [23/95](https://spherical-codes.org/code/23/95) | Henry Cohn and Ilmari Vahteristo, 2026, degree-18 minimal polynomial |
| 23/96 through 23/101 | Inherited from the 102-point configuration |
| [23/102](https://spherical-codes.org/code/23/102) | Orthogonal extension of the 100-point code, Ericson and Zinoviev |

For the fifteen directly listed configurations, I independently downloaded the coordinate files, parsed decimal coordinates as exact fractions, and verified that their normalized maximum inner products occupy the reported twelve-place rounding intervals.

The previous bounds for \(23,96\) through \(23,101\) follow by deleting points from the published 102-point configuration.

### 1.5 Novelty classification

Following [Foundation-0’s LAWS_AND_GATES.md](https://github.com/Foundation-0/aletheia/blob/main/spec/LAWS_AND_GATES.md):

| Component | Classification |
|---|---|
| Binary Golay code and Witt design | N0 |
| Higman–Sims spherical configuration | N0 |
| Higher-dimensional lifting and point deletion | N0 |
| Symmetry breaking and hierarchical perturbation | N0 as a general mechanism |
| Exact parameters and 21 numerical improvements | Candidate N1, relative to the inspected table |
| Global optimality or new general optimality theorem | Unestablished |

The published \(22,79\) and \(23,102\) entries were already marked suboptimal. Their strict improvability was therefore known. The advance here is the quantified, explicitly verified improvement at the table’s published precision.

The inspected Crawford repository documents related finite-geometry constructions, ordered tangent motions, deletion, symmetry relaxation, and exact integer verification. Those methods constitute relevant prior art.

**Formal Law 4 standing remains N0 pending the complete cross-field full-text audit required for promotion.** The numerical comparisons are independently checkable regardless of that classification.

The oracle classifications are as follows.

| Evidence | Oracle classification |
|---|---|
| Search and parameter optimization | Sampled |
| Published table and downloaded coordinates | Reference replay |
| Algebraic construction inequalities | Exact |
| Rational unit-coordinate construction | Exact |
| Equality counts and corruption rejection | Exact |
| Global novelty | Unresolved |

No configurations were submitted externally. No claim of acceptance by Cohn or publication priority is made.

---

## 2. Mathematical theorem

### Theorem 1 — Explicit improved spherical codes

For every row \((d,N,C)\) in Section 1.2, with \(C\) the new certified bound, there exists a set

\[
X_{d,N}\subset S^{d-1}\cap\mathbb Q^d
\]

of exactly \(N\) distinct points satisfying

\[
\boxed{\max_{i<j}\langle x_i,x_j\rangle\le C.}
\]

There is also an explicit algebraic-coordinate realization whose maximum inner product is the rational number

\[
\boxed{
c_d(a)=\frac{s_d+e_d(a)}{1+e_d(a)}
}
\]

where

\[
s_{22}=\frac1{12},\qquad s_{23}=\frac1{11},
\]

and

\[
e_{22}(a)=86a^2-\frac43a,
\]

\[
e_{23}(a)=54a^2-\frac6{11}a.
\]

The rational-coordinate realizations have maximum inner products differing from these exact algebraic-construction scores by less than \(10^{-20}\).

The verifier below proves both statements by exhaustive integer and rational arithmetic.

### 2.1 Exact displacement parameters

| Certificate | Exact \(a\) |
|---|---:|
| A75 | \(1323/128000000000\) |
| A76 | \(21/10000000000\) |
| A77 | \(840889/960000000000000\) |
| A79 | \(1323/8192000000000\) |
| B87 | \(199/1000000\) |
| B88 | \(47/500000\) |
| B90 | \(926852787/125000000000000\) |
| B92 | \(12966723/7812500000000\) |
| B94 | \(18110547/125000000000000\) |
| B96 | \(398753523/12500000000000000\) |
| B98 | \(887416803/312500000000000000\) |
| B100 | \(30970107/50000000000000000\) |
| B102 | \(4489/250000000000000\) |

Substitution into \(c_d(a)\) reproduces every fraction in Section 1.3.

### 2.2 Selected exact scores

For \(d=23,\ N=88\),

\[
a=\frac{47}{500000},
\]

and

\[
\boxed{
c_{23}(a)=
\frac{124930156073}{1374930156073}
}
\]

giving

\[
c_{23}(a)=0.0908629107603681\ldots
\]

For \(d=23,\ N=87\),

\[
\boxed{
c_{23}(a)=
\frac{499414761497}{5499414761497}.
}
\]

For \(d=22,\ N=79\),

\[
\boxed{
c_{22}(a)=
\frac{8388607978323968225792441}
{100663295978323968225792441}.
}
\]

For \(d=23,\ N=102\),

\[
\boxed{
c_{23}(a)=
\frac{31249999996633250005984882937}
{343749999996633250005984882937}.
}
\]

These are exact maximum inner products of the algebraic realizations.

---

## 3. Complete construction

### 3.1 Construct the Witt design

Let

\[
g(X)=X^{11}+X^9+X^7+X^6+X^5+X+1
\in\mathbb F_2[X].
\]

Its binary representation is

```text
101011100011
```

Enumerate all six-element subsets \(B\subset\{0,\ldots,21\}\). Retain precisely those for which

\[
g(X)\mid 1+\sum_{k\in B}X^{k+1}.
\]

Order the retained blocks by increasing binary mask

\[
m(B)=\sum_{k\in B}2^k.
\]

This produces 77 blocks.

For each block define

\[
u_B=11\mathbf 1_B-3\mathbf 1\in\mathbb Z^{22}.
\]

Then

\[
\mathbf1^Tu_B=0,\qquad
\|u_B\|^2=528.
\]

Distinct blocks have intersection sizes zero or two. Consequently their normalized inner products are

\[
-\frac38,\quad \frac1{12}.
\]

Indeed, for blocks \(B,C\),

\[
u_B\cdot u_C=121|B\cap C|-198.
\]

The three possible raw inner products, including equality, are therefore

\[
528,\quad44,\quad-198.
\]

### 3.2 Base configurations

Use triples \((r,v,t)\), with \(v\in\mathbb Q^{22}\) and \(\sum v_i=0\).

For dimension 22, define

\[
\Phi_{22}(0,v,t)=v+t\mathbf1.
\]

Its exact bilinear form is

\[
B_{22}(x,y)=v\cdot w+22tt'.
\]

The base consists of the 77 vectors \((0,u_B,0)\).

For dimension 23, define

\[
\Phi_{23}(r,v,t)=
\left(\sqrt{22}r,\sqrt5v+11t\mathbf1\right).
\]

Its bilinear form is

\[
B_{23}(x,y)=22rr'+5v\cdot w+2662tt'.
\]

The 100-point base, indexed from zero, consists of

\[
V_0=(11,0,0),
\]

\[
V_{j+1}=(-4,\mathbf1-22e_j,0),
\qquad 0\le j<22,
\]

\[
V_{23+i}=(1,u_{B_i},0),
\qquad 0\le i<77.
\]

This realizes the Higman–Sims configuration. Every base vector has squared norm 2662, and the two normalized off-diagonal inner products are

\[
-\frac4{11},\quad\frac1{11}.
\]

The published base constructions can be consulted at [21/77](https://spherical-codes.org/code/21/77) and [22/100](https://spherical-codes.org/code/22/100).

### 3.3 Select and perturb pairs

The zero-based pair lists are

```text
d = 22
(0,3) (1,6) (9,19) (11,20) (13,65)
(14,33) (15,61) (16,37) (30,56) (31,60)

d = 23
(0,1) (24,29) (25,60) (26,73) (32,69)
(34,80) (36,88) (38,47) (54,64) (56,95) (58,79)
```

Write

\[
p_j=V_{a_j}+V_{b_j}
\]

and put

\[
P=\sum_jp_j.
\]

In dimension 23 take \(Z=P\).

In dimension 22 subtract the six base vectors whose ordinary raw dot product with \(P\) equals \(-1540\):

\[
Z=P-\sum_{V_i\cdot P=-1540}V_i.
\]

The points outside the pair list are displaced to

\[
V_i+aZ.
\]

For an active pair \(j\), both of its points are displaced to

\[
V_i+b_jQ_j+(-1)^jh_jE,
\]

where \(E\) is the additional axis represented by the final coordinate and

\[
Q_j=
\begin{cases}
p_{j+2},&j+2<\text{number of active pairs},\\
Z,&\text{otherwise}.
\end{cases}
\]

The exact values of \(a,h_j,b_j\), the active pairs, and the optional tilted poles are specified by `recipe()` and `build()` below. All decimal literals passed to `Fraction` are exact decimal rationals.

The construction uses progressively smaller heights, alternating signs, and corrections in the direction of subsequent pairs. The remaining points receive a common displacement that reduces their formerly tight inner products.

### 3.4 Explicit 79-point construction in dimension 22

The 79-point code uses all ten selected pairs.

Define

\[
(s_0,s_1,s_2,s_3,s_4)=
\left(
\frac43,\frac4{25},\frac1{50},\frac1{400},
\frac9{32000}
\right).
\]

For \(j=0,\ldots,9\), set

\[
h_j=s_{\lfloor j/2\rfloor}.
\]

The correction weights are

\[
(w_0,w_1,w_2,w_3,w_4)
=(130,135,135,127,-184).
\]

Define

\[
b_j=-\frac{w_{\lfloor j/2\rfloor}h_j^2}{24000}
\]

and

\[
a=\frac{49s_4^2}{24000}
=\frac{1323}{8192000000000}.
\]

For each of the 57 unpaired indices, use

\[
Y_i=u_i+aZ.
\]

For each of the twenty paired indices, with \(i\) belonging to pair \(j\), use

\[
Y_i=
u_i+b_jQ_j+(-1)^jh_j\mathbf1.
\]

The two additional raw pole vectors are

\[
Y_{77}=33\mathbf1-2p_0,
\]

\[
Y_{78}=-33\mathbf1-2p_1.
\]

Normalize each vector:

\[
x_i=\frac{Y_i}{\sqrt{Y_i\cdot Y_i}}.
\]

This gives

\[
57+20+2=79
\]

points in \(\mathbb R^{22}\).

Their exact maximum inner product is

\[
\boxed{
\frac{8388607978323968225792441}
{100663295978323968225792441}
}.
\]

The published exact baseline is \(1/12\). The certified improvement is approximately

\[
1.9738769\times10^{-10}.
\]

The 78-point result follows by removing the final pole.

### 3.5 Explicit Higman–Sims construction for 88 points

The 88-point configuration uses

\[
h=(0.33,0.33,0.0416,0.0416),
\]

\[
b=(-0.01572,-0.01572,0.00041,0.00041),
\]

\[
a=0.000094=\frac{47}{500000}.
\]

The four active pairs are

\[
(0,1),\ (24,29),\ (25,60),\ (26,73).
\]

All eleven pairs in the dimension-23 list contribute to \(Z\). The 78 indices outside that full list form the displaced core.

The two additional poles are

\[
-9p_0+25E,\qquad -9p_1-25E.
\]

The 78 unpaired points, eight paired points, and two poles give exactly 88 points.

Normalize each raw vector using \(\Phi_{23}\).

The exact score is

\[
\boxed{
\frac{124930156073}{1374930156073}.
}
\]

### 3.6 Explicit Higman–Sims construction for 102 points

All eleven pairs are active.

Use the rational height list

\[
s=
(0.32,\ 0.044,\ 0.0061,\ 0.00085,\
0.000118,\ 0.0000134).
\]

Repeat each entry twice and remove the last entry, yielding eleven heights \(h_j\).

Use the weights

\[
w=(150,150,154,154,154,154,154,154,142,0,-600).
\]

The correction coefficients are

\[
b_j=-\frac{w_jh_j^2}{1000}.
\]

The displacement of the unpaired core is

\[
a=\frac{s_5^2}{10}
=\frac{4489}{250000000000000}.
\]

The poles are

\[
-7p_0+20E,\qquad-7p_1-20E.
\]

The construction contains

\[
78+22+2=102
\]

points.

The exact maximum normalized inner product is

\[
\boxed{
\frac{31249999996633250005984882937}
{343749999996633250005984882937}
<\frac1{11}.
}
\]

The complete remaining parameter schedules are encoded in the verifier.

### 3.7 Verification of the algebraic realization

Let \(c=A/B>0\) be the claimed maximum cosine, with \(A,B\) positive integers.

For every raw vector \(X_i\), calculate

\[
n_i=B_d(X_i,X_i)>0.
\]

For every distinct pair put \(v_{ij}=B_d(X_i,X_j)\).

When \(v_{ij}\le0\), the required upper bound follows immediately. Otherwise the verifier checks

\[
\boxed{
B^2v_{ij}^2\le A^2n_in_j.
}
\]

The verifier also requires exactly 1,005 tight pairs for each dimension-22 construction and 1,650 tight pairs for each dimension-23 construction.

These equalities establish the claimed maximum cosine exactly.

### 3.8 Rational unit-vector realization

For each raw vector, construct an integer approximation \(y=(y_0,w)\) to its embedded coordinates using integer square roots and the scale \(10^{24}\).

Set

\[
r=\left\lfloor\sqrt{y\cdot y}\right\rfloor+|y_0|,
\qquad b=w\cdot w,
\]

and

\[
\epsilon=
\begin{cases}
1,&y_0\ge0,\\
-1,&y_0<0.
\end{cases}
\]

The rational vector is

\[
\boxed{
q(y)=\frac{(\epsilon(r^2-b),\,2rw)}{r^2+b}.
}
\]

The identity

\[
(r^2-b)^2+4r^2b=(r^2+b)^2
\]

proves exact unit norm.

The verifier independently checks all realized norms and recomputes the maximum pairwise inner product as a `Fraction`. Thus the rationalization needs no floating-point error assumption.

This completes the finite construction proof, subject to the exhaustive checks below.

---

## 4. Complete standalone verifier — `verify_cloud_u5.py`

The following is the complete source used for the successful verification runs.

It requires Python 3.10 or newer, uses only the standard library, contains no bare assertions, and requires no downloads.

The search used compiled GCC `-O3 -march=native` numerical kernels, numerical optimization, and finite-geometry exploration. The verifier reconstructs the points from binary polynomial divisibility and explicit coordinates. It imports no search implementation.

```python
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import isqrt, lcm

T = 10**12
OLD = {
    22: [83333321211, 83333330851, 83333333330, 83333333333, 83333333334],
    23: [90831494318, 90895083541, 90905600462, 90908501782, 90908933437,
         90909075073, 90909084227, 90909090908, 90909090909] + [90909090910]*7
}
IDS = {
    22: [0,3,1,6,9,19,11,20,13,65,14,33,15,61,16,37,30,56,31,60],
    23: [0,1,24,29,25,60,26,73,32,69,34,80,36,88,38,47,54,64,56,95,58,79]
}

def need(ok):
    if not ok:
        raise ValueError("certificate rejected")

def blocks():
    out = []
    for ix in combinations(range(22), 6):
        b = sum(1 << k for k in ix)
        w = 2*b + 1
        while w.bit_length() >= 12:
            w ^= 0b101011100011 << (w.bit_length()-12)
        if not w:
            out.append(b)
    need(len(out) == 77)
    return sorted(out)

def base(d, B):
    U = [tuple(11*((b >> k) & 1)-3 for k in range(22)) for b in B]
    if d == 22:
        return [(0,) + v for v in U]
    V = [(11,) + (0,)*22]
    V += [(-4,) + tuple(1-22*(i == k) for k in range(22)) for i in range(22)]
    return V + [(1,) + v for v in U]

def nums(s):
    return list(map(F, s.split()))

def recipe(m):
    if m == 76:
        h = nums("3.42 4/3 .38 .16 .047 .02 .00585 .00238 .0005")
        w = [121,130,135,135,135,130,113]
        b = [-w[i]*h[i]**2/24000 for i in range(7)]
        return h, b + nums("1e-9 9.7e-9"), F("2.1e-9"), [1]
    if m == 87:
        return nums(".33 .72 .03455 .09165"), nums("-.01452 -.0725 .001114 .000445"), F(".000199"), [0]
    if m == 88:
        return nums(".33 .33 .0416 .0416"), nums("-.01572 -.01572 .00041 .00041"), F(".000094"), [0,1]
    if m == 102:
        s = nums(".32 .044 .0061 .00085 .000118 .0000134")
        h = [v for v in s for _ in range(2)][:-1]
        w = [150]*2 + [154]*6 + [142,0,-600]
        return h, [-w[i]*v*v/1000 for i,v in enumerate(h)], s[-1]**2/10, [0,1]
    if m < 80:
        s = nums({75: "4/3 .16 .02 .00225", 77: "3.42 .38 .047 .00585 .000655",
                  79: "4/3 .16 .02 .0025 .00028125"}[m])
        poles = [] if m == 77 else [0,1]
        w = [130 if poles else 121] + [135]*(len(s)-3) + [127,-184]
        den, k = 24000, 49
    else:
        poles = [0,1] if m % 4 == 0 else []
        t = (m-78-len(poles))//4
        s = nums(".32 .044 .0061 .00085" if poles else ".71 .093 .013 .00182")[:t-1]
        s.append(s[-1]*F(".126"))
        w = [150 if poles else 143] + [154]*(t-3)
        w += [144 if poles else 146, -235]
        den, k = 1000, 54
    return ([v for v in s for _ in range(2)],
            [-v*v*j/den for v,j in zip(s,w,strict=True) for _ in range(2)],
            k*s[-1]**2/den, poles)

def dot(x, y):
    return sum(i*j for i,j in zip(x,y,strict=True))

def add(x, y, k=1):
    return tuple(a+k*b for a,b in zip(x,y,strict=True))

def clear(x):
    f = lcm(*(v.denominator for v in x))
    return tuple(int(v*f) for v in x)

def build(d, n, B):
    V, ids = base(d,B), IDS[d]
    p = [add(V[i],V[j]) for i,j in zip(ids[::2],ids[1::2],strict=True)]
    z = tuple(map(sum,zip(*p)))
    if d == 22:
        low = [v for v in V if dot(v,z) == -1540]
        need(len(low) == 6)
        for v in low:
            z = add(z,v,-1)
    m = n+1 if n == 78 or (d == 23 and n > 87 and n%2) else n
    h,b,a,poles = recipe(m)
    out = [clear(add(v,z,a)+(0,)) for i,v in enumerate(V) if i not in ids]
    for j,r in enumerate(h):
        q = p[j+2] if j+2 < len(h) else z
        for i in ids[2*j:2*j+2]:
            out.append(clear(add(V[i],q,b[j])+((-1)**j*r,)))
    for j in poles:
        k,t = (-2,33) if d == 22 else ((-9,25) if m in (87,88) else (-7,20))
        out.append(tuple(k*i for i in p[j]) + (t*(-1)**j,))
    need(len(out) == m)
    e = 86*a*a-4*a/3 if d == 22 else 54*a*a-6*a/11
    return out[:n], (F(1,34-d)+e)/(1+e)

def inner(d, x, y):
    v = dot(x[1:-1],y[1:-1])
    t = x[-1]*y[-1]
    return v+22*t if d == 22 else 22*x[0]*y[0]+5*v+2662*t

def check(d, n, X, c):
    need(d in (22,23) and len(X) == n and type(c) is F and 0 < c < 1)
    norm = []
    for x in X:
        need(len(x) == 24 and all(type(i) is int for i in x))
        need(sum(x[1:-1]) == 0 and (d == 23 or x[0] == 0))
        norm.append(inner(d,x,x))
        need(norm[-1] > 0)
    tight = 0
    for i,j in combinations(range(n),2):
        v = inner(d,X[i],X[j])
        if v > 0:
            L = (v*c.denominator)**2
            R = c.numerator**2*norm[i]*norm[j]
            need(L <= R)
            tight += L == R
    need(tight == (1005 if d == 22 else 1650))

def rational(d, x):
    q = 10**24
    if d == 22:
        y = [q*(i+x[-1]) for i in x[1:-1]]
    else:
        y = [x[0]*isqrt(22*q*q)]
        y += [i*isqrt(5*q*q)+11*q*x[-1] for i in x[1:-1]]
    r = isqrt(dot(y,y))+abs(y[0])
    w = y[1:]
    b = dot(w,w)
    sign = 1 if y[0] >= 0 else -1
    return (sign*(r*r-b),) + tuple(2*r*i for i in w), r*r+b

def qmax(d, n, points):
    need(len(points) == n)
    for v,r in points:
        need(len(v) == d and type(r) is int and r > 0)
        need(all(type(i) is int for i in v) and dot(v,v) == r*r)
    return max(F(dot(x,y),r*s) for (x,r),(y,s) in combinations(points,2))

def ceiling(c):
    return -((-T*c.numerator)//c.denominator)

def must_fail(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise RuntimeError("accepted corruption")

def main():
    B = blocks()
    digest = sha256()
    count = 0
    for d,start in [(22,75),(23,87)]:
        for n,old in enumerate(OLD[d],start):
            X,c = build(d,n,B)
            check(d,n,X,c)
            Y = [rational(d,x) for x in X]
            v = qmax(d,n,Y)
            need(abs(v-c) < F(1,10**20))
            need(ceiling(v) == ceiling(c) < old)
            digest.update((str((d,n,old,X,Y))+"\n").encode("ascii"))
            print(d,n,old,ceiling(c))
            count += n*(n-1)//2
    need(count == 85491)
    print("pairs per version",count)
    need(digest.hexdigest() == "2287a5b1b6a64fca4c3c33e0b7e88b0a8a95d8b133f9f19c84a290fe349ddb5b")
    print("data",digest.hexdigest())
    for bad in [X[:-1], [X[1]]+X[1:], [(0,)*24]+X[1:],
                [X[0][1:]]+X[1:], [X[0][:1]+(1,)*22+(0,)]+X[1:],
                X[:-1]+[X[-1][:-1]+(-X[-1][-1],)]]:
        must_fail(check,d,n,bad,c)
    for bad in [-c,c-F(1,T),c+F(1,T)]:
        must_fail(check,d,n,X,bad)
    must_fail(qmax,d,n,[(Y[0][0],Y[0][1]+1)]+Y[1:])
    print("PASS 21 cases, 10 corruptions rejected")

if __name__ == "__main__":
    main()
```

The verifier constitutes a compressed coordinate certificate. Every coordinate is deterministically reconstructible from the source.

---

## 5. Execution evidence

### 5.1 Environment

| Item | Observed value |
|---|---|
| Python | 3.12.14 |
| GCC | 14.2.0 |
| Search compilation | `-O3 -march=native` |
| Exact verifier | Standard library only |
| Source length | 6,568 bytes |
| AST `Assert` nodes | 0 |

The workspace was read-only. The numerical kernels were compiled in memory, and the verifier was executed from standard input using the exact source above. No persistent workspace file or repository commit was created.

The verifier was subsequently reconstructed and replayed. Its source hash, generated data hash, and all three stdout hashes matched the original execution.

### 5.2 R4 isolated-mode results

| Invocation actually executed | Exit code | Stdout bytes | Stderr |
|---|---:|---:|---|
| `python3 -I -B -` | 0 | 766 | Empty |
| `python3 -I -O -B -` | 0 | 766 | Empty |
| `python3 -I -B -W error -` | 0 | 766 | Empty |

The equivalent file-based replay commands are

```bash
python3 -I -B verify_cloud_u5.py
python3 -I -O -B verify_cloud_u5.py
python3 -I -B -W error verify_cloud_u5.py
```

### 5.3 Verbatim stdout

All three executions produced the following byte-identical stdout. The four integer columns represent dimension, cardinality, previous upward-rounded cosine multiplied by \(10^{12}\), and new upward-rounded cosine multiplied by \(10^{12}\).

```text
22 75 83333321211 83333320701
22 76 83333330851 83333330767
22 77 83333333330 83333332263
22 78 83333333333 83333333136
22 79 83333333334 83333333136
23 87 90831494318 90812346978
23 88 90895083541 90862910761
23 89 90905600462 90905416822
23 90 90908501782 90905416822
23 91 90908933437 90908268032
23 92 90909075073 90908268032
23 93 90909084227 90909019067
23 94 90909090908 90909019067
23 95 90909090909 90909075091
23 96 90909090910 90909075091
23 97 90909090910 90909089501
23 98 90909090910 90909089501
23 99 90909090910 90909090602
23 100 90909090910 90909090602
23 101 90909090910 90909090901
23 102 90909090910 90909090901
pairs per version 85491
data 2287a5b1b6a64fca4c3c33e0b7e88b0a8a95d8b133f9f19c84a290fe349ddb5b
PASS 21 cases, 10 corruptions rejected
```

### 5.4 SHA-256

Source hash for `verify_cloud_u5.py`, including the final LF newline.

```text
b33557c6aaaf654b1f6edac419e55d9c1bdedc83f75a4b23def34d9b179e268b
```

All three stdout hashes.

```text
-I -B
9cde147e49a4fb600687770b083d668369befd4ebf8dfd8ef21c48b8e7a4dea5

-I -O -B
9cde147e49a4fb600687770b083d668369befd4ebf8dfd8ef21c48b8e7a4dea5

-I -B -W error
9cde147e49a4fb600687770b083d668369befd4ebf8dfd8ef21c48b8e7a4dea5
```

Canonical generated certificate data hash.

```text
2287a5b1b6a64fca4c3c33e0b7e88b0a8a95d8b133f9f19c84a290fe349ddb5b
```

Final inspected `/plain` table snapshot hash.

```text
feb80c70814ea68e5d8f85e660dea5a4fa6f1939668b87f493b26bead3bd437d
```

Aggregate hash of the fifteen published coordinate-file SHA-256 hex strings concatenated in table order, without separators.

```text
21fde7d2d677129b76de5b170ca36403bb013065fbf2ccbb715962e7ed2916ea
```

The live table changes over time. The verifier intentionally embeds the exact baseline values used for this comparison, allowing offline replay.

### 5.5 Adversarial corruption tests

The verifier tests the following corruptions against the final 102-point construction.

| Mutation | Result |
|---|---|
| Remove a point | Rejected |
| Duplicate a point | Rejected |
| Replace a point with zero | Rejected |
| Remove a coordinate | Rejected |
| Violate the zero-sum representation | Rejected |
| Reverse a pole’s axial sign | Rejected |
| Negate the claimed cosine | Rejected |
| Tighten the claimed cosine falsely | Rejected |
| Loosen the claimed exact cosine | Rejected |
| Corrupt a rational denominator | Rejected |

The loosened exact cosine is rejected because it destroys the required equality count.

### 5.6 Published-coordinate verification receipts

The published coordinate files were obtained from

```text
https://spherical-codes.org/coordinates/{dimension}/{cardinality}
```

Their decimal coordinates were converted directly to exact fractions without binary floating-point conversion. For a reported value \(C\), the normalized maximum squared inner product \(M^2\) was checked against

\[
(C-10^{-12})^2<M^2\le C^2.
\]

All fifteen checks passed.

| \(d\) | \(N\) | Maximizing pair, zero-based | Interval check |
|---:|---:|---:|---|
| 22 | 75 | (3,53) | PASS |
| 22 | 76 | (3,41) | PASS |
| 22 | 77 | (9,14) | PASS |
| 22 | 78 | (30,36) | PASS |
| 22 | 79 | (2,31) | PASS |
| 23 | 87 | (24,61) | PASS |
| 23 | 88 | (13,71) | PASS |
| 23 | 89 | (3,41) | PASS |
| 23 | 90 | (2,15) | PASS |
| 23 | 91 | (35,46) | PASS |
| 23 | 92 | (33,40) | PASS |
| 23 | 93 | (10,12) | PASS |
| 23 | 94 | (17,47) | PASS |
| 23 | 95 | (16,49) | PASS |
| 23 | 102 | (31,32) | PASS |

Individual published-coordinate SHA-256 receipts follow.

```text
22 75  10d7acb37fb88ebeadbde6db74ac691a990e99e88ecce6cb62c89ae00b0a8b1d
22 76  5d77cb089271252e149304226017d46a09714196dc36a0c77a045638283dfe5f
22 77  5170b7a39f0a05e9d9ed663d56beb446de8ed89deb309eef2640889ce7a743c3
22 78  b5530a7531d156bdd724d6c0c9689daa7393acdae1279411530ebc7c67e7a0f3
22 79  33efc8caeef8f1aef40a143b5ee2b31ae71665caa3adbb3310dcf3c7449b3f72
23 87  ffa63679f4fa953784c76e8d57f702ed30a51a3f4f8cc0c48da61444fc4fe767
23 88  d87f39f941f4da68667645b130320b62098e581da9a478b9a9b8546a5349bbca
23 89  4e1f36b573b5ef754dd07025da6d8a035b0a21641465f30cd404a42ef2137616
23 90  1d71aea59686e7964eee275afe474e8feeba181575466e257c07876ef86e27ec
23 91  caf77062efdbb8c7101992659003a0c04a8fe3ce84ab735977ca6ca0c23fbbd8
23 92  247c125ac70b52590c4bdbe7b6cc5497a9d561bc2f4ae6a18027d4511ae0fe59
23 93  36273461f30a9c974125e6f23a3e5a7ebb45e9b904806596048806664b7e2c43
23 94  9a0c543007feec1aca43dafc05533e5e51276bda962eb21bd2875759cfd797e2
23 95  46d860f6d5cfa1f42e23aef13d9438794e5ffb741caea3e9f5fc764394611dd0
23 102 e244b0108ee60256cbdcd8646cf00d4a298d59f88563df9d36e5ea8ee41f7d5a
```

---

## 6. Direct coding and quantization impact

### 6.1 Exact separation gain

For unit vectors,

\[
\|x-y\|^2=2-2\langle x,y\rangle.
\]

Consequently the exact minimum squared chordal distance of the algebraic 88-point code is

\[
\begin{aligned}
D_{\min}^2
&=2\left(1-\frac{124930156073}{1374930156073}\right)\\
&=\boxed{\frac{2500000000000}{1374930156073}}.
\end{aligned}
\]

Its minimum angular separation is approximately

\[
\boxed{84.7867483534^\circ}.
\]

Using the lower endpoint of the published configuration’s twelve-digit rounding interval gives the following rigorous lower bound on the squared-distance improvement over that configuration:

\[
\Delta D_{\min}^2>
\frac{2211766246028666921}
{34373253901825000000000}.
\]

Numerically,

\[
\Delta D_{\min}^2>0.0000643455592637.
\]

The multiplicative minimum-squared-distance gain exceeds

\[
\boxed{
\frac{62500000000000000000000}
{62497788233753971333079}
}
\]

or approximately \(1.0000353895\).

### 6.2 Certified nearest-neighbor robustness

For a nearest-neighbor decoder transmitting a codeword \(x_i\), any additive perturbation satisfying

\[
\|\eta\|_2<\frac{D_{\min}}2
\]

is decoded correctly.

For the 88-point algebraic configuration this gives the exact sufficient condition

\[
\boxed{
\|\eta\|_2^2<
\frac{625000000000}{1374930156073}.
}
\]

This is a deterministic separation guarantee.

### 6.3 Quantization scope

The certified configurations contain between 75 and 102 centroids. They fit into seven-bit fixed-width indices and can be used in experimental spherical vector quantizers with block dimensions 22 or 23.

For arbitrary source vectors \(x\) normalized to unit norm, nearest-centroid distortion is

\[
D(x)=2\left(1-\max_i\langle x,c_i\rangle\right).
\]

The present certificates establish pairwise separation. Expected distortion, covering radius, and LLM perplexity require separate evaluation.

**No improved four-bit or five-bit \(S^7\) or \(S^{15}\) quantizer is claimed.** The search investigated those neighboring parameter regimes without obtaining a certified record there.

---

## 7. Ready-to-integrate `quotient-lp-bounds` module specification

Recommended additive repository layout:

```text
studies/cloud_u5/
    README.md
    verify_cloud_u5.py
    export_codebook.py
    check.sh
    SHA256SUMS
    tests/
        test_cloud_u5.py
```

The proposed integration leaves the root certificate manifest and existing studies untouched.

### 7.1 Public Python interface

| Function | Contract |
|---|---|
| `blocks()` | Reconstruct the ordered 77-block design |
| `build(d,n,B)` | Return integer raw coordinates and exact algebraic-construction cosine |
| `check(d,n,X,c)` | Verify dimension, nonzero norms, all inequalities and exact tight counts |
| `rational(d,x)` | Return an integer numerator vector and positive common denominator |
| `qmax(d,n,Y)` | Verify rational unit norms and compute exact maximum cosine |
| `ceiling(c)` | Return the upward-rounded twelve-digit score as an integer |

### 7.2 Codebook exporter

Save the following alongside the verifier as `export_codebook.py`.

```python
import argparse
import json
from fractions import Fraction

from verify_cloud_u5 import blocks, build, check, rational, qmax

def export(d, n):
    supported = (
        (d == 22 and 75 <= n <= 79)
        or (d == 23 and 87 <= n <= 102)
    )
    if not supported:
        raise ValueError("unsupported codebook")

    raw, algebraic_cosine = build(d, n, blocks())
    check(d, n, raw, algebraic_cosine)

    points = [rational(d, x) for x in raw]
    cosine = qmax(d, n, points)

    return {
        "schema": "cloud_u5.spherical_code.v1",
        "dimension": d,
        "cardinality": n,
        "index_bits": (n - 1).bit_length(),
        "coordinate_encoding": "integer_vector_over_denominator",
        "maximum_cosine": str(cosine),
        "minimum_squared_distance": str(2 * (1 - cosine)),
        "decoding_radius_squared": str((1 - cosine) / 2),
        "points": [
            {
                "numerators": [str(z) for z in v],
                "denominator": str(r),
            }
            for v, r in points
        ],
    }

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("dimension", type=int)
    parser.add_argument("cardinality", type=int)
    args = parser.parse_args()
    result = export(args.dimension, args.cardinality)
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
```

Example export command:

```bash
python3 -B export_codebook.py 23 88 > codebook_23_88.json
```

The JSON schema stores every coordinate exactly. Conversion to FP32, FP16, or another inference format should be followed by a fresh separation check because rounding changes the geometry.

The exporter is a proposed integration helper. The executed R4 evidence applies to the standalone verifier above.

### 7.3 CI replay

```bash
#!/usr/bin/env bash
set -euo pipefail

expected=9cde147e49a4fb600687770b083d668369befd4ebf8dfd8ef21c48b8e7a4dea5

verify_mode() {
    actual="$(
        python3 "$@" verify_cloud_u5.py |
        sha256sum |
        cut -d ' ' -f 1
    )"
    test "$actual" = "$expected"
    printf 'PASS %s %s\n' "$*" "$actual"
}

verify_mode -I -B
verify_mode -I -O -B
verify_mode -I -B -W error
```

The upstream repository was inspected at main commit `0b490a456caf0bb81157b758ef9528699796d906`. PR #31 was inspected at head `76243ac26a09ca48a62c75fc2b93074dfbed1298`.

I found no existing SphereMap or SiliQuant implementation on that inspected main branch. The module specification therefore provides an independent, exact codebook interface suitable for subsequent integration.

---

## 8. Final research verdict

| Objective | Outcome |
|---|---|
| At least one improved published spherical-code bound | **Achieved** |
| Improved dimension–cardinality entries | **21** |
| Exact mathematical construction | **Achieved** |
| Pure-rational unit-coordinate realization | **Achieved** |
| Exhaustive independent exact verification | **Achieved** |
| Isolated-mode parity | **3/3 PASS** |
| Adversarial rejection | **10/10 PASS** |
| Independent arithmetic recheck of all 13 exact scores | **PASS** |
| Live baseline snapshot recheck | **PASS** |
| Improved kissing number | Unestablished |
| Improved packing density | Unestablished |
| Global optimality | Unestablished |
| Four-bit or five-bit model-quantization advantage | Unestablished |
| External table acceptance | Not submitted |
| Lean formalization | Not performed |
| Formal N1 novelty clearance | Pending prior-art audit |

**The principal deliverable is an exact, reproducible family of spherical codes improving 21 entries of the inspected public table.** The complete certificate is contained in this response and can be reconstructed and verified offline using Python’s standard library.