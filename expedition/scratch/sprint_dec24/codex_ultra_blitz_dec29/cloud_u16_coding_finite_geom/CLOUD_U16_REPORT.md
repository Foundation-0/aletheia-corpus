# CLOUD-U16 — Exact research report

**Seven candidate improvements to upper bounds for ternary linear codes survived the mathematical verification and prior-art audit.**

All seven use explicit integer Farkas certificates strengthened by constraints on Hamming weights modulo three.

| Requirement | Result |
|---|---|
| Candidate improvements | **7** |
| Previously known auxiliary bound | 1 |
| Exact dual inequalities verified | 646 |
| Ordinary Delsarte LP inequalities independently verified | 1,581 |
| R4 execution | **3/3 PASS** |
| Negative corruption tests | **25/25 rejected** |
| Lean certificate compilation | **PASS on Lean 4.33.0** |
| Lean 4.37.1 compilation | Unverified — requested compiler unavailable |
| `sorry` / custom axioms | **0 / 0** |

The workspace is read-only, so the complete runnable sources are included verbatim below.

## 1. Candidate records

Write \(d_3(n,k)\) for the largest minimum distance of a ternary linear code of length \(n\) and dimension \(k\).

### N1 — NEW_EXPLICIT_BOUND candidates

| Parameters | Grassl | MinT | Certified upper bound | Improvement |
|---|---:|---:|---:|---:|
| \([192,8]_3\) | [120–124](https://www.codetables.de/BKLC/BKLC.php?q=3&n=192&k=8) | [120–124](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=192&n=8&d=&t=) | **123** | −1 |
| \([193,8]_3\) | [120–125](https://www.codetables.de/BKLC/BKLC.php?q=3&n=193&k=8) | [120–125](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=193&n=8&d=&t=) | **124** | −1 |
| \([232,8]_3\) | [147–151](https://www.codetables.de/BKLC/BKLC.php?q=3&n=232&k=8) | [147–151](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=232&n=8&d=&t=) | **150** | −1 |
| \([233,8]_3\) | [147–152](https://www.codetables.de/BKLC/BKLC.php?q=3&n=233&k=8) | [147–152](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=233&n=8&d=&t=) | **151** | −1 |
| \([241,8]_3\) | [154–157](https://www.codetables.de/BKLC/BKLC.php?q=3&n=241&k=8) | [153–157](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=241&n=8&d=&t=) | **156** | −1 |
| \([242,8]_3\) | [155–158](https://www.codetables.de/BKLC/BKLC.php?q=3&n=242&k=8) | [153–158](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=242&n=8&d=&t=) | **157** | −1 |
| \([241,9]_3\) | [153–155](https://www.codetables.de/BKLC/BKLC.php?q=3&n=241&k=9) | [153–156](http://mint.sbg.ac.at/query.php?i=c&de=1&b=3&s=241&n=9&d=&t=) | **154** | −1 |

These are genuine mathematical upper-bound deductions. The **N1 designation is provisional with respect to publication priority**. I found no earlier matching result in the audited sources. An unpublished result or an unindexed recent publication remains possible.

None of the seven closes its entire lower–upper gap.

### N0 — MATCHES_RECORD

The auxiliary result

\[
d_3(242,9)\le155
\]

is already present in VerifyHash's December 2026 release, root certificate 223, [DOI 10.5281/zenodo.25441638](https://doi.org/10.5281/zenodo.25441638).

It is reproduced independently below because the proof for \(d_3(241,9)\) uses it.

---

## 2. Prior-art audit

The audit was conducted against the sources available on December 29, 2026, according to the cloud environment.

### Coding-theory sources

| Source | Audit finding |
|---|---|
| [Grassl's code tables](https://www.codetables.de/) | All seven target entries retain the upper bounds shown above. |
| [MinT](http://mint.sbg.ac.at/) | All seven proposed upper bounds improve its corresponding entries. |
| [Feulner's ternary tables](https://www.algorithm.uni-bayreuth.de/en/research/Coding_Theory/Bounds/q3.html) | Coverage ends at length 133. |
| [Maruta's Griesmer tables](https://mars39.lomo.jp/opu/griesmer.htm) | No matching exclusion located. |
| [VerifyHash release 447](https://doi.org/10.5281/zenodo.25441085) | No relevant ternary root of dimension at most nine. |
| [VerifyHash release 449](https://doi.org/10.5281/zenodo.25441638) | Ten relevant ternary roots of dimension at most nine, including the acknowledged auxiliary result. |
| [VerifyHash release 452](https://doi.org/10.5281/zenodo.25442280) | No relevant ternary root of dimension at most nine. |
| [VerifyHash MinT release 454](https://doi.org/10.5281/zenodo.25442377) | No relevant ternary root of dimension at most nine. |
| [RoaminS's 10,770 updates](https://github.com/RoaminS/bklc-grassl-bounds-lean4/blob/main/deliverable/bklc_updates_v1.csv) | No ternary entry of dimension at most nine. |

The exact relevant VerifyHash roots from release 449 were checked directly in its [machine-readable certificate database](https://raw.githubusercontent.com/verifyhash/coding-theory-records/main/releases/449-codetables-bklc-delsarte-lp-gf2-gf3-gf4-20261220-r367/roots.json).

Relevant earlier mathematical work includes:

- Yuri Yoshida and Tatsuya Maruta, [*Ternary Linear Codes and Quadrics*](https://doi.org/10.37236/98), Electronic Journal of Combinatorics 16, R9, 2009. This establishes important precedent for analyzing ternary weight residue classes through quadratic geometry.
- T. Aaron Gulliver and Patric R. J. Östergård, [*Improved Bounds for Ternary Linear Codes of Dimension 8 Using Tabu Search*](https://doi.org/10.1023/A:1026513628412).
- Hao Chen and Conghui Xie, [*A New Upper Bound for Linear Codes and Vanishing Partial Weight Distributions*](https://doi.org/10.1109/TIT.2024.3449899), 2024.
- Liren Lin et al., [*New Bounds for Linear Codes with Applications*](https://arxiv.org/abs/2509.03337), 2025.

I also searched arXiv, Crossref, DataCite and public GitHub repositories for applicable recent results. Direct Zenodo access was restricted for some queries. This is one reason to retain the candidate designation.

### Discarded novelty claims

Several initially promising results were independently derived and subsequently found in prior work.

| Candidate | Finding | Classification |
|---|---|---|
| \(A(25,10,7)\le31\) | [Krenzke's upper-bound database](https://github.com/ekrenzke/constant-weight-codes/blob/main/upper-bounds.tsv) | N0 |
| \(A(26,10,8)\le100\) | Same source | N0 |
| \(d_5(123,7)=93\) | [MinT LP certificate](http://mint.sbg.ac.at/i.php?i=c&id=60887) | N0 |
| \(d_4(254,7)=186\) | VerifyHash release 449, root 337 | N0 |
| \(d_4(255,7)=187\) | Same root by puncturing | N0 |
| \(z(20,31;2,2)=123\) | [Genesis Rhyoni](https://doi.org/10.5281/zenodo.25736295) | N0 |
| \(z(20,30;2,2)=121\) | Likely included in the [updated 1,139-entry coverage](https://doi.org/10.5281/zenodo.25739109) | Priority withheld |

The surviving research effort therefore concentrates on the ternary linear-code bounds.

---

## 3. Mathematical proof

### 3.1. The first three MacWilliams inequalities

Let \(C\) be a ternary linear code with parameters \([n,k,\ge d]_3\), and let

\[
M=3^k,\qquad
A_x=\#\{c\in C:\operatorname{wt}(c)=x\}.
\]

Then \(A_0=1\), \(A_x=0\) for \(0<x<d\), and

\[
\sum_{x=d}^n A_x=M-1.
\]

Define the ternary Krawtchouk polynomials by

\[
K_j(x)=
\sum_{i=0}^j(-1)^i2^{j-i}
\binom{x}{i}\binom{n-x}{j-i}.
\]

The MacWilliams identities imply

\[
\sum_{x=0}^n A_xK_j(x)\ge0.
\]

For an elementary justification, the character sum over \(C\) of a linear character is either zero or \(M\). Summing over all characters indexed by vectors of weight \(j\) gives precisely the left-hand side.

Use the integer-scaled basis

\[
\begin{aligned}
T(x)&=2n-3x=K_1(x),\\
H(x)&=T(x)(T(x)-1)-2n=2K_2(x),\\
J(x)&=(T(x)-2)H(x)-4(n-1)T(x)=6K_3(x).
\end{aligned}
\]

All three corresponding moments are nonnegative.

The supplied Python verifier independently checks each polynomial identity against the binomial definition.

### 3.2. The additional ternary constraints

Define

\[
Q(c)=c\cdot c=\sum_i c_i^2\pmod3.
\]

Over \(\mathbb F_3\), each nonzero element squares to one. Consequently,

\[
Q(c)\equiv\operatorname{wt}(c)\pmod3.
\]

For \(r=d\bmod3\), let

\[
N_r=\sum_{\substack{x\ge d\\x\equiv r\pmod3}}A_x,
\qquad
N_*=\sum_{\substack{x\ge d\\x\not\equiv0\pmod3}}A_x.
\]

#### Lemma 1. The line bound

If \(r\ne0\), then

\[
\boxed{N_r\le\frac{2M}{3}}.
\]

**Proof.** If no codeword has norm \(r\), the statement is immediate.

Otherwise choose \(v\in C\) with \(Q(v)=r\). Partition \(C\) into cosets of \(\langle v\rangle\).

On every coset,

\[
Q(x+tv)=Q(x)+2t(x\cdot v)+rt^2.
\]

The equation \(Q(x+tv)=r\) is a nonconstant quadratic equation in \(t\in\mathbb F_3\), with at most two solutions.

There are \(M/3\) cosets. ∎

This lemma supplies the extra inequality used to exclude the three parameter sets

\[
[193,8,125]_3,\quad
[233,8,152]_3,\quad
[242,8,158]_3.
\]

#### Lemma 2. The three-dimensional bound

Suppose \(r\ne0\) and there is no ternary linear code with parameters

\[
[n+1,k,\ge d+1]_3.
\]

Then any hypothetical \([n,k,\ge d]_3\) code satisfies

\[
\boxed{N_r\le\frac{4M}{9}},
\qquad
\boxed{N_*\le\frac{7M}{9}}.
\]

**Proof.** Appending any linear functional \(\ell:C\to\mathbb F_3\) gives a length-\(n+1\) code of dimension \(k\).

The assumed nonexistence forces every such functional to vanish on some weight-\(d\) codeword. Otherwise the extended code would have distance at least \(d+1\).

Choose a weight-\(d\) word \(v\). Applying the preceding observation to \(\ell(x)=x\cdot v\) produces a weight-\(d\) word \(w\) with

\[
v\cdot w=0,\qquad Q(v)=Q(w)=r.
\]

Because \(r\ne0\), these are independent.

Next apply the observation to \(\ell(x)=x\cdot(v+w)\), obtaining a weight-\(d\) word \(u\) such that

\[
u\cdot v=\alpha,\qquad u\cdot w=-\alpha.
\]

Set

\[
z=u-r\alpha(v-w).
\]

Since \(r^{-1}=r\) in \(\mathbb F_3^\times\),

\[
z\cdot v=z\cdot w=0,
\qquad
Q(z)=r-2r\alpha^2.
\]

This last expression is either \(r\) or \(-r\), hence nonzero.

Thus \(v,w,z\) form an orthogonal basis of a nondegenerate three-dimensional subspace \(U\).

Every coset of \(U\) admits a representative perpendicular to \(U\). The norms of its 27 elements consequently have the form

\[
s+r(i^2+j^2)+bh^2,\qquad i,j,h\in\mathbb F_3,
\]

where \(b\in\{r,-r\}\).

The three residue counts are a permutation of

\[
(6,9,12).
\]

Indeed, direct enumeration gives these counts for both possible signs of \(b\) and every translation \(s\).

Therefore at most 12 of the 27 elements have residue \(r\), and at most 21 have nonzero residue.

Summing over \(M/27\) cosets proves the two inequalities. ∎

The Python verifier additionally checks the unorthogonalized quadratic forms, including every possible linear term.

### 3.3. Dependency order

The stronger lemma uses the following independently certified exclusions.

| Target exclusion | Required longer-code exclusion |
|---|---|
| \([192,8,124]_3\) | \([193,8,125]_3\) |
| \([232,8,151]_3\) | \([233,8,152]_3\) |
| \([241,8,157]_3\) | \([242,8,158]_3\) |
| \([241,9,155]_3\) | \([242,9,156]_3\) |

There is no circular dependency.

---

## 4. Explicit Farkas certificates

Represent the hypothetical weight distribution by nonnegative variables \(A_d,\ldots,A_n\).

Let \(B,D\) be the established upper bounds on \(N_r,N_*\), respectively.

The system \(AX\le c\) has columns

\[
A_x=
\begin{pmatrix}
-1\\
-T(x)\\
-H(x)\\
-J(x)\\
\mathbf1_{x\equiv d\pmod3}\\
\mathbf1_{x\not\equiv0\pmod3}
\end{pmatrix},
\]

and right-hand side

\[
c=
\begin{pmatrix}
1-M\\
T(0)\\
H(0)\\
J(0)\\
B\\
D
\end{pmatrix}.
\]

The first inequality follows from the exact code size. The next three are the MacWilliams inequalities. The final two are residue restrictions.

For each exclusion, the following vector

\[
y=(a,b,c_2,e,p,q)
\]

satisfies

\[
y\ge0,\qquad A^\top y\ge0,\qquad c^\top y<0.
\]

### Complete dual vectors

| \(n,k,d\) | \(B\) | \(D\) | \(y=(a,b,c_2,e,p,q)\) | \(c^\top y\) |
|---|---:|---:|---|---:|
| 193,8,125 | 4374 | 6561 | (13956,1746,60,1,5670,0) | **−561816** |
| 233,8,152 | 4374 | 6561 | (25134,2910,87,1,9234,0) | **−4426488** |
| 242,8,158 | 4374 | 6561 | (27594,3210,93,1,10260,0) | **−911736** |
| 242,9,156 | 19683 | 19683 | (7416,1446,48,1,0,0) | **−22085784** |
| 192,8,124 | 2916 | 5103 | (94920,12516,444,7,45792,5616) | **−361584** |
| 232,8,151 | 2916 | 5103 | (29640,2988,87,1,10152,8208) | **−4304016** |
| 241,8,157 | 2916 | 5103 | (31170,3042,87,1,10152,8208) | **−801900** |
| 241,9,155 | 8748 | 15309 | (9480,1440,42,1,5670,0) | **−15982920** |

For any putative feasible distribution \(X\),

\[
0\le X^\top A^\top y=y^\top AX\le y^\top c<0,
\]

a contradiction.

### Worked example — \([193,8,125]_3\)

The polynomial is

\[
f(x)=13956+1746T(x)+60H(x)+J(x).
\]

Equivalently,

\[
f(x)=27(126-x)(139-x)(140-x).
\]

In particular,

\[
f(0)=66202920,\qquad f(125)=5670,
\]

and \(f(x)\le0\) for every integer \(126\le x\le193\).

The line bound gives at most 4374 codewords of weight congruent to 125 modulo three. Consequently,

\[
\begin{aligned}
13956\cdot6561
&\le\sum_{c\in C}f(\operatorname{wt}(c))\\
&\le66202920+5670\cdot4374\\
&=91003500.
\end{aligned}
\]

But

\[
13956\cdot6561=91565316,
\]

giving the exact contradiction margin

\[
91565316-91003500=\boxed{561816}.
\]

---

## 5. Why the additional inequalities matter

I also constructed exact feasible solutions of the ordinary Delsarte LP for every one of the seven candidate exclusions.

For each row in the following table, put \(A_0=1\), and assign the remaining mass \(M-1\) to weights \(d,w,w+1\) in the displayed ratio. All other entries are zero.

| \(n,k,d\) | \(w\) | Exact ratio at \(d,w,w+1\) |
|---|---:|---|
| 193,8,125 | 139 | 31831 : 3750 : 6950 |
| 233,8,152 | 169 | 76895 : 5130 : 12844 |
| 242,8,158 | 176 | 532180 : 88559 : 31284 |
| 192,8,124 | 138 | 418807 : 146506 : 19964 |
| 232,8,151 | 167 | 1090677 : 53907 : 252170 |
| 241,8,157 | 174 | 1791475 : 329700 : 154802 |
| 241,9,155 | 169 | 540124 : 39525 : 293384 |

Explicitly, if the ratio is \((u,v,z)\),

\[
(A_d,A_w,A_{w+1})
=\frac{M-1}{u+v+z}(u,v,z).
\]

Every one of the \(n+1\) Krawtchouk transform inequalities was checked for each witness using integer cross-multiplication.

These feasible rational distributions establish that unrestricted Delsarte LP alone cannot obtain the seven exclusions at the prescribed code sizes. They are fractional LP witnesses and carry no claim of code existence.

---

## 6. Complete standalone Python verifier

Save as `cloud_u16_verify.py`.

```python
from itertools import product
from math import comb

# n,k,d, (a,b,c,e,p,q), optional ordinary LP support and ratios
rows = [
 (193,8,125,(13956,1746,60,1,5670,0),(139,31831,3750,6950)),
 (233,8,152,(25134,2910,87,1,9234,0),(169,76895,5130,12844)),
 (242,8,158,(27594,3210,93,1,10260,0),(176,532180,88559,31284)),
 (242,9,156,(7416,1446,48,1,0,0),None),
 (192,8,124,(94920,12516,444,7,45792,5616),(138,418807,146506,19964)),
 (232,8,151,(29640,2988,87,1,10152,8208),(167,1090677,53907,252170)),
 (241,8,157,(31170,3042,87,1,10152,8208),(174,1791475,329700,154802)),
 (241,9,155,(9480,1440,42,1,5670,0),(169,540124,39525,293384))
]

def need(test, reason):
    if not test:
        raise ValueError(reason)

def K(n,j,x):
    return sum((-1)**i * 2**(j-i) * comb(x,i) * comb(n-x,j-i)
               for i in range(max(0,j-n+x), min(x,j)+1))

def dot(u,v):
    need(len(u)==len(v), "shape")
    return sum(i*j for i,j in zip(u,v))

def caps(n,k,d,done):
    M,r = 3**k,d%3
    if r==0:
        return M,M
    F = range(3)
    if (n+1,k,d+1) not in done:
        for s,a in product(F,repeat=2):
            need(sum((s+r*i*i+a*i)%3==r for i in F)<=2, "line")
        return 2*M//3,M
    for alpha in F:
        u = (r-2*r*alpha**2)%3
        need(u!=0, "norm")
        for s,a,b,c in product(F,repeat=4):
            z = [(s+r*(i*i+j*j+h*h)+2*alpha*h*(i-j)+a*i+b*j+c*h)%3
                 for i,j,h in product(F,repeat=3)]
            need(z.count(r)<=12 and z.count(0)>=6, "coset")
    return 4*M//9,7*M//9

def verify(n,k,d,y,done):
    need(len(y)==6 and all(type(v) is int and v>=0 for v in y), "sign")
    M = 3**k
    B,D = caps(n,k,d,done)
    def moments(x):
        t = 2*n-3*x
        h = t*(t-1)-2*n
        z = (t,h,(t-2)*h-4*(n-1)*t)
        need(z==(K(n,1,x),2*K(n,2,x),6*K(n,3,x)), "basis")
        return z
    rhs = dot(y,(1-M,*moments(0),B,D))
    need(rhs<0, "rhs")
    for x in range(d,n+1):
        t,h,j = moments(x)
        col = (-1,-t,-h,-j,int(x%3==d%3),int(x%3!=0))
        need(dot(y,col)>=0, "column")
    return rhs

def ordinary(n,k,d,data):
    w,u,v,z = data
    g = u+v+z
    need(d<w<n and min(u,v,z)>0, "support")
    for j in range(n+1):
        val = g*K(n,j,0)+(3**k-1)*dot((u,v,z),
              (K(n,j,d),K(n,j,w),K(n,j,w+1)))
        need(val>=0 and (j!=0 or val==g*3**k), "primal")

def reject(args,why):
    try:
        verify(*args)
    except ValueError as ex:
        need(str(ex)==why, "wrong failure")
        return
    raise RuntimeError("accepted corruption")

done = set()
for n,k,d,y,data in rows:
    rhs = verify(n,k,d,y,done)
    if data is not None:
        ordinary(n,k,d,data)
    a,b,c,e,p,q = y
    reject((n,k,d,(-1,b,c,e,p,q),done),"sign")
    reject((n,k,d,(0,b,c,e,p,q),done),"rhs")
    reject((n,k,d,(a+1,b,c,e,p,q),done),"column")
    print(n,k,d,n-d+1,rhs)
    done.add((n,k,d))
reject((192,8,124,rows[4][3],set()),"rhs")
print("8 duals, 7 ordinary LP witnesses, 25 rejections")
```

### R4 execution

The source was executed through standard input using the following three interpreter configurations.

```bash
python3 -I -B cloud_u16_verify.py
python3 -I -O -B cloud_u16_verify.py
python3 -I -B -W error cloud_u16_verify.py
```

All three returned exit code zero with empty stderr and the following byte-identical stdout.

```text
193 8 125 69 -561816
233 8 152 82 -4426488
242 8 158 85 -911736
242 9 156 87 -22085784
192 8 124 69 -361584
232 8 151 82 -4304016
241 8 157 85 -801900
241 9 155 87 -15982920
8 duals, 7 ordinary LP witnesses, 25 rejections
```

| Mode | Exit | stdout bytes | Result |
|---|---:|---:|---|
| `-I -B` | 0 | 222 | PASS |
| `-I -O -B` | 0 | 222 | PASS |
| `-I -B -W error` | 0 | 222 | PASS |

All three stdout streams had the same SHA-256 digest.

```text
44768cb038c57a18ed0a3a7ac6e04089c4acfdf727d247921fe9930752043acb
```

The verifier contains zero floating-point arithmetic, zero bare assertions and no third-party dependencies.

The 25 negative tests cover negative dual multipliers, destruction of the strict right-hand-side contradiction, violation of a dual column inequality, and removal of a required longer-code exclusion.

---

## 7. Pure-`Init` Lean certificate module

**Formalization scope.** This module proves infeasibility of each specified weight spectrum from its exact moment and residue inequalities. It also kernel-checks the finite quadratic residue counts. The derivation of those spectrum conditions from abstract ternary linear codes is provided in the mathematical proof above.

The complete module compiled successfully with a local in-memory Lean 4.33.0 WebAssembly kernel, commit `62b6a2291302d4bbeace37642a066b7510d0145c`.

The requested Lean 4.37.1 executable was unavailable. Consequently, exact-version compilation remains outstanding.

Save as `CloudU16.lean`.

```lean
import Init
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Ternary

def k (n x : Nat) : Int := 2 * (n : Int) - 3 * (x : Int)
def h (n x : Nat) : Int := k n x * (k n x - 1) - 2 * (n : Int)
def t (n x : Nat) : Int :=
  (k n x - 2) * h n x - 4 * ((n : Int) - 1) * k n x

def hit (d x : Nat) : Int := if x % 3 = d % 3 then 1 else 0
def nz (x : Nat) : Int := if x % 3 = 0 then 0 else 1
def score (n : Nat) (a b c e : Int) (x : Nat) : Int :=
  a + b * k n x + c * h n x + e * t n x

def valid (n d : Nat) (a b c e p q : Int) : Bool :=
  (List.range (n + 1 - d)).all fun i =>
    decide (score n a b c e (i+d) ≤ p * hit d (i+d) + q * nz (i+d))

def total (f : Nat → Int) : List Nat → Int
  | [] => 0
  | x :: xs => f x + total f xs

structure Spectrum (n d M B D : Nat) (xs : List Nat) : Prop where
  size : xs.length + 1 = M
  wt : ∀ x ∈ xs, d ≤ x ∧ x ≤ n
  m1 : 0 ≤ k n 0 + total (k n) xs
  m2 : 0 ≤ h n 0 + total (h n) xs
  m3 : 0 ≤ t n 0 + total (t n) xs
  same : total (hit d) xs ≤ (B : Int)
  other : total nz xs ≤ (D : Int)

theorem bound (n d : Nat) (a b c e p q : Int)
    (v : valid n d a b c e p q = true)
    (xs : List Nat) (w : ∀ x ∈ xs, d ≤ x ∧ x ≤ n) :
    a * (xs.length : Int) + b * total (k n) xs + c * total (h n) xs +
    e * total (t n) xs ≤ p * total (hit d) xs + q * total nz xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have ⟨lo, hi⟩ := w x (by simp)
    have j := List.all_eq_true.mp v (x-d) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel lo] at j
    have u : score n a b c e x ≤ p * hit d x + q * nz x :=
      of_decide_eq_true j
    unfold score at u
    have r := ih (fun y hy => w y (by simp [hy]))
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one, total,
      Int.mul_add, Int.mul_one]
    omega

def cert (n d M B D : Nat) (a b c e p q : Int) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧ 0 ≤ p ∧ 0 ≤ q ∧
  valid n d a b c e p q = true ∧
  score n a b c e 0 + p * (B : Int) + q * (D : Int) < a * (M : Int)

theorem exclude {n d M B D : Nat} (a b c e p q : Int)
    (v : cert n d M B D a b c e p q)
    {xs : List Nat} (s : Spectrum n d M B D xs) : False := by
  obtain ⟨_,hb,hc,he,hp,hq,f,neg⟩ := v
  have u := bound n d a b c e p q f xs s.wt
  rw [← s.size, Int.natCast_add, Int.natCast_one, Int.mul_add a,
    Int.mul_one] at neg
  have j := Int.mul_le_mul_of_nonneg_left s.m1 hb
  have l := Int.mul_le_mul_of_nonneg_left s.m2 hc
  have r := Int.mul_le_mul_of_nonneg_left s.m3 he
  have y := Int.mul_le_mul_of_nonneg_left s.same hp
  have z := Int.mul_le_mul_of_nonneg_left s.other hq
  simp only [Int.mul_zero, Int.mul_add] at j l r
  unfold score at neg
  omega

def digits : List Nat := [0,1,2]
def block (r s w : Nat) : List Nat :=
  digits.flatMap fun i => digits.flatMap fun j => digits.map fun l =>
    w + r * (i*i + j*j) + s * l*l

def localOK : Bool :=
  ([1,2] : List Nat).all fun r => digits.all fun w =>
    decide (total (hit r) (digits.map fun i => w + r*i*i) ≤ 2) &&
    digits.all fun u =>
      let s := (r + 18 - 2*r*u*u) % 3
      decide (s ≠ 0 ∧ total (hit r) (block r s w) ≤ 12 ∧
        total nz (block r s w) ≤ 21)

theorem residues : localOK = true := by decide +kernel

theorem n193k8 {xs : List Nat}
    (s : Spectrum 193 125 6561 4374 6561 xs) : False :=
  exclude 13956 1746 60 1 5670 0 (by unfold cert; decide +kernel) s

theorem n233k8 {xs : List Nat}
    (s : Spectrum 233 152 6561 4374 6561 xs) : False :=
  exclude 25134 2910 87 1 9234 0 (by unfold cert; decide +kernel) s

theorem n242k8 {xs : List Nat}
    (s : Spectrum 242 158 6561 4374 6561 xs) : False :=
  exclude 27594 3210 93 1 10260 0 (by unfold cert; decide +kernel) s

theorem n242k9 {xs : List Nat}
    (s : Spectrum 242 156 19683 19683 19683 xs) : False :=
  exclude 7416 1446 48 1 0 0 (by unfold cert; decide +kernel) s

theorem n192k8 {xs : List Nat}
    (s : Spectrum 192 124 6561 2916 5103 xs) : False :=
  exclude 94920 12516 444 7 45792 5616 (by unfold cert; decide +kernel) s

theorem n232k8 {xs : List Nat}
    (s : Spectrum 232 151 6561 2916 5103 xs) : False :=
  exclude 29640 2988 87 1 10152 8208 (by unfold cert; decide +kernel) s

theorem n241k8 {xs : List Nat}
    (s : Spectrum 241 157 6561 2916 5103 xs) : False :=
  exclude 31170 3042 87 1 10152 8208 (by unfold cert; decide +kernel) s

theorem n241k9 {xs : List Nat}
    (s : Spectrum 241 155 19683 8748 15309 xs) : False :=
  exclude 9480 1440 42 1 5670 0 (by unfold cert; decide +kernel) s

end Ternary
```

### Axiom audit

I executed the following additional inspection commands.

```lean
#print axioms Ternary.residues
#print axioms Ternary.n193k8
#print axioms Ternary.n233k8
#print axioms Ternary.n242k8
#print axioms Ternary.n242k9
#print axioms Ternary.n192k8
#print axioms Ternary.n232k8
#print axioms Ternary.n241k8
#print axioms Ternary.n241k9
```

The kernel reported no axioms for `residues`. Each of the eight spectrum exclusions depends only on the standard Lean axioms `propext` and `Quot.sound`.

| Formal verification requirement | Result |
|---|---|
| Imports | `Init` only |
| Mathlib | None |
| `sorry` | 0 |
| Custom axioms | 0 |
| `native_decide` | 0 |
| Kernel certificate checks | Passed |
| Compiler errors | 0 |
| Tested compiler | Lean 4.33.0 |

---

## 8. Final scientific assessment

The strongest outcome of this run is the following collection of seven candidate record upper bounds.

\[
\boxed{
\begin{aligned}
d_3(192,8)&\le123,\\
d_3(193,8)&\le124,\\
d_3(232,8)&\le150,\\
d_3(233,8)&\le151,\\
d_3(241,8)&\le156,\\
d_3(242,8)&\le157,\\
d_3(241,9)&\le154.
\end{aligned}}
\]

**Mathematical verification:** All eight required dual certificates pass exhaustive integer verification. The supplied fractional primal witnesses independently demonstrate the need for additional restrictions beyond ordinary Delsarte LP.

**Novelty:** Seven N1 candidates relative to the audited tables and publications. Absolute priority remains unconfirmed.

**Formal verification:** The pure-`Init` spectrum certificate module and finite residue computations passed the available Lean kernel. The exact requested Lean 4.37.1 build and a complete formal derivation from the definition of a ternary linear code remain outstanding.

No previously identified record has been counted among the seven candidate improvements.