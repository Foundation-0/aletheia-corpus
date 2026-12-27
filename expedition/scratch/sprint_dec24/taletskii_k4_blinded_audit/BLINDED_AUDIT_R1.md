VERDICT: PASS_WITH_FIXES

# BLINDED_AUDIT_R1.md

**Audit target:** k = 4 Taletskii potential and inequality package  
**Audit mode:** Independent, adversarial, read-only  
**Audit date:** 2026-12-26  
**Scope:** All four staged files, including independent reconstruction of the witnesses and exhaustive enumeration through nine vertices.

## 1. Executive verdict

**The principal counterexample and infinite-family theorem are correct.** The connected 61-vertex graph has exactly the claimed counts. The infinite family has the claimed exponential lower bound for every integer \(r\geq0\). The principal positive bounds, clique classification, disconnected counterexamples and connected \(k\geq5\) constructions also survive independent verification.

The package does **not** resolve the connected \(k=4\) Taletskii inequality, and correctly distinguishes that problem from its counterexamples to the stronger potential.

I found two substantive mathematical statements requiring correction in the explanatory text, together with several smaller precision and reproducibility issues. None invalidates the principal counterexamples or numbered theorems.

All independent computations were performed in memory using isolated Python heredocs with bytecode generation disabled. No files were created or modified. The original checksums passed again after completion.

## 2. Defect register

Line references use the staged files, with `P` denoting `PROOF_FULL_K4_TALETSKII.md`, `F` denoting `FINDINGS.md`, and `V` denoting `verify_taletskii_k4_full.py`.

| ID | Severity | Location | Defect |
|---|---|---|---|
| D1 | **MAJOR** | P:186–188 | Attaching a leaf to a degree-3 vertex generally changes \(D_4\). The text also confuses a dominating set with its admissible complement. The change in total surplus is \(-2\), although the new leaf contributes \(-3\). |
| D2 | **MAJOR** | P:232 | The assertion that \(K_6\) alone among connected graphs reaches \(22/7\) at surplus 6 is an unsupported global extremal claim. The subsequent theorem establishes a restricted block estimate. |
| D3 | MINOR | P:195 | The outside-weight calculation needs a precise conditioning convention. For the \(J\) construction, one of the two successive leaf factors falls below the individual threshold and the other exceeds it. |
| D4 | MINOR | P:174,244 | The \(K_8\) potential entry is approximate, and \(1.0913\ldots\) incorrectly presents a rounded-up value as a decimal expansion. |
| D5 | MINOR | P:210–224,254; F:21; V:497–503,725–728 | The verifier already contains a stronger necessary upper bound on \(q\) than the one highlighted in Proposition 7. The published interval remains valid. |
| D6 | MINOR | F:11; P:244–256 | “Best connected \(S=0\) test” needs qualification. Regular graphs attain 1, and extending the manuscript's own nonregular construction improves the reported 92-vertex ratio. |
| D7 | MINOR | F:23; V:13–17,661–666,731–749 | The 34,050 figure counts calls to `need`, including 9,333 source-tree checks and ten deliberately failing calls. It is not a count of distinct mathematical assertions. |
| D8 | MINOR | P:100,270–275; V:441–457,671–690 | The verifier compares its embedded adjacency transcription with its construction, without reading the manuscript. Its 34 control entries include a duplicate \(K_6-e\). |
| D9 | MINOR | F:14,27–28; P:25,56,277–284 | Prior-art attribution is broadly supported, but historical priority, the separate companion proof, and the reported local-search history are not independently certified by this snapshot. |

**Critical defects:** 0  
**Major defects:** 2  
**Minor defects:** 7

---

## 3. Integrity and three-mode R4 reproduction

### 3.1 File integrity

Executed `sha256sum -c SHA256SUMS` before and after the audit.

| File | Result |
|---|---|
| `PROOF_FULL_K4_TALETSKII.md` | OK |
| `verify_taletskii_k4_full.py` | OK |
| `FINDINGS.md` | OK |

Manifest values independently confirmed:

```text
3a79916279bb7e9a926b321e6d10e065369f2ef8fba8090565fe7a6fbb59df1d  PROOF_FULL_K4_TALETSKII.md
0dc8ad884c9480ce4fccf0f5023ac005ca701ec4c49202648d0b51bac7891391  verify_taletskii_k4_full.py
713e77f2250168d390c9f8f286a6536d316f313242d6851e85221fecabf3570c  FINDINGS.md
```

### 3.2 Execution receipts

Runtime was Python 3.14.8. All processes inherited `PYTHONDONTWRITEBYTECODE=1`, with `-B` independently disabling bytecode writes.

| Mode | Exit | stderr bytes | stdout bytes | SHA-256 |
|---|---:|---:|---:|---|
| `python3 -I -B` | 0 | 0 | 2738 | Match |
| `python3 -I -O -B` | 0 | 0 | 2738 | Match |
| `python3 -I -B -W error` | 0 | 0 | 2738 | Match |

All three stdout streams have the identical SHA-256:

```text
4597f708bc927881e0bdd4011f6f4a41b66a3ec2035e8384dfceb897c32fbd0d
```

This matches F:24 exactly.

Each execution ended with:

```text
ALL CHECKS PASSED: 34050
```

### 3.3 Source and execution coverage

An independent AST inspection and a separate runtime profiling pass produced:

| Measurement | Result |
|---|---:|
| Bare `assert` statements | 0 |
| AST nodes | 9,333 |
| Distinct `need` call sites | 61 |
| Unreached `need` call sites | 0 |
| Total `need` invocations | 34,050 |
| Deliberately false `need` invocations | 10 |
| Injected faults rejected | 12 of 12 |
| Random maximum-degree tests | 400 of 400 |
| Random padded leaf tests | 400 of 400 |

The remaining two injected failures come directly from graph-construction guards.

The optimized interpreter does not disable the explicit `AssertionError` checks. I found no skipped mandatory check, optimization-dependent validation, or unexecuted validation site.

**R4 verdict: PASS.** The accounting qualification in D7 should nevertheless be incorporated.

---

## 4. Definitions, signs and published scope

### 4.1 Published definition

I checked Taletskii's original paper, [*On the number of independent and k-dominating sets in graphs with average vertex degree at most k*, §1](https://www.mathnet.ru/links/1221dcd146e2a7aa99172589f9d59cea/sm9870_eng.pdf).

The paper counts subsets \(D\subseteq V\) for which every vertex outside \(D\) has at least \(k\) neighbours inside \(D\). Independent sets include the empty set. There is no requirement that the dominating set itself be independent, minimal, or have prescribed cardinality.

The original conjecture concerns average degree at most \(k\), with equality characterized by \(k\)-regularity. It has no connectivity restriction. The paper proves the cases \(k=1,2\).

The manuscript's \(D_k\) is the same counting function as the published one.

The corresponding conventions in [Foundation-0/math0 PR 352](https://github.com/Foundation-0/math0/pull/352) and [PR 354](https://github.com/Foundation-0/math0/pull/354) also agree at unit fugacity.

### 4.2 Complement formulation

Writing \(A=V\setminus D\), the condition becomes

\[
d_G(v)-d_A(v)\ge k
\quad(v\in A),
\]

equivalently

\[
d_A(v)\le d_G(v)-k.
\]

Consequently:

- A vertex of degree below \(k\) cannot belong to \(A\).
- A vertex of degree exactly \(k\), if selected in \(A\), cannot have any selected neighbour.
- For \(\Delta(G)\le4\),

\[
D_4(G)=i(G[V_4]).
\]

These equivalences are exact.

### 4.3 Surplus and potential

The manuscript defines

\[
S=2|E|-4|V|=\sum_v(d(v)-4).
\]

This agrees with the surplus convention in the permitted earlier companion material, `prior_456_seal/PROOF.md:7,21`.

Direct algebra gives

\[
\Phi(G)
=\frac{4^nD_4^2}{2^{|E|}i^2}
=2^{-S/2}\left(\frac{D_4}{i}\right)^2,
\]

and therefore

\[
\Phi(G)^2=2^{-S}\left(\frac{D_4}{i}\right)^4.
\]

These are auxiliary potential conventions of the package. They should not be attributed to Taletskii's original conjecture.

For negative surplus,

\[
\Phi>1\iff \frac{D_4}{i}>2^{S/4},
\]

where the right-hand threshold is below 1.

**No sign error was found in the principal definitions or verifier.**

---

## 5. Independent computational method

The independent graph-counting implementation did not import or call the verifier's graph constructors, frontier dynamic programming, branching routines, canonical labeling, or counting functions.

I used the manuscript's edge data and an independent exact Boolean factor-elimination algorithm.

For each vertex \(v\), let \(x_v\) indicate membership in \(A\). If its cap is \(c_v\ge0\), impose a forbidden-conjunction factor for every \((c_v+1)\)-subset \(B\) of its neighbourhood:

\[
1-x_v\prod_{u\in B}x_u.
\]

For negative caps impose \(1-x_v\). The product of these factors is exactly the indicator of an admissible complement.

For independent sets, use edge factors \(1-x_ux_v\).

I eliminated variables by multiplying incident factors and summing over the binary value of the eliminated variable. All resulting tables contain exact integers.

For small graphs I additionally counted subsets directly using the original dominating-set definition.

For exhaustive enumeration I used a separate isomorphism-generation procedure described in Section 11 below.

---

## 6. Connected witnesses

### 6.1 Gadget reconstruction

The edge strings for \(Q,J\) were parsed from P:64–65.

Independent port tables, with the state ordering \(00,01,10,11\) for two-port gadgets, are:

| Gadget | Vertices | Independent-set port counts |
|---|---:|---|
| \(Q\) | 7 | \(8,5,5,0\) |
| \(J\) | 7 | \(11,5\) |
| \(K\) | 8 | \(13,4,4,1\) |

Their degrees and connectivity agree with the construction.

The cluster has the independently obtained vectors

\[
(o_D,p_D)=(23408,11664),
\qquad
(o_i,p_i)=(40984,17496).
\]

Indeed, the two possibilities for \(w_j\) give weights 18 and 8. Thus

\[
\begin{aligned}
o_D&=26^3+18^3, &p_D&=2\cdot18^3,\\
o_i&=2\cdot26^3+18^3, &p_i&=3\cdot18^3.
\end{aligned}
\]

The open port is treated according to its eventual degree in the completed graph. This boundary convention is essential and is implemented correctly.

### 6.2 Exact \(G_{61}\) receipt

I parsed all 61 rows of the manuscript's adjacency list at P:82–97.

Independent checks established:

- Every label from 0 through 60 occurs exactly once.
- No loop or repeated neighbour occurs.
- Every adjacency is reciprocal.
- The list agrees exactly with the independently constructed gadget graph.
- The verifier's embedded transcription agrees with the manuscript.
- The graph is connected.

| Quantity | Independent result |
|---|---:|
| \(n\) | 61 |
| \(|E|\) | 119 |
| Degree-1 vertices | 2 |
| Degree-4 vertices | 59 |
| Other degrees | 0 |
| Leaves | \(2,29\) |
| \(S\) | \(-6\) |
| \(D_4\) | 16270169344 |
| \(i\) | 46017455680 |

The degree support is exactly \(\{1,4\}\).

The gadget calculation independently gives

\[
D_4=11(35072)^2+5(23408)^2,
\]

\[
i=11(58480)^2+5(40984)^2.
\]

Both equal the factor-elimination results.

The decisive integer comparison has margin

\[
\boxed{
64D_4^4-i^4
=
597424560718372622928125164425622585344
>0.
}
\]

The smaller equivalent comparison is

\[
8D_4^2-i^2=141056598734860288>0.
\]

In reduced form,

\[
\Phi(G_{61})=
\frac{517028145473510528}{516993707827335025}
=1.000066611344885\ldots
\]

At the same time \(D_4<i\).

**Theorem 2: PASS.**

### 6.3 Spacer-chain witnesses, including \(G_{62}\)

An independent reconstruction of the chains at V:497–503 gave:

| \(n\) | \(|E|\) | \(S\) | \(D_4\) | \(i\) | \(\Phi>1\) |
|---:|---:|---:|---:|---:|---|
| 54 | 105 | −6 | 1093996288 | 3113800384 | No |
| 62 | 121 | −6 | 23106244864 | 65312478016 | Yes |
| 70 | 137 | −6 | 481949153280 | 1362220637184 | Yes |
| 78 | 153 | −6 | 10051613484288 | 28410695946816 | Yes |

All are connected and have two leaves, with all remaining vertices of degree 4.

For \(G_{62}\),

\[
64D_4^4-i^4
=46685184857927251853962791454121014591488>0.
\]

This supplies a second independently verified connected counterexample.

---

## 7. Infinite family \(H_r\)

### 7.1 Structural count

There are \(2r+2\) arms, each with 35 vertices and one leaf, and \(r\) central copies of \(K_4\).

Hence

\[
n=35(2r+2)+4r=74r+70.
\]

Each attachment fills a degree-3 port to degree 4. Each central vertex has three clique neighbours and exactly one outside neighbour.

For \(r=0\), the two ports are joined directly. For \(r\ge1\), the central clique chain connects every arm. Thus connectivity holds in every case.

There are \(2r+2\) leaves and \(72r+68\) degree-4 vertices. The handshake identity yields

\[
2|E|=(2r+2)+4(72r+68)=290r+274,
\]

so

\[
|E|=145r+137,\qquad S=-6(r+1).
\]

No boundary or indexing defect was found.

### 7.2 Independent direct counts

The following counts were obtained from full reconstructed graphs using factor elimination, independently of the transfer recurrence.

| \(r\) | \(n\) | \(|E|\) | \(S\) |
|---:|---:|---:|---:|
| 0 | 70 | 137 | −6 |
| 1 | 144 | 282 | −12 |
| 2 | 218 | 427 | −18 |
| 3 | 292 | 572 | −24 |
| 4 | 366 | 717 | −30 |

Exact principal receipts:

| Graph | \(D_4\) | \(i\) |
|---|---:|---:|
| \(H_0\) | 481949153280 | 1362220637184 |
| \(H_1\) | 1056508702474273971830784 | 8440471861907791108608000 |
| \(H_2\) | 2316018699955458211710576237370933248 | 52297704705721257462902273525514240000 |

Additional receipts:

```text
H3
D4 = 5077043562507703119940873415794814128502574415872
i  = 324039795383816668312632811159664262398764646400000

H4
D4 = 11129603936812540899508551598524419162845539411391381405433856
i  = 2007770459938577434321168774302024494291527361759809634304000000
```

Every value agrees with the verifier.

### 7.3 Arm vectors and transfer matrix

The independent port table of \(K\) gives, for cluster vector \((a,b)\),

\[
o=13(a+b)+4a,\qquad
p=4(a+b)+a.
\]

Thus:

| Count | \(o\) | \(p\) | \(C=o+p\) |
|---|---:|---:|---:|
| \(D_4\) | 549568 | 163696 | 713264 |
| \(i\) | 924176 | 274904 | 1199080 |

I independently derived the central transition by splitting into the five possibilities in the central clique: empty or precisely one of \(p_j,s_j,t_j,q_j\).

This yields

\[
T=
\begin{pmatrix}
2C^2+2oC&C^2+2oC\\
C^2&C^2
\end{pmatrix}.
\]

The boundary contraction is

\[
F_r=(C,o)T^r(o,p)^{\mathsf T}.
\]

In particular,

\[
F_0=C^2-p^2,\qquad F_1=C^4+4oC^3.
\]

These formulas independently reproduce both base cases.

The matrix invariants are

\[
\operatorname{tr}T=C(3C+2o),\qquad \det T=C^4.
\]

Their exact numerical values are:

| Count | Trace | Determinant |
|---|---:|---:|
| \(D_4\) | 2310210740992 | 258822018055627871420416 |
| \(i\) | 6529700455360 | 2067248269159013992960000 |

Cayley–Hamilton therefore gives the asserted recurrence.

### 7.4 Ratio induction

Normalize the ratios by

\[
x_r=\frac{F_{r+1}}{C^2F_r}.
\]

Then

\[
x_{r+1}=t-\frac1{x_r},
\qquad t=3+\frac{2o}{C}.
\]

All \(F_r\) are positive counts. The map \(x\mapsto t-1/x\) is increasing on the positive half-line.

Let

\[
\ell=\frac{4308917}{10^6},
\qquad
m=\frac{4309428}{10^6}.
\]

Independent exact computations give:

| Test | Exact result |
|---|---|
| \(\ell^2-t_D\ell+1\) | \(-146346121269/44579000000000000\) |
| \(x_1^D-\ell\) | \(2188943483/901342801000000\) |
| \(m^2-t_i m+1\) | \(17979894673/1873562500000000\) |
| \(x_1^i-m\) | \(-229909633/509586517250000\) |

The signs establish both invariant ratio bounds for every \(r\ge1\).

A particularly important boundary check is

\[
x_0^i-m
=\frac{609302591}{18476299875000}>0.
\]

Thus the upper ratio estimate genuinely cannot be started at \(r=0\). The manuscript correctly starts at \(r=1\) and checks \(H_0,H_1\) separately.

### 7.5 Exact exponential lower bound

Write \(A=100137/100000\). The exact growth-factor excess is

\[
8\left(\frac{\ell C_D^2}{mC_i^2}\right)^2-A
=
\frac{214363576953271623880503947087}
{93728560527562185865216899360900000}
>0.
\]

The two required base margins, after clearing denominators, are

\[
800000D_0^2-100137i_0^2
=1259267030163795741769728>0,
\]

and

\[
\begin{aligned}
800000^2D_1^2-100137^2i_1^2
={}&5800041073980724192192243055000118087018272784384000000\\
>&0.
\end{aligned}
\]

Since incrementing \(r\) decreases \(S\) by 6,

\[
\frac{\Phi(H_{r+1})}{\Phi(H_r)}
=8\left(\frac{R_r^D}{R_r^i}\right)^2>A
\qquad(r\ge1).
\]

Consequently,

\[
\boxed{\Phi(H_r)>A^{r+1}\quad\text{for all }r\ge0.}
\]

I also evaluated the exact recurrence independently through \(r=40\). Every finite comparison passed.

### 7.6 Limiting factor and induced-subgraph corollary

The characteristic polynomial of \(T/C^2\) is

\[
X^2-(3+2z)X+1,\qquad z=o/C.
\]

Its larger root is precisely the manuscript's \(g(z)\).

Independent high-precision evaluation gives

\[
g_D=4.308917805243465\ldots,
\qquad
g_i=4.309425646371427\ldots,
\]

and

\[
\alpha
=1.00137375515383291465613257472918\ldots.
\]

Both matrices are strictly positive, as are the initial and terminal vectors. Hence the dominant eigenvalue has a nonzero positive coefficient in each count. This justifies the limiting-factor argument.

For the corollary, removing the final arm and attaching a fixed nonempty connected graph \(X\) gives total surplus

\[
S(X)-6r-2.
\]

The left-hand portion contributes a positive dominant-eigenvalue term in each count. Avoiding \(X\) in the admissible complement supplies the required lower bound, while unrestricted independent sets of \(X\) supply the upper bound.

The claimed exponential growth follows.

**Theorem 3 and its corollary: PASS.**

---

## 8. Positive results

### 8.1 Complete graphs

For \(K_n\),

\[
i=n+1,\qquad S=n(n-5).
\]

A dominating set has size at least 4 unless it is the whole graph. Therefore

\[
D_4=
\begin{cases}
1,&n\le4,\\
2^n-1-n-\binom n2-\binom n3,&n\ge4.
\end{cases}
\]

The formulas agree at \(n=4\).

Independent exact receipts:

| \(n\) | \(S\) | \(D_4\) | \(i\) | \(\Phi^2\) |
|---:|---:|---:|---:|---:|
| 1 | −4 | 1 | 2 | \(1\) |
| 2 | −6 | 1 | 3 | \(64/81\) |
| 3 | −6 | 1 | 4 | \(1/4\) |
| 4 | −4 | 1 | 5 | \(16/625\) |
| 5 | 0 | 6 | 6 | \(1\) |
| 6 | 6 | 22 | 7 | \(14641/9604\) |
| 7 | 14 | 64 | 8 | \(1/4\) |
| 8 | 24 | 163 | 9 | \(705911761/110075314176\) |
| 9 | 36 | 382 | 10 | \(1330863361/42949672960000\) |
| 10 | 50 | 848 | 11 | \(7890481/251530464722944\) |
| 11 | 66 | 1816 | 12 | \(2655237841/373546567492618420224\) |
| 12 | 84 | 3797 | 13 | \(207855915349681/552450085344214781740529483776\) |

For \(n\ge9\),

\[
\Phi^2<
\frac{2^{n(9-n)}}{(n+1)^4}<1.
\]

This includes \(n=9\), where the numerator bound is exactly 1.

Thus

\[
\boxed{\Phi(K_n)>1\iff n=6}
\]

for all \(n\ge1\), with equality exactly for \(n=1,5\).

The table's \(0.0064\) entry for \(K_8\) should be marked approximate. Its value is \(0.006412988836637\ldots\).

**Theorem 4: PASS.**

### 8.2 Average degree at least 8

If \(n>0\) and average degree is at least 8, then

\[
S=2|E|-4n\ge4n.
\]

Since \(D_4\le2^n\) and \(i\ge n+1>1\),

\[
D_4^4\le2^{4n}\le2^S<2^Si^4.
\]

This establishes strict inequality.

Isolated vertices cause no exception. No simple graph with \(1\le n\le8\) satisfies the hypothesis. The empty graph has undefined average degree under the usual convention.

For part (b), admissible complements are downward closed. Removing their intersection with \(W\) has fibres of size at most \(2^{|W|}\), and every vertex in \(W\) contributes at least 4 to surplus.

**Proposition 5: PASS.**

### 8.3 Maximum degree at most 4

When \(\Delta\le4\),

\[
D_4=i(G[V_4]).
\]

Reintroducing a vertex of original degree \(d\le3\) multiplies the independent-set count by at least \(1+2^{-d}\).

The exact squared comparison margins are:

| \(d\) | \((1+2^{-d})^2-(5/4)^{4-d}\) |
|---:|---:|
| 0 | \(399/256\) |
| 1 | \(19/64\) |
| 2 | \(0\) |
| 3 | \(1/64\) |

Multiplication gives

\[
\frac{i}{D_4}\ge
(5/4)^{\sum_v(4-d(v))/2}
=(5/4)^{-S/2}.
\]

Rearranging gives exactly

\[
\boxed{D_4\le(5/4)^{S/2}i.}
\]

**The exponent \(S/2\) is correct.** Because \(S\le0\), this gives a factor at most 1.

The proof covers disconnected graphs and isolated vertices.

**Theorem 6(a): PASS.**

### 8.4 The \(\{1,4\}\) leaf bound

Let

\[
\kappa=\frac{1970}{1241}.
\]

After removing all leaves, reinsert the leaves grouped by their common support \(u\). For a group of \(k\) leaves, the independent-set multiplier is exactly

\[
1+(2^k-1)P(u\text{ absent}).
\]

Deleting \(u\) leaves each of its \(4-k\) nonleaf neighbours with at most three remaining neighbours. Conditioning on previous neighbours being absent preserves this upper degree bound.

The replacement map from independent sets avoiding a neighbour \(w\) to those containing \(w\) has at most eight preimages. Hence the conditional absence probability is at most \(8/9\).

It follows that

\[
P(u\text{ absent})\ge
\frac{1}{1+(8/9)^{4-k}}.
\]

The independently checked factors are:

| \(k\) | Guaranteed multiplier | Comparison with \(\kappa^k\) |
|---:|---:|---|
| 1 | \(1970/1241\) | Equal |
| 2 | \(388/145\) | Greater |
| 3 | \(80/17\) | Greater |
| 4 | \(17/2\) | Greater |

The exceptional \(K_2\) component satisfies

\[
D_4=1,\qquad i=3>\kappa^2.
\]

Additional direct checks:

| Graph | \(D_4\) | \(i\) |
|---|---:|---:|
| \(K_2\) | 1 | 3 |
| \(K_{1,4}\) | 2 | 17 |
| Two adjacent degree-4 vertices, each with three leaves | 3 | 80 |

A 4-regular component contributes equality with zero leaves. Multiplicativity covers arbitrary disconnected unions.

Therefore

\[
\boxed{D_4\le(1241/1970)^{n_1}i.}
\]

**Theorem 6(b): PASS.**

---

## 9. Error in the leaf-attachment explanation

This is defect D1.

P:186 states that attaching a leaf to a degree-3 vertex leaves \(D_4\) unchanged. That assertion is false for the graph-counting function defined in P:5–9.

Consider

\[
K_{1,3}\longrightarrow K_{1,4}.
\]

Independent direct enumeration gives

\[
(D_4,i)=(1,9)\longrightarrow(2,17).
\]

Before attachment, the centre has negative cap. Afterwards, it has cap zero and may enter the admissible complement.

There is also a counterexample inside the manuscript's own witness. Deleting leaf 2 from \(G_{61}\), then recomputing the graph's actual degrees, gives

\[
D_4(G_{61}-2)=11087714176,
\]

whereas

\[
D_4(G_{61})=16270169344.
\]

The difference is \(5182455168\).

Furthermore:

- Every leaf **belongs** to every 4-dominating set.
- Every leaf is excluded from every admissible complement.
- Adding one leaf and its edge changes total surplus by \(2-4=-2\).

The intended heuristic can be repaired by freezing the final degree-4 eligibility of the support vertices and comparing independent-set counts on the nonleaf core with those obtained after reinserting leaves.

That is already the valid framework used in Theorem 6.

### 9.1 Conditional probability calculation

The expression at P:195 is correct when \(v\) denotes the appropriate exterior independent-set probability of absence after separating the cluster.

Writing \(a=26^3\), \(b=18^3\), the expression is

\[
P(v)=\frac{a+bv}{a+b+2bv}.
\]

Independent evaluation gives

\[
P(0)=0.7508544087\ldots,\qquad
P(1)=0.6674270073\ldots.
\]

The crossing of \(2^{3/4}-1\) is at

\[
v=0.7623888658\ldots.
\]

The infinite-tree value \(0.7244919590\ldots\) is also correct, from the positive fixed point of \(p=1/(1+p^3)\).

For the \(J\) construction, successive leaf insertion gives exterior weights approximately

\[
0.76723836,\qquad0.75840604.
\]

These straddle the crossing point. The respective absence probabilities are approximately \(0.68147503\) and \(0.68205467\).

The product of the two independent-set multipliers gives the claimed violation. A claim that both individual factors violate the target would be incorrect.

---

## 10. Original inequality and general-\(k\) constructions

### 10.1 Disconnected family

For \(K_{k+2}\sqcup K_2\),

\[
\sum_v(d(v)-k)=4-k.
\]

The clique contributes all complements of sizes zero, one and two, while the \(K_2\) component contributes only the empty complement for the relevant \(k\).

Thus

\[
D_k=\frac{k^2+5k+8}{2},
\qquad i=3(k+3),
\]

and

\[
D_k-i=\frac{k^2-k-10}{2}>0
\]

for every integer \(k\ge4\).

For \(k=4\), the exact receipt is

\[
(n,|E|,S,D_4,i)=(8,16,0,22,21).
\]

### 10.2 Connected near-cliques

For \(L_k\), all core vertices have degree \(k+1\). Every three core vertices contain one with induced degree two. Thus admissible complements have size at most two.

The independent-set split according to the two nonadjacent endpoints gives

\[
i=4(k+1)+2+2+1=4k+9.
\]

Therefore

\[
D_k-i=\frac{(k-5)(k+2)}2.
\]

Individual independently enumerated results:

| \(k\) | Disconnected \(D_k,i\) | Connected \(L_k\), \(D_k,i\) |
|---:|---:|---:|
| 3 | 16, 18 | 16, 21 |
| 4 | 22, 21 | 22, 25 |
| 5 | 29, 24 | 29, 29 |
| 6 | 37, 27 | 37, 33 |
| 7 | 46, 30 | 46, 37 |
| 8 | 56, 33 | 56, 41 |

The equality failure at \(k=5\) is genuine, as \(L_5\) is nonregular and has average degree below 5.

### 10.3 Connected ten-vertex \(k=5\) witness

Parsing the edge string in P:49 gives a connected graph with:

- 10 vertices and 25 edges.
- Degree multiset \(2^2,5^2,6^6\), with superscripts denoting multiplicities.
- Average degree exactly 5.

Direct enumeration of all 1,024 subsets gives:

| Cardinality | Number of dominating sets | Number of independent sets |
|---:|---:|---:|
| 0 | 0 | 1 |
| 1 | 0 | 10 |
| 2 | 0 | 20 |
| 3 | 0 | 4 |
| 7 | 7 | 0 |
| 8 | 21 | 0 |
| 9 | 8 | 0 |
| 10 | 1 | 0 |

All omitted cardinalities contribute zero.

Thus

\[
\boxed{D_5=37>35=i.}
\]

**Theorem 1: PASS in all parts.**

---

## 11. Independent exhaustive enumeration through nine vertices

The nine-vertex run is absent from the package verifier. I independently reproduced its mathematical conclusions.

### 11.1 Enumeration methodology

I generated unlabeled graphs by adjoining a minimum-degree vertex, refining the candidate classes by degree and neighbourhood invariants, and resolving potential duplicates through exact adjacency-preserving bijection tests.

This uses different augmentation and isomorphism procedures from V:270–367.

Completeness was additionally checked using Burnside's lemma. For a permutation of cycle type \(\lambda=(a_1,\ldots,a_j)\), the number of unordered-pair orbits is

\[
b(\lambda)=
\sum_i\left\lfloor\frac{a_i}{2}\right\rfloor+
\sum_{i<j}\gcd(a_i,a_j).
\]

If \(m_a\) is the multiplicity of parts of size \(a\), the required unlabeled graph count is

\[
\sum_{\lambda\vdash n}
\frac{2^{b(\lambda)}}{\prod_a a^{m_a}m_a!}.
\]

Every independently generated level matched that count.

I then evaluated the dominating-set and independent-set definitions using bit-parallel truth tables over all subsets.

### 11.2 Enumeration receipts

| \(n\) | All graphs | Connected | Connected \(\Delta\ge7\) | Graphs with \(S\le0\) | \(S\le0,\ D_4=i\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 | 1 | 0 |
| 2 | 2 | 1 | 0 | 2 | 0 |
| 3 | 4 | 2 | 0 | 4 | 0 |
| 4 | 11 | 6 | 0 | 11 | 0 |
| 5 | 34 | 21 | 0 | 34 | 1 |
| 6 | 156 | 112 | 0 | 152 | 1 |
| 7 | 1044 | 853 | 0 | 963 | 2 |
| 8 | 12346 | 11117 | 1044 | 9865 | 6 |
| 9 | 274668 | 261080 | 75757 | 154354 | 16 |

Across all nine levels:

- The only connected graph with \(\Phi>1\) is \(K_6\).
- The only graph with \(S\le0\) and \(D_4>i\) is \(K_6\sqcup K_2\).
- Every equality \(D_4=i\) with \(S\le0\) occurs on a 4-regular graph.
- Every connected equality \(\Phi=1\) occurs on a 4-regular graph or \(K_1\).
- The only connected violation of the proposed repaired inequality at \(q=14/5\) is \(K_6\).

The nine-vertex claims are independently confirmed.

Consequently the proved size interval for a connected non-\(K_6\) potential counterexample is

\[
\boxed{10\le n^*\le61.}
\]

There is no certificate here that 61 is minimal.

---

## 12. Repaired potential and base interval

Consider

\[
(R_q)\qquad D_4^6\le q^S i^6
\]

for every connected graph other than \(K_6\), with \(q>0\).

The original potential corresponds exactly to \(q=2^{3/2}\).

### 12.1 Lower endpoint

Independent construction of the graph at P:224 gives

\[
(n,|E|,S,D_4,i)=(14,31,6,425,157).
\]

Hence

\[
q\ge\frac{425}{157}
=2.7070063694267515\ldots.
\]

### 12.2 Upper endpoint

For \(H_0\), the negative exponent reverses the constraint on \(q\):

\[
q\le\frac{i(H_0)}{D_4(H_0)}
=\frac{49270133}{17431610}
=2.826482063332073\ldots.
\]

Therefore the published necessary interval

\[
\boxed{\frac{425}{157}\le q\le2.82649}
\]

is valid, including its outward decimal rounding.

### 12.3 Stronger endpoint already inside the verifier

The 78-vertex graph at V:498 has the same surplus \(-6\) and gives

\[
q\le
\frac{28410695946816}{10051613484288}
=\frac{147972374723}{52352153564}
=2.826481140687081\ldots.
\]

This is strictly stronger than the \(H_0\) endpoint. Their exact difference is

\[
\frac{420994754991}{456291161793879020}>0.
\]

Thus a stronger certified necessary interval available directly from the package is

\[
\boxed{
\frac{425}{157}\le q\le
\frac{147972374723}{52352153564}.
}
\]

The proposed value \(14/5=2.8\) lies inside both intervals. The original base \(2^{3/2}\) lies outside both.

The independent exhaustive computation confirms the proposed inequality through nine vertices with the specified exclusion. I also confirmed it for the independently generated \(H_r\) values through \(r=40\).

**Proposition 7: PASS.**

**The universal \(q=14/5\) conjecture remains unproved.** The necessary interval does not establish sufficiency.

---

## 13. Degree-5 block theorem

### 13.1 Exact block counts

Independent subset enumeration of \(K_6-e\), treating both endpoints as degree-5 vertices in the completed graph, gives:

| Blocked endpoints | Admissible | Independent | Ratio |
|---:|---:|---:|---:|
| 0 | 22 | 8 | \(11/4\) |
| 1 | 16 | 6 | \(8/3\) |
| 2 | 11 | 5 | \(11/5\) |

For fixed selected vertices in \(V_4\), every block-end restriction is precisely a blocked or unblocked condition. The all-degree-5 block structure leaves no other external connections.

The product estimate over blocks is consequently valid, even if two endpoints share the same degree-4 neighbour.

### 13.2 Leaf restoration

When a neighbour \(w\) of a leaf support is a block endpoint, deleting the support leaves the four other neighbours of \(w\) in a clique.

Those neighbours have at most five independent subsets. The conditional presence probability of \(w\) is therefore at least \(1/6\), sufficient for the earlier \(1/9\) argument.

Thus

\[
D_4(G)\le
(11/4)^b(1241/1970)^{n_1}i(G).
\]

Moreover,

\[
S=6b-3n_1\le-\frac35b
\iff n_1\ge\frac{11}{5}b.
\]

The required constant comparison has exact positive difference

\[
\left(\frac{1970}{1241}\right)^{11}
-\left(\frac{11}{4}\right)^5
=
\frac{44318924453173956742394356955279575309}
{11010056639217875228198988758161040384}.
\]

**Theorem 8: PASS.**

At \(S=0\), the theorem gives the per-block factor

\[
\frac{11}{4}\left(\frac{1241}{1970}\right)^2
=\frac{16940891}{15523600}
=1.091299118761112\ldots.
\]

The manuscript should write \(\approx1.0913\).

### 13.3 Connected zero-surplus computations

Independent results agree with every row at P:248–252.

| \(n\) | \(S\) | \(D_4\) | \(i\) | \(D_4/i\) |
|---:|---:|---:|---:|---:|
| 8 | 0 | 22 | 25 | 0.88 |
| 9 | 0 | 33 | 37 | 0.89189189 |
| 60 | 0 | 22288085248 | 23572728896 | 0.94550297 |
| 76 | 0 | 9818096556800 | 10259387427136 | 0.95698663 |
| 92 | 0 | 4271027223836160 | 4462650792550656 | 0.95706060 |

The 8-vertex example lies outside the stated leaf-attachment hypotheses of Theorem 8 because its leaves are attached to degree-5 endpoints. Its direct count is valid.

I independently extended the same construction to three spacers on each side, obtaining a connected 108-vertex graph with \(S=0\) and

\[
D_4=1857809546942904576,
\]

\[
i=1941160848521610816,
\]

\[
D_4/i=0.9570611051411908\ldots.
\]

This exceeds the reported 92-vertex ratio while remaining below 1.

### 13.4 Unsupported global assertion

P:232 requires correction.

The manuscript establishes the ratio \(22/7\) for \(K_6\) and a conditional block ceiling of \(22/8\) for opened and reattached clique blocks. It supplies no general proof that every other connected graph of surplus 6 has ratio strictly below \(22/7\).

The isolated graph \(K_6-e\) itself has

\[
D_4=14,\qquad i=8.
\]

The count 22 applies when the endpoints have regained their degree-5 caps through outside attachments.

The global extremal statement should be removed, restricted to the proved constructions, or explicitly identified as conjectural.

---

## 14. Additional verifier audit

### 14.1 Counting algorithms

I reviewed all three primary counters and the small-graph counter.

- **Frontier DP, V:86–120.** The remaining-capacity invariant is correct. A selected vertex is forgotten only after its final possible neighbour has been processed.
- **Branching, V:131–186.** Positive-cap selections are tested before extending to independent zero-cap vertices, with their forbidden neighbourhoods removed correctly.
- **Definition enumeration, V:189–199.** Both conditions agree directly with the published definitions.
- **Small-graph enumeration, V:309–334.** Incremental admissibility checks preserve all previously selected vertices' caps.

The canonical augmentation in V:349–367 is justified by deleting a maximum-degree vertex from any candidate graph. The twin pruning preserves equivalence because the relevant transposition is an automorphism within the selected colour class.

I found no counting-algorithm defect affecting the reported results.

### 14.2 Random and named controls

I independently reproduced the deterministic random stream and reconstructed the proposed edges using a separate representation.

All 400 original graphs and all 400 padded graphs satisfied their respective exact bounds.

The padded graphs had at most 22 vertices, so the `<=40` condition at V:609 skipped none of these cases.

Independent leaf-count distribution:

| Leaves | Graphs |
|---:|---:|
| 0 | 23 |
| 2 | 179 |
| 4 | 126 |
| 6 | 55 |
| 8 | 15 |
| 10 | 2 |

All 34 named control entries passed independent subset enumeration. There are only 33 distinct labeled graph inputs because \(K_6-e\) appears twice.

### 14.3 Scope of the verifier

The distinction between mathematical proof and executable verification is mostly handled honestly.

The verifier checks finite arithmetic supporting the infinite argument. It does not prove the induction automatically. The independent reasoning in this audit validates that induction.

The verifier does not directly read the manuscript or the search logs. Future updates could cause the transcribed graph or numerical text to diverge without changing the verifier's output.

For this snapshot, my independent comparisons found no transcription mismatch.

---

## 15. Prior art and novelty

### Confirmed sources

1. [Taletskii, Sbornik: Mathematics 214:11 (2023), 1627–1650](https://doi.org/10.4213/sm9870e) supports the definition, original conjecture, and proved \(k=1,2\) cases.

2. [M. A. Jalil's counterexample repository](https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples) contains the disconnected \(K_{k+2}\sqcup K_2\) family and the connected \(k=6\) example. I independently obtained \(37>33\) for its \(K_8\) graph with two leaves on the same vertex.

3. [Foundation-0/math0 PR 354](https://github.com/Foundation-0/math0/pull/354) reports connected counterexamples for \(k\ge6\), a 19-vertex example for \(k=5\), and an unresolved connected \(k=4\) boundary. Independently reconstructing the indicated 19-vertex ring and pendant-star construction at the appropriate attachment produced \(D_5=1359\), \(i=1245\), as reported.

4. [Foundation-0/math0 PR 352](https://github.com/Foundation-0/math0/pull/352) is consistent with the dominating-set definition and the use of surplus exponents in quantitative comparisons.

### Uncertified matters

The following remain outside what can be certified from the staged package:

- Absolute historical priority for the 61-vertex witness, infinite family, or positive bounds.
- The content of Zenodo record 25031903, which I could not independently retrieve.
- Full validity of the separate computer-assisted \(\{4,5,6\}\) companion proof. I consulted its permitted notation only.
- Whether all described local searches were performed with the stated coverage.
- A literature-wide determination that the connected \(k=4\) question remains open.

I found no earlier connected non-\(K_6\) potential counterexample in the sources examined. That finding supports appropriately qualified novelty language.

The ten-vertex \(k=5\) example is independently valid and smaller than the cited 19-vertex example. Its historical novelty should remain qualified.

---

## 16. Required corrections before release

1. **Rewrite P:186–195.** Explain leaf restoration from the fixed final-degree nonleaf core, distinguish \(D\) from \(A\), and use the correct total surplus change for literal graph attachment.

2. **Remove or qualify P:232.** The uniqueness of \(K_6\) at ratio \(22/7\) and surplus 6 is unproved for arbitrary connected graphs.

3. **Correct numerical presentation.** Mark rounded values as approximate and use the exact \(S=0\) block factor when presenting its decimal expansion.

4. **Strengthen Proposition 7 if desired.** The 78-vertex witness already supplies the stronger upper endpoint \(147972374723/52352153564\).

5. **Qualify the search and reproducibility statements.** Specify that the reported best ratio concerns the tested nonregular examples, and describe 34,050 as validation calls.

6. **Preserve the distinction between independently verified theorems and external search history.** Include the nine-vertex enumeration artifact in a future standalone release if complete package-level reproduction is intended.

---

## 17. Final certification matrix

| Claim | Audit result |
|---|---|
| Snapshot integrity | **PASS** |
| Three-mode deterministic R4 reproduction | **PASS** |
| Zero bare assertions and all validation sites reached | **PASS** |
| Published domination definition | **PASS** |
| Surplus and potential sign conventions | **PASS** |
| Connected \(G_{61}\) witness | **PASS** |
| Connected \(G_{62}\) witness | **PASS** |
| Infinite-family structural formulas | **PASS** |
| Infinite-family exponential lower bound | **PASS** |
| Exact limiting factor | **PASS** |
| Induced-subgraph corollary | **PASS** |
| Complete graph classification for all \(n\ge1\) | **PASS** |
| Average degree at least 8 | **PASS** |
| Maximum-degree bound with exponent \(S/2\) | **PASS** |
| \(\{1,4\}\) leaf bound | **PASS** |
| Leaf-attachment heuristic | **FIX REQUIRED** |
| Disconnected counterexamples for \(k\ge4\) | **PASS** |
| Connected counterexamples for \(k\ge5\) | **PASS** |
| Exhaustive conclusions through nine vertices | **PASS** |
| Necessary repaired-base interval | **PASS** |
| Universal repaired inequality at \(14/5\) | **UNPROVED** |
| Degree-5 block theorem | **PASS** |
| Global \(K_6\) extremality at surplus 6 | **UNPROVED** |
| Connected \(k=4,\ S\le0\Rightarrow D_4\le i\) | **UNRESOLVED** |
| Absolute historical novelty | **UNVERIFIED** |

## Final determination

The package establishes a genuine connected counterexample to the proposed potential bound and a genuine infinite family with unbounded potential. Independent mathematical derivation, exact graph counting, exhaustive small-graph enumeration, and three-mode reproduction all support those conclusions.

The two substantive explanatory defects are repairable without changing the central results. No critical counterexample, recurrence failure, counting discrepancy, or sign error was found in the numbered theorems.

**Final verdict: PASS_WITH_FIXES.**