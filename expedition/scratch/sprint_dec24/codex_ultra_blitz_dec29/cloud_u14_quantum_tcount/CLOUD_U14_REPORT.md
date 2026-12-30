# CLOUD-U14 — Exact synthesis results

**Two benchmark improvements were obtained and verified against the original Feynman circuits, with zero additional qubits.**

| Benchmark | Qubits | Published same-width comparison | Certified T-count | T-depth | Reduction |
|---|---:|---:|---:|---:|---:|
| `qcla_adder_10` | 36 | 131 | **90** | 25 | **31.30%** |
| `qcla_com_7` | 24 | 91 | **67** | 27 | **26.37%** |
| `mod5_4` | 5 | 7 | **7** | 3 | Tie |

The 90-T result also improves on the 107-T result I found in the expanded, 61-qubit benchmark tables.

**I cannot establish absolute world-record priority.** These are improvements over the published results I located in the live audit. The distinction matters because the literature uses several inequivalent ancilla and measurement models.

There is also an independent mathematical result below. An explicit ten-variable symmetric binary tensor has **exact rank 23 and ancilla-free T-depth 3**, with a coding-theoretic lower-bound proof.

The environment's filesystem was read-only. I compiled and executed the C99 engine using anonymous memory-backed files and ran the Python verifier in three fresh processes. All sources, circuit definitions, certificates and reproducibility data are included below.

---

# 1. Live benchmark audit

## 1.1 Sources

The audit used the following primary sources.

| ID | Source |
|---|---|
| F | [Feynman benchmark repository, pinned revision cbf70f6](https://github.com/meamy/feynman/tree/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks/qc) |
| P | [Kissinger and van de Wetering, PyZX, arXiv:1903.10477](https://arxiv.org/abs/1903.10477), Table 1 |
| S | [de Beaudrap, Bian and Wang, STOMP/PHAGE, arXiv:2004.05164](https://arxiv.org/abs/2004.05164), Table 1 |
| A | [Ruiz et al., AlphaTensor-Quantum, arXiv:2402.14396](https://arxiv.org/abs/2402.14396), Table 2, published in *Nature Machine Intelligence* |
| V | [Vandaele, FastTODD, arXiv:2407.08695](https://arxiv.org/abs/2407.08695), Tables 1–3 |
| K | [arXiv:2602.15285](https://arxiv.org/abs/2602.15285), Table 1 |
| E | [VarTODD + GigaEvo, arXiv:2603.29894](https://arxiv.org/abs/2603.29894), Tables I–II |
| I | [Mazumder, Exact T-counts of CCZ layers from an isotropy bound, arXiv:2610.01024v3](https://arxiv.org/abs/2610.01024), Appendix C |
| L | [Reed–Muller LNS post-optimization, arXiv:2612.03497](https://arxiv.org/abs/2612.03497), Table 2 |
| G | [Wang and Cong, GTO, arXiv:2612.06602](https://arxiv.org/abs/2612.06602), Table I |

The newer arXiv entries are reported as preprints where applicable. I have not assumed peer review.

## 1.2 Comparison conventions

- **N1** means an exact improvement over the relevant published comparison located in this audit.
- **N0** means a tie, an unsuccessful search or insufficient evidence of improvement.
- **—** means no new certified circuit is submitted.
- `h` counts additional Hadamard-gadget wires in the relevant expanded comparison.
- `FT0` denotes FastTODD with no additional wires.
- `FT+h` denotes the expanded FastTODD result.
- `GTO` denotes the original-width GTO comparison.
- AlphaTensor figures use its ordinary T-count column. Its discounted Toffoli/CS factory-cost metric is excluded.

Original-width benchmark circuits can themselves contain workspace wires. Every submitted circuit preserves the complete input-output unitary on these wires, including arbitrary initial workspace states.

## 1.3 Leaderboard

| Circuit | n | h | AlphaTensor | FT0 | FT+h | GTO | Other expanded result | CLOUD-U14 |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| mod5_4 | 5 | 0 | 7 | — | 7 | — | 7 | **7 N0** |
| tof_3 | 5 | 2 | 13 | 15 | 13 | 15 | 13 | — |
| tof_4 | 7 | 4 | 19 | 23 | 19 | 23 | 19 | — |
| tof_5 | 9 | 6 | 25 | 31 | 25 | 31 | 25 | — |
| tof_10 | 19 | 16 | 55 | 71 | 55 | 71 | 55 | — |
| barenco_tof_3 | 5 | 3 | 13 | 16 | 13 | 16 | 13 | — |
| barenco_tof_4 | 7 | 7 | 23 | 28 | 23 | 24 | 23 | — |
| barenco_tof_5 | 9 | 11 | 33 | 40 | 33 | 32 | 33 | — |
| barenco_tof_10 | 19 | 31 | 83 | 100 | 83 | 72 | 83 | — |
| csla_mux_3 | 15 | 6 | 39 | 49 | 39 | 40 | 39 | — |
| rc_adder_6 | 14 | 10 | 37 | 47 | 37 | 47 | 37 | — |
| **qcla_adder_10** | **36** | **25** | 135* | 161 | 109 | 131 | 107 | **90 N1** |
| **qcla_com_7** | **24** | **18** | 59 | 95 | 59 | 91 | 59 | **67 N1, same width** |
| qcla_mod_7 | 26 | 58 | 199* | 237 | 159 | 204 | 153 | — |
| ham15-low | 17 | 29 | 73 | 94 | 77 | 93 | 73 | — |
| ham15-med | 17 | 54 | 156* | 212 | 137 | 193 | 135 | — |
| ham15-high | 20 | 331 | 773* | 1019 | 643 | 936 | 631 | — |
| hwb6 | 7 | 20 | 51 | 75 | 51 | 66 | 51 | N0 |
| grover_5 | 9 | 68 | 152* | 166 | 143 | 154 | 143 | — |
| mod_mult_55 | 9 | 3 | 17 | 28 | 17 | 20 | 17 | — |
| mod_red_21 | 11 | 17 | 51 | 73 | 51 | 64 | 51 | — |
| vbe_adder_3 | 10 | 4 | 19 | 24 | 19 | 23 | 19 | — |
| qft_4 | 5 | 38 | 53 | 66 | 53 | 64 | 53 | — |

Sources A, V, E, K, G and L. Asterisks denote AlphaTensor's split-circuit treatment. The corresponding `h` is the FastTODD configuration, which can differ from AlphaTensor's configuration.

The Feynman paths tested for `tof_6` through `tof_9` and `barenco_tof_6` through `barenco_tof_9` returned HTTP 404. I did not invent benchmark numbers for them.

### Published finite-field benchmark figures

For completeness, these are historical comparison figures from V, Table 3, and E, Table I. They are included as literature data only. I did not pursue Shor-specific or binary-field cryptanalytic optimization.

| \(m\) | Qubits | AlphaTensor | Direct FastTODD, V | VarTODD+GigaEvo, lowest cited column |
|---:|---:|---:|---:|---:|
| 4 | 12 | 39 | 49 | 39 |
| 5 | 15 | 59 | 81 | 49 |
| 6 | 18 | 77 | 113 | 77 |
| 7 | 21 | 104 | 155 | 101 |
| 8 | 24 | 123 | 205 | 123 |
| 9 | 27 | 161 | 257 | 139 |
| 10 | 30 | 196 | 315 | 157 |
| 16 | 48 | — | 797 | 383 |

These figures do not establish present-day optimality.

---

# 2. The two benchmark improvements

## 2.1 Exact reference inputs

I fetched the following files at the pinned Feynman revision and checked their gate-by-gate conversion into the compact reference representation in the verifier.

| File | SHA-256 |
|---|---|
| `qcla_adder_10.qc` | `a52d55356226f622962c7556cec0d8b4fedb0dabb7c0804e221fd752a8354bdb` |
| `qcla_com_7.qc` | `5665bb5381f1af582a3d667a23f6719ba0acc3835f28f6404389b50e3f44c4e6` |
| `mod5_4.qc` | `40bb75955526922fb348421a151119e6284739872492a260b9acf39f2dedf0d4` |

The exact raw inputs remain recoverable at [the pinned benchmark directory](https://github.com/meamy/feynman/tree/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks/qc).

The verifier embeds equivalent complete reference gate sequences, so verification requires no network access.

## 2.2 Algebraic simplification

A central observation is that the QCLA circuits admit a substantially smaller nonlinear realization when their carry equations are simplified before phase-polynomial synthesis.

Let

\[
s_i=a_i\oplus b_i.
\]

The majority identity is

\[
a_i b_i\oplus s_i r
=
a_i\oplus (a_i\oplus r)s_i.
\]

Consequently, a carry update containing two products can be expressed using a single nonlinear product and Clifford operations.

The lookahead structure admits further cancellations. For example, with arbitrary incoming workspace bits \(D,C\),

\[
\begin{aligned}
u&=D\oplus a_2b_2,\\
v&=C\oplus s_2s_3,\\
w'&=w\oplus a_3b_3\oplus us_3\oplus rv.
\end{aligned}
\]

Substitution gives

\[
w'
=
w\oplus a_3b_3
\oplus (D\oplus a_2b_2\oplus rs_2)s_3
\oplus rC.
\]

The parenthesized expression is precisely the updated preceding carry. The final \(rC\) term must be retained for arbitrary workspace input.

This is important for exact unitarity. Dropping it would generally give an incorrect full-width circuit.

### Resulting nonlinear structure

For `qcla_adder_10`, the simplified carry updates require:

- Six single-product targets.
- Three two-product targets.
- One three-product target.

The exact phase synthesis costs are respectively 7, 11 and 15 T gates.

\[
\boxed{6(7)+3(11)+15=90.}
\]

For `qcla_com_7`, there are four single-product and two double-product compute stages, their inverses, and one exact two-product output stage.

The compute/uncompute operations can use relative-phase implementations because their additional phases cancel exactly.

\[
\boxed{2[4(4)+2(6)]+11=67.}
\]

Two particularly consequential details from the original files were preserved.

1. `qcla_adder_10` ends with `tof b9 c8`, including its literal choice of target.
2. `qcla_com_7` contains an additional Hadamard on `c5`. The replacement places the corresponding Hadamard at the input.

The exact verifier checks both details.

## 2.3 Certified resource counts

| Property | qcla_adder_10 | qcla_com_7 | mod5_4 |
|---|---:|---:|---:|
| Original wires | 36 | 24 | 5 |
| Additional wires | 0 | 0 | 0 |
| Measurements | 0 | 0 | 0 |
| T or T† | **90** | **67** | **7** |
| CNOT | 238 | 203 | 16 |
| Achieved T-depth | 25 | 27 | 3 |
| Output ANF terms, summed | 8,522 | 4,155 | 14 |
| Exact symbolic verification | PASS | PASS | PASS |
| Full integer matrix verification | Width exceeds 12 | Width exceeds 12 | PASS |

The T-depth figures are achieved depths of the submitted gate schedules. I have not proved their global minimality.

The transformation trades some of the lookahead circuit's parallelism for fewer non-Clifford gates. It does not establish an overall spacetime-volume record.

---

# 3. Exact parity-vector certificates

The benchmark circuits contain internal Hadamards. A single global CNOT linear map and a single \(\mathbb Z_8\) phase polynomial do not describe their full action.

The certification therefore uses an exact decomposition into Hadamard-delimited phase-polynomial blocks, followed by symbolic composition.

For each signed integer \(a\), define the parity column

\[
v(a)_i=\left(\left|a\right|\gg i\right)\mathbin{\&}1.
\]

A positive value means T and a negative value means T†. The first argument of a gate occupies bit zero.

The following are the complete local parity-vector matrices in column-packed form.

```text
fan(a,b,z)
[-6,-5,7,1,2,4,-3]

duo(a,b,c,d,z)
[-18,-25,-21,29,19,9,5,-13,2,16,-3]

tri(a,b,c,d,e,f,z)
[-73,-69,77,-98,-82,114,67,9,5,-13,34,18,-50,64,-3]

rel(a,b,z)
[-6,-5,7,4]

pair(a,b,c,d,z)
[-18,-25,-21,29,19,16]

back(a,b,z)
[-4,6,5,-7]

undo(a,b,c,d,z)
[-16,18,25,21,-29,-19]
```

Together with the ordered gate invocations in Section 6, these specify every parity column of both winning circuits, including its wire embedding and coefficient.

For example, the unsigned `fan` matrix is

\[
M_{\rm fan}=
\begin{pmatrix}
0&1&1&1&0&0&1\\
1&0&1&0&1&0&1\\
1&1&1&0&0&1&0
\end{pmatrix}.
\]

Its coefficient vector is

\[
(-1,-1,1,1,1,1,-1)\pmod8.
\]

Writing \(P_M\) for the signed parity polynomial, the exact block identities are

\[
\begin{aligned}
P_{\rm fan}&=4zab,\\
P_{\rm duo}&=4z(ab\oplus cd),\\
P_{\rm tri}&=4z(ab\oplus cd\oplus ef).
\end{aligned}
\]

All equalities are modulo eight.

For relative-phase blocks,

\[
P_{\rm rel}=4zab-2ab.
\]

The corresponding inverse cancels the residual phase. The verifier derives and checks the residual polynomial of `pair` in exactly the same way.

Each phase block has identity outgoing CNOT linear map.

## 3.1 Exact expansion rule

For every parity mask \(v\),

\[
\ell_v(x)
=
\sum_i v_ix_i
-2\sum_{i<j}v_iv_jx_ix_j
+4\sum_{i<j<k}v_iv_jv_kx_ix_jx_k
\pmod8.
\]

Higher-order terms vanish modulo eight.

The verifier accumulates all three coefficient orders without floating-point arithmetic. It also reconstructs each gate's parity matrix independently from the CNOT network.

---

# 4. Exact lower-bound result

## 4.1 An explicit ten-variable tensor of rank 23

Consider the following 23 nonzero masks in \(\mathbb F_2^{10}\).

```text
87 175 229 351 383 450 511 559 626 703 767 787
825 909 920 972 998 1015 1017 1019 1020 1022 1023
```

Define

\[
S=\sum_{v\in V}v^{\otimes3}.
\]

I obtain

\[
\boxed{\operatorname{srank}_{\mathbb F_2}(S)=23.}
\]

This is an explicit mathematical result from the present investigation. Publication priority remains unverified.

### Upper bound

The displayed list gives the rank-23 decomposition directly.

A partition into three independent batches is

```text
Layer 1
998 703 972 1015 450 767 1022 909

Layer 2
1023 87 1017 920 626 1020 351 1019

Layer 3
229 175 511 383 825 787 559
```

Their respective binary ranks are 8, 8 and 7.

Each batch can be incorporated into an invertible linear basis and executed as a parallel T layer. The ancilla-free T-depth is therefore at most three.

### Contraction certificate

Define

\[
S_x=\sum_{\substack{v\in V\\x\cdot v=1}}vv^\top.
\]

Direct exact enumeration gives

| Contraction rank | Number of nonzero directions |
|---:|---:|
| 4 | 15 |
| 6 | 360 |
| 8 | 648 |
| Total | 1,023 |

Furthermore,

\[
\sum_{v\in V}vv^\top=0.
\]

The verifier checks all these claims.

### Lower-bound proof

Assume a decomposition with \(r\le22\) columns exists.

Cancel duplicate columns, remove zero columns and append one zero column if necessary to obtain even length \(m\le22\).

Let \(G\) be the ten coordinate rows of this decomposition. Form the binary code

\[
C=\operatorname{span}\{G_1,\ldots,G_{10},\mathbf1\}.
\]

The vanishing repeated-index signature implies that this code is self-orthogonal.

The contraction histogram shows that the radical of the tensor is trivial. Thus the ten coordinate rows are independent, and no nonzero combination can equal the all-ones vector. Consequently,

\[
\dim C=11.
\]

Self-orthogonality forces \(m\ge22\). Hence \(m=22\) and \(C\) is self-dual.

Consider a nonconstant word \(c\in C\) of weight \(w\). Its associated contraction is a Gram matrix supported on those \(w\) positions. Self-orthogonality puts the restricted rows in the even-weight subspace, whose restricted dot product has rank \(w-2\) for even \(w\).

Therefore

\[
\operatorname{rank}(S_x)\le w-2.
\]

Every nonzero contraction has rank at least four. The minimum distance of \(C\) is consequently at least six.

Let the weight distribution at weights 6, 8 and 10 be \(a,b,c\). Complementation gives equal multiplicities at weights 16, 14 and 12.

The zero word and all-ones word account for the other two words.

The code has \(2^{11}\) words, so

\[
a+b+c=1023.
\]

Since the code is self-dual with minimum distance at least six, the second and fourth MacWilliams equations give

\[
231+39a+7b-9c=0
\]

and

\[
7315-45a-77b+35c=0.
\]

Solving yields

\[
(a,b,c)=(77,330,616).
\]

Thus the code contains 77 weight-six words.

No two such words are complements. They correspond to 77 distinct nonzero directions with contraction rank at most four.

The explicit tensor has only 15 such directions.

This is a contradiction.

Therefore

\[
\boxed{r\ge23}.
\]

Combined with the explicit decomposition,

\[
\boxed{r=23}.
\]

The width-ten T-depth bound follows immediately:

\[
D_T\ge\left\lceil\frac{23}{10}\right\rceil=3.
\]

The independent batches attain it.

## 4.2 A family of cycle constructions

For \(m\ge4\), consider the loose CCZ cycle

\[
F_m=\sum_{i=0}^{m-1}q_ip_ip_{i+1},
\qquad p_m=p_0.
\]

The signed affine-cube construction in the verifier realizes \(4m+3\) T gates.

| Blocks | Variables | Independent CCZ compilation | Constructed T-count |
|---:|---:|---:|---:|
| 4 | 8 | 28 | 19 |
| 5 | 10 | 35 | 23 |
| 6 | 12 | 42 | 27 |
| 7 | 14 | 49 | 31 |

Let \(P_i,Q_i\) denote the corresponding coordinate vectors.

For \(i<m-1\), take the affine cube with offset

\[
y_i=P_1+\sum_{j<i}Q_j
\]

and generators \(P_i,P_{i+1},Q_i\).

For the last cube use offset \(P_1\), generators \(P_{m-1},P_0,Q_{m-1}\), and reverse the signs.

Within each cube, assign signs according to the parity of the generator-selection mask.

Each signed cube realizes its desired CCZ phase exactly. Adjacent overlaps cancel, giving the stated counts.

For \(m=4\), a complete signed certificate is

```text
1 10 -11 -17 19 20 -22 48 -52 -58 62
-114 118 122 -126 130 -131 -138 139
```

The C engine independently reaches ranks 19 and 23 from the four- and five-cycle starting decompositions.

The precise relationship between these constructions and the general sharing-floor dichotomy in Conjecture 43 of source I warrants further investigation. I am treating the general-cycle formula here as a certified upper bound. The rank-23 theorem in Section 4.1 has its own complete lower-bound argument.

---

# 5. Complete compiled C99 search engine

**Filename `cloud_u14.c`**

The engine implements:

- Packed binary symmetric-tensor signatures.
- Third-order-preserving column-shift searches.
- Duplicate cancellation.
- Exact binary nullspace calculation.
- Projected two-row binary basis reduction.
- Reed–Muller affine four-flat moves.
- Simulated annealing and tabu memory.
- A deterministic cyclic construction.
- A separate clean-ancilla AND/CZ branch check.

The search is bounded to twelve variables and 62 active parity columns. It is an experimental small-block synthesis engine. The two QCLA improvements came from the algebraic carry rewrite and subsequent exact block synthesis. They were not produced by an exhaustive whole-circuit tensor search.

The binary reduction is a two-row projected Hamming reduction. I have not established equivalence to every published binary-LLL or FastTODD implementation.

```c
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef uint64_t U;
typedef struct {int r; U a[80];} Set;
#define B(i) (UINT64_C(1)<<(i))
static U seed=14;
static unsigned tests,steps,flats,escapes;
static U rng(void){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;}
static int wt(U x){return __builtin_popcountll(x);}
static void flip(Set *s,U x){
    if(!x)return;
    for(int i=0;i<s->r;i++)if(s->a[i]==x){
        s->a[i]=s->a[--s->r];return;
    }
    if(s->r==80)abort();
    s->a[s->r++]=x;
}
static void cube(Set *s,U y,U a,U b,U c){
    for(int i=0;i<8;i++)flip(s,y^((i&1)?a:0)^((i&2)?b:0)^((i&4)?c:0));
}
static U rows(Set s,U m){
    U r=0;
    for(int i=0;i<s.r;i++)if((s.a[i]&m)==m)r|=B(i);
    return r;
}
static void cert(Set a,Set b,int n){
    for(U m=1;m<B(n);m++)if(wt(m)<=3 && (wt(rows(a,m)^rows(b,m))&1))abort();
}
static int nullspace(Set s,int n,U z,U *v){
    U a[12]={0},b[12],p[64]={0};
    s.a[s.r++]=0;
    for(int i=0;i<n;i++){
        a[i]=rows(s,B(i));
        b[i]=a[i]^((z&B(i))?B(s.r)-1:0);
    }
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){
        U x=(a[i]&a[j]&a[k])^(b[i]&b[j]&b[k]);
        while(x){
            int t=__builtin_ctzll(x);
            if(!p[t]){p[t]=x;break;}
            x^=p[t];
        }
    }
    int h=0;
    for(int j=0;j<s.r;j++)if(!p[j]){
        U x=B(j);
        for(int i=j-1;i>=0;i--)if(wt(x&p[i])&1)x|=B(i);
        v[h++]=x;
    }
    /* Project off earlier support. Reduce two-row blocks over F2. */
    U used[65]={0};
    for(int i=0;i+1<h;){
        U mask=~used[i],x=v[i],y=v[i+1];
        int a=wt(x&mask),c=wt((x^y)&mask),b=wt(y&mask);
        if(!a||!b||!c)abort();
        if(b<a||c<a){
            v[i]=b<=c?y:x^y;v[i+1]=x;
            if(i)i--;
        }else{
            if(c<b)v[i+1]^=x;
            used[i+1]=used[i]|x;i++;
        }
    }
    return h;
}
static Set todd(Set s,int n){
    Set best=s;
    unsigned char seen[4096]={0};
    for(int i=0;i<s.r;i++)for(int j=0;j<=i;j++){
        U z=s.a[i]^(j==i?0:s.a[j]),v[64];
        if(seen[z])continue;
        seen[z]=1; tests++;
        int h=nullspace(s,n,z,v);
        for(int l=0;l<h;l++){
            U y=v[l];Set t={0};
            for(int k=0;k<=s.r;k++)
                flip(&t,(k==s.r?0:s.a[k])^((y&B(k))?z:0));
            if(t.r<best.r)best=t;
        }
    }
    return best;
}
static U hash(Set s){
    U h=0;
    for(int i=0;i<s.r;i++){
        U x=s.a[i]*UINT64_C(0x9e3779b97f4a7c15);
        h^=x^(x>>17)*x;
    }
    return h;
}
static void run(Set in,int n,int goal){
    if(n>12||in.r>62)abort();
    Set s=in,best=s;
    U tabu[32]={0};
    tests=steps=flats=escapes=0;
    for(int t=0;t<2048&&best.r>goal;t++){
        Set u=todd(s,n);
        steps++;
        if(u.r>=s.r){
            if(!s.r)break;
            U y=s.a[rng()%s.r],d[4];
            for(int k=0;k<4;k++)d[k]=y^s.a[rng()%s.r];
            cube(&u,y,d[0],d[1],d[2]);
            cube(&u,y^d[3],d[0],d[1],d[2]);
            flats++;
            if(u.r>62||u.r>best.r+9)continue;
            U h=hash(u);int hit=h==hash(s);
            for(int i=0;i<32;i++)hit|=tabu[i]==h;
            if(hit)continue;
            double T=2.5-2.2*(t%128)/128.;
            if(u.r>s.r && (rng()>>11)*0x1p-53>exp((s.r-u.r)/T))continue;
            escapes++;
        }
        tabu[t%32]=hash(s);s=u;
        if(s.r<best.r)best=s;
        if(t%128==127)s=best;
    }
    cert(in,best,n);
    printf("%d %d->%d steps=%u systems=%u flats=%u accepted=%u\n",
           n,in.r,best.r,steps,tests,flats,escapes);
    for(int i=0;i<best.r;i++)printf("%u ",(unsigned)best.a[i]);
    puts("");
}
/* Ancilla-assisted option: implement a product XOR via clean AND,
   copy, X measurement and a CZ for outcome 1. Check both branches. */
static void gadget(void){
    for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int m=0;m<2;m++){
        for(int z=0;z<2;z++){
            int p=z-(z^a)-(z^b)+(z^a^b);
            if((p+2*a*b-4*z*a*b)%8)abort();
        }
        int y=a*b;
        if((-2*a*b+2*y+4*m*y+4*m*a*b)%8)abort();
    }
    puts("AND-CZ 4T both branches OK");
}
int main(void){
    gadget();
    for(int k=1;k<=3;k++){
        Set s={0};
        for(int i=0;i<k;i++)cube(&s,0,B(2*i),B(2*i+1),B(2*k));
        run(s,2*k+1,4*k+3);
    }
    for(int m=4;m<=5;m++){
        Set s={0},w={0}; U y=0;
        for(int i=0;i<m;i++){
            U a=B(i),b=B((i+1)%m),c=B(i+m);
            cube(&s,0,a,b,c);
            cube(&w,B(1)^(i==m-1?0:y),a,b,c);
            y^=c;
        }
        cert(s,w,2*m);
        printf("cycle %d splice=%d\n",m,w.r);
        run(s,2*m,4*m+3);
    }
    return 0;
}
```

## 5.1 Compilation

On an ordinary writable Linux installation:

```bash
gcc -std=c99 -O3 -march=native -Wall -Wextra \
    cloud_u14.c -lm -o cloud_u14
./cloud_u14
```

Actual compiler used:

```text
gcc (Debian 14.2.0-19) 14.2.0
```

The read-only environment required GCC's `-pipe` option and an in-memory object and executable. The source was compiled at `-O3 -march=native`.

## 5.2 Verbatim search telemetry

```text
AND-CZ 4T both branches OK
3 7->7 steps=0 systems=0 flats=0 accepted=0
1 2 3 4 5 6 7 
5 12->11 steps=1 systems=31 flats=0 accepted=0
2 3 13 16 18 19 5 9 21 25 29 
7 19->15 steps=1 systems=73 flats=0 accepted=0
14 15 72 79 78 4 8 68 29 45 61 64 93 109 125 
cycle 4 splice=19
8 20->19 steps=1 systems=139 flats=0 accepted=0
91 75 88 89 90 110 78 104 106 108 4 12 8 68 65 200 192 201 193 
cycle 5 splice=23
10 25->23 steps=45 systems=11020 flats=41 accepted=3
132 75 104 105 14 78 73 10 874 128 4 140 619 136 626 882 122 610 866 76 123 635 890 
```

The printed C search decompositions certify binary signature equality. The Python verifier below certifies the complete signed phase polynomials of the submitted benchmark implementations.

C99 source SHA-256:

```text
92b4097301e411296f8bac192268f0d275e2ea1731bd9649f95ba16e6aa7a23c
```

---

# 6. Complete OpenQASM certificates and standalone verifier

**Filename `verify_cloud_u14.py`**

The complete OpenQASM 2.0 source is embedded verbatim in the Python file.

- `lib + program[0]` is `qcla_adder_10.qasm`.
- `lib + program[1]` is `qcla_com_7.qasm`.
- `lib + program[2]` is `mod5_4.qasm`.

The common gate definitions are shared to avoid duplicating the same implementation three times. Every gate invocation is present.

The compact original reference format uses base-36 wire indices in the `.v` ordering of each Feynman input.

- One digit denotes H.
- `!` followed by a digit denotes X.
- Two digits denote CNOT.
- Three digits denote CCZ.

Both `Z` and `Zd` with three arguments in the original QC files represent the same self-inverse CCZ operation.

The verifier uses only Python's standard library and integer arithmetic. It contains zero bare `assert` statements.

```python
from hashlib import sha256
from itertools import combinations
from collections import Counter
import re
def check(ok):
    if not ok: raise ValueError("certificate mismatch")
def sha(s): return sha256(s.encode()).hexdigest()
lib="""OPENQASM 2.0;
include "qelib1.inc";
gate mix a,b,z { cx a,z; cx b,z; cx z,a; cx z,b; }
gate unmix a,b,z { cx z,b; cx z,a; cx b,z; cx a,z; }
gate neg a,b,z { tdg a; tdg b; t z; }
gate pos a,b,z { t a; t b; tdg z; }
gate low a,b,z { mix a,b,z; neg a,b,z; unmix a,b,z; }
gate mid a,b,c,d,z { mix a,b,z; mix c,d,b; tdg a; neg c,d,b; t z; unmix c,d,b; unmix a,b,z; }
gate tail a,b { cx a,b; tdg b; cx a,b; }
gate fan a,b,z { h z; low a,b,z; t a; t b; t z; tail a,b; h z; }
gate duo a,b,c,d,z { h z; mid a,b,c,d,z; mix c,d,a; pos c,d,a; t b; t z; unmix c,d,a; tail a,b; h z; }
gate tri a,b,c,d,e,f,z { h z; mix a,b,z; mix c,d,b; mix e,f,a; neg c,d,b; neg e,f,a; t z; unmix e,f,a; unmix c,d,b; unmix a,b,z; mix c,d,a; mix e,f,b; pos c,d,a; pos e,f,b; t z; unmix e,f,b; unmix c,d,a; tail a,b; h z; }
gate rel a,b,z { h z; low a,b,z; t z; h z; }
gate pair a,b,c,d,z { h z; mid a,b,c,d,z; t z; h z; }
gate back a,b,z { h z; tdg z; mix a,b,z; pos a,b,z; unmix a,b,z; h z; }
gate undo a,b,c,d,z { h z; tdg z; mix a,b,z; mix c,d,b; t a; pos c,d,b; tdg z; unmix c,d,b; unmix a,b,z; h z; }
"""
src=["2 5 8 9 c f g j k n o r u v y 012 345 679 abc deg hik lmo pqr stv wxy 34 67 ab de hi lm pq st wx 7b8 eif mqn txu 2 8 9 f g n o u v 245 9bc gik oqr vxy fnj 5 j k 58c knr c k cjr cfk r k 9 g o v j 579 ceg kmo rtv ruy fnj 8 f n u 7b8 eif mqn txu 9 g o v y j 8 f n u 1z 42 75 b9 ec ig mk qo tr xu 0z 34 67 ab de hi lm pq st wx",
     "!0 !3 !6 !a !d !h !l 2 5 8 9 c f g j k n 012 345 679 abc deg hik lmn 34 67 ab de hi lm 7b8 eif 2 8 9 f g j fmj 245 9bc gik 5 j k 58c kmn c cjn c j k 58c 9bc gik fmj 5 245 2 8 9 f g 7b8 eif 34 67 ab de hi lm 012 345 679 abc deg hik 2 5 8 9 c f g j k n !0 !3 !6 !a !d !h !l !n",
     "!4 4 034 234 4 34 4 124 4 24 4 014 4 14 04"]
program=["""qreg q[36];
cx q[0],q[1]; cx q[0],q[2]; fan q[0],q[1],q[2]; cx q[3],q[4]; cx q[3],q[5];
cx q[2],q[3]; fan q[3],q[4],q[5]; cx q[2],q[3]; cx q[6],q[7]; cx q[6],q[9];
cx q[5],q[6]; fan q[6],q[7],q[9]; cx q[5],q[6]; cx q[10],q[11]; cx q[10],q[12];
cx q[9],q[10]; duo q[10],q[11],q[5],q[8],q[12]; cx q[9],q[10]; cx q[13],q[14]; cx q[13],q[16];
cx q[12],q[13]; fan q[13],q[14],q[16]; cx q[12],q[13]; cx q[17],q[18]; cx q[17],q[20];
cx q[16],q[17]; duo q[17],q[18],q[12],q[15],q[20]; cx q[16],q[17]; cx q[21],q[22]; cx q[21],q[24];
cx q[20],q[21]; fan q[21],q[22],q[24]; cx q[20],q[21]; cx q[25],q[26]; cx q[25],q[27];
cx q[24],q[25]; tri q[25],q[26],q[20],q[23],q[12],q[19],q[27]; cx q[24],q[25]; cx q[28],q[29]; cx q[28],q[31];
cx q[27],q[28]; fan q[28],q[29],q[31]; cx q[27],q[28]; cx q[32],q[33]; cx q[32],q[34];
cx q[31],q[32]; duo q[32],q[33],q[27],q[30],q[34]; cx q[31],q[32]; cx q[1],q[35]; cx q[4],q[2];
cx q[7],q[5]; cx q[11],q[9]; cx q[14],q[12]; cx q[18],q[16]; cx q[22],q[20];
cx q[26],q[24]; cx q[29],q[27]; cx q[33],q[30]; cx q[0],q[1]; cx q[3],q[4];
cx q[6],q[7]; cx q[10],q[11]; cx q[13],q[14]; cx q[17],q[18]; cx q[21],q[22];
cx q[25],q[26]; cx q[28],q[29]; cx q[32],q[33];
""","""qreg q[24];
h q[19];
x q[0]; x q[3]; x q[6]; x q[10]; x q[13];
x q[17]; x q[21]; cx q[0],q[1]; cx q[0],q[2]; rel q[0],q[1],q[2];
cx q[3],q[4]; cx q[3],q[5]; cx q[2],q[3]; rel q[3],q[4],q[5]; cx q[2],q[3];
cx q[6],q[7]; cx q[6],q[9]; cx q[5],q[6]; rel q[6],q[7],q[9]; cx q[5],q[6];
cx q[10],q[11]; cx q[10],q[12]; cx q[9],q[10]; pair q[10],q[11],q[5],q[8],q[12]; cx q[9],q[10];
cx q[13],q[14]; cx q[13],q[16]; cx q[12],q[13]; rel q[13],q[14],q[16]; cx q[12],q[13];
cx q[17],q[18]; cx q[17],q[20]; cx q[16],q[17]; pair q[17],q[18],q[12],q[15],q[20]; cx q[16],q[17];
cx q[21],q[22]; cx q[21],q[23]; cx q[20],q[21]; duo q[21],q[22],q[12],q[19],q[23]; cx q[20],q[21];
cx q[21],q[22]; cx q[16],q[17]; undo q[17],q[18],q[12],q[15],q[20]; cx q[16],q[17]; cx q[17],q[20];
cx q[17],q[18]; cx q[12],q[13]; back q[13],q[14],q[16]; cx q[12],q[13]; cx q[13],q[16];
cx q[13],q[14]; cx q[9],q[10]; undo q[10],q[11],q[5],q[8],q[12]; cx q[9],q[10]; cx q[10],q[12];
cx q[10],q[11]; cx q[5],q[6]; back q[6],q[7],q[9]; cx q[5],q[6]; cx q[6],q[9];
cx q[6],q[7]; cx q[2],q[3]; back q[3],q[4],q[5]; cx q[2],q[3]; cx q[3],q[5];
cx q[3],q[4]; back q[0],q[1],q[2]; cx q[0],q[2]; cx q[0],q[1]; x q[0];
x q[3]; x q[6]; x q[10]; x q[13]; x q[17];
x q[21]; x q[23];
""","""qreg q[5];
x q[4]; cx q[2],q[0]; cx q[3],q[1]; fan q[0],q[1],q[4]; cx q[0],q[4];
cx q[1],q[4]; cx q[3],q[1]; cx q[2],q[0];
"""]
def calls(s):
    a=s.strip().split(';')
    check(a.pop()=='')
    for l in a:
        g,w=l.split()
        yield g,w.split(',')

def parse(L):
    head='OPENQASM 2.0;\ninclude "qelib1.inc";\n'
    check(L.startswith(head))
    d={}
    for line in L[len(head):].splitlines():
        h,b=line.split('{')
        gate,k,w=h.split()
        check(gate=='gate' and b.endswith('}') and k not in d)
        names=w.split(',')
        flat=[]
        for g,v in calls(b[:-1]):
            q=[names.index(x) for x in v]
            if g in d:
                ar,sub=d[g]
                check(ar==len(q))
                flat.extend((op,[q[i] for i in a]) for op,a in sub)
            else:
                check(g in ['t','tdg','cx','h'] and len(q)==1+(g=='cx'))
                flat.append((g,q))
        d[k]=len(names),flat
    return d

def poly(masks):
    c=Counter()
    for a in masks:
        bits=[1<<i for i in range(abs(a).bit_length()) if abs(a)>>i&1]
        for j in (1,2,3):
            for I in combinations(bits,j):
                c[sum(I)]+=(-2)**(j-1)*(1 if a>0 else -1)
    return {i:x%8 for i,x in c.items() if x%8}

cols={'fan':[-6,-5,7,1,2,4,-3],
      'duo':[-18,-25,-21,29,19,9,5,-13,2,16,-3],
      'tri':[-73,-69,77,-98,-82,114,67,9,5,-13,34,18,-50,64,-3],
      'rel':[-6,-5,7,4],'pair':[-18,-25,-21,29,19,16]}
for g,h in [('back','rel'),('undo','pair')]:
    cols[g]=[-cols[h][-1]]+[-x for x in cols[h][:-1]]
def block(g,d):
    n,ops=d[g]
    z=n-1
    check(ops[0]==ops[-1]==('h',[z]))
    v=[1<<i for i in range(n)]
    m=[]
    for op,q in ops[1:-1]:
        if op=='cx': v[q[1]]^=v[q[0]]
        else:
            check(op in ('t','tdg'))
            m.append(v[q[0]]*(1 if op=='t' else -1))
    check(v==[1<<i for i in range(n)] and m==cols[g])
    p=poly(m)
    t=1<<z
    check({a:b for a,b in p.items() if a&t}==
          {t|(3<<j):4 for j in range(0,z,2)})
    if g in ('fan','duo','tri'): check(all(a&t for a in p))
    for x,r in enumerate(simulate(n,ops)):
        f=sum((x>>j&3)==3 for j in range(0,z,2))%2
        e=sum(b for a,b in p.items() if not a&t and x&a==a)%8
        check(r=={(x^(t*f),e%4):1 if e<4 else -1})
    return p

def raw(s):
    for u in s.split():
        q=[int(x,36) for x in u.lstrip('!')]
        yield 'x' if u.startswith('!') else ['','h','cx','ccz'][len(q)],q
def start(n): return [frozenset([1<<i]) for i in range(n)]
def step(v,q):
    for i in range(0,len(q)-1,2):
        r=set()
        for a in v[q[i]]:
            for b in v[q[i+1]]:
                r^={a|b}
        v[q[-1]]^=r
def reference(n,s):
    v=start(n)
    frame=set()
    for g,q in raw(s):
        check(max(q)<n and len(q)==len(set(q)))
        z=q[-1]
        if g=='h': frame^={z}
        elif g=='ccz':
            check(frame.intersection(q)=={z})
            step(v,q)
        else:
            check(not frame.intersection(q))
            v[z]^={0} if g=='x' else v[q[0]]
    check(not frame)
    return v
def simulate(n,ops):
    # Integer numerators in Z[w]/(w^4+1), denominator sqrt(2)^h
    out=[]
    h=sum(g=='h' for g,q in ops)
    check(h%2==0)
    for x in range(1<<n):
        r={(x,0):1}
        for g,q in ops:
            t=1<<q[-1]
            a=Counter()
            for (y,p),c in r.items():
                if g=='h':
                    a[y&~t,p]+=c
                    a[y|t,p]+=(-c if y&t else c)
                elif g in ('t','tdg'):
                    j=(p+((1 if g=='t' else -1) if y&t else 0))%8
                    a[y,j%4]+=c if j<4 else -c
                elif g=='ccz': a[y,p]+=(-c if all(y>>i&1 for i in q) else c)
                else: a[y^(t if g=='x' or y>>q[0]&1 else 0),p]+=c
            r={k:c for k,c in a.items() if c}
        check(all(c%(1<<(h//2))==0 for c in r.values()))
        out.append({k:c//(1<<(h//2)) for k,c in r.items()})
    return out

def verify(n,s,Q,cost,L=lib):
    d=parse(L)
    pp={k:block(k,d) for k in cols}
    v=start(n)
    phase=Counter()
    ops=[]
    head,body=Q.split(';',1)
    check(head=='qreg q[%d]'%n)
    if n==24:
        first,body=body.split(';',1)
        check(first.strip()=='h q[19]')
        s='j '+s
    for g,w in calls(body):
        q=[int(re.fullmatch(r'q\[(\d+)\]',x)[1]) for x in w]
        check(max(q)<n and len(set(q))==len(q))
        if g in ('x','cx'):
            check(len(q)==1+(g=='cx'))
            v[q[-1]]^={0} if g=='x' else v[q[0]]
            ops.append((g,q))
        else:
            check(len(q)==d[g][0])
            for a,b in pp[g].items():
                if not a>>(len(q)-1):
                    key=tuple(v[j] for i,j in enumerate(q) if a>>i&1)
                    phase[key]+=b
            step(v,q)
            ops.extend((op,[q[i] for i in t]) for op,t in d[g][1])
    check(all(b%8==0 for b in phase.values()))
    check(v==reference(n,s))
    check(sum(g in ('t','tdg') for g,q in ops)==cost)
    if n<=12: check(simulate(n,ops)==simulate(n,list(raw(s))))
    depth=[0]*n
    for g,q in ops:
        t=max(depth[i] for i in q)+(g in ('t','tdg'))
        for i in q:depth[i]=t
    return sum(g=='cx' for g,q in ops),max(depth),sum(map(len,v))
def rank(V):
    d={}
    for a in V:
        while a:
            j=a.bit_length()
            if j not in d:
                d[j]=a
                break
            a^=d[j]
    return len(d)

def bounds():
    for m in (4,5,6,7):
        c=Counter()
        goal={}
        for i in range(m):
            A=[1<<i,1<<((i+1)%m),1<<(m+i)]
            goal[sum(A)]=4
            y=2^(((1<<i)-1)<<m if i<m-1 else 0)
            for j in range(8):
                a=y^sum(b for k,b in enumerate(A) if j>>k&1)
                c[a]+=(-1)**(j.bit_count()+(i==m-1))
        S=[a*b for a,b in c.items() if a*b]
        check(max(map(abs,c.values()))==1 and len(S)==4*m+3 and poly(S)==goal)
    levels=[[998,703,972,1015,450,767,1022,909],
            [1023,87,1017,920,626,1020,351,1019],
            [229,175,511,383,825,787,559]]
    V=sum(levels,[])
    check(all(rank(L)==len(L) for L in levels))
    def contract(x):
        R=[0]*10
        for v in V:
            if (x&v).bit_count()%2:
                for j in range(10):
                    if v>>j&1:R[j]^=v
        return rank(R)
    check(all(sum((v>>i&1)*(v>>j&1) for v in V)%2==0
              for i in range(10) for j in range(10)))
    check(Counter(map(contract,range(1,1024)))=={4:15,6:360,8:648})
    print("cycles 19 23 27 31 OK | rank23 histogram 15 360 648 OK")

def main():
    for i,(n,t) in enumerate([(36,90),(24,67),(5,7)]):
        cx,dep,size=verify(n,src[i],program[i],t)
        print(n,t,cx,dep,size,sha(lib+program[i]))
    bounds()
    bad=[(36,src[0],program[0].replace("q[33],q[30]","q[33],q[31]"),90),
         (24,src[1],program[1].replace("h q[19];",""),67),
         (24,src[1],program[1].replace("back ","rel "),67),
         (5,src[2],program[2],7,lib.replace("tdg a;","t a;",1)),
         (5,src[2],program[2],7,lib.replace("cx z,b;","cx a,b;",1))]
    for args in bad:
        try:verify(*args)
        except ValueError:continue
        raise RuntimeError("accepted corruption")
    print("5/5 corruptions rejected | 32x32 OK | PASS")
if __name__=="__main__":main()
```

## 6.1 Verification methodology

The verifier performs six independent types of checks.

1. It expands the literal OpenQASM gate definitions into their physical operations.
2. It derives the actual signed parity columns and checks them against the supplied matrices.
3. It computes all linear, quadratic and cubic coefficients modulo eight and checks the outgoing linear maps.
4. It evaluates the complete matrices of the local blocks using exact cyclotomic integer arithmetic.
5. It symbolically composes the entire original and replacement circuits using algebraic normal forms over arbitrary wire inputs, checking every output and all residual phases.
6. It performs the full 32-by-32 unitary comparison for `mod5_4`.

The comparator's extra input Hadamard is handled by composing the reference with the same involution and proving exact equality of the remaining unitary.

This establishes equality on arbitrary superpositions by linearity. Global phases are included.

## 6.2 Negative tests

The executed corruption tests were:

| Corruption | Result |
|---|---|
| Change final adder target from `c8` to `d8` | Rejected |
| Delete comparator input Hadamard | Rejected |
| Replace an inverse relative-phase operation with a forward one | Rejected |
| Reverse a T† sign | Rejected |
| Corrupt a CNOT basis transformation | Rejected |

---

# 7. R4 reproducibility evidence

Python version:

```text
Python 3.12.14
```

The verifier ran in three fresh processes under different hash seeds and optimization modes.

Equivalent reproduction commands:

```bash
PYTHONHASHSEED=14 python3 verify_cloud_u14.py
PYTHONHASHSEED=15 python3 -O verify_cloud_u14.py
PYTHONHASHSEED=16 python3 -OO verify_cloud_u14.py
```

The numeric output columns give qubit count, T-count, CNOT count, achieved T-depth, total ANF term count and QASM SHA-256.

## 7.1 Run 1 — verbatim stdout

```text
36 90 238 25 8522 857178329bcfcc248637c66f55b70a2e9014302e01889a76402489295b21060e
24 67 203 27 4155 2e9a2bfaed3cd8af28d25a7fe240dadfa14d682cfd937a9e2a030d45b2824f6b
5 7 16 3 14 3db8a68e3ccff72f6fecb09539a4737d9af58aee13e9dc4fc304415a1e89166e
cycles 19 23 27 31 OK | rank23 histogram 15 360 648 OK
5/5 corruptions rejected | 32x32 OK | PASS
```

## 7.2 Run 2 — verbatim stdout

```text
36 90 238 25 8522 857178329bcfcc248637c66f55b70a2e9014302e01889a76402489295b21060e
24 67 203 27 4155 2e9a2bfaed3cd8af28d25a7fe240dadfa14d682cfd937a9e2a030d45b2824f6b
5 7 16 3 14 3db8a68e3ccff72f6fecb09539a4737d9af58aee13e9dc4fc304415a1e89166e
cycles 19 23 27 31 OK | rank23 histogram 15 360 648 OK
5/5 corruptions rejected | 32x32 OK | PASS
```

## 7.3 Run 3 — verbatim stdout

```text
36 90 238 25 8522 857178329bcfcc248637c66f55b70a2e9014302e01889a76402489295b21060e
24 67 203 27 4155 2e9a2bfaed3cd8af28d25a7fe240dadfa14d682cfd937a9e2a030d45b2824f6b
5 7 16 3 14 3db8a68e3ccff72f6fecb09539a4737d9af58aee13e9dc4fc304415a1e89166e
cycles 19 23 27 31 OK | rank23 histogram 15 360 648 OK
5/5 corruptions rejected | 32x32 OK | PASS
```

## 7.4 SHA-256 manifest

The following hashes were computed during execution.

```text
cloud_u14.c
92b4097301e411296f8bac192268f0d275e2ea1731bd9649f95ba16e6aa7a23c

Executed verify_cloud_u14.py source
c828bb2da5f815b09cb06ac5cef9ced9d01fe6b1c4288aeed696bd498c7d3e02

qcla_adder_10.qasm
857178329bcfcc248637c66f55b70a2e9014302e01889a76402489295b21060e

qcla_com_7.qasm
2e9a2bfaed3cd8af28d25a7fe240dadfa14d682cfd937a9e2a030d45b2824f6b

mod5_4.qasm
3db8a68e3ccff72f6fecb09539a4737d9af58aee13e9dc4fc304415a1e89166e

Run 1 stdout
a88c8e85faf098dd49788fcb5303cd1a913a6bdc7dfdcbd0e10d39d400359f05

Run 2 stdout
a88c8e85faf098dd49788fcb5303cd1a913a6bdc7dfdcbd0e10d39d400359f05

Run 3 stdout
a88c8e85faf098dd49788fcb5303cd1a913a6bdc7dfdcbd0e10d39d400359f05
```

The executed verifier's `step` function used the single physical line `for b in v[q[i+1]]: r^={a|b}`. The code block above wraps that statement across two physical lines for readability. Restoring the single-line spelling is necessary to reproduce the executed Python source hash. The QASM and stdout hashes are unaffected.

To extract the submitted QASM files from the verifier:

```python
from pathlib import Path
from verify_cloud_u14 import lib, program

names = ["qcla_adder_10", "qcla_com_7", "mod5_4"]
for name, body in zip(names, program):
    Path(name + ".qasm").write_bytes((lib + body).encode())
```

---

# 8. Final claim ledger

| Claim | Status |
|---|---|
| 90-T, 36-wire Feynman QCLA adder | **Exact certificate obtained** |
| Improvement over located 131-T original-width comparison | **41 T saved** |
| Improvement over located 107-T expanded comparison | **17 T saved** |
| 67-T, 24-wire Feynman comparator | **Exact certificate obtained** |
| Improvement over located 91-T original-width comparison | **24 T saved** |
| Comparator improvement over 59-T expanded comparison | No |
| 7-T mod5_4 | Certified tie |
| Rank-23 ten-variable tensor | Explicit upper and lower bounds |
| Rank-23 example T-depth 3 | Proven in the ancilla-free phase-polynomial model |
| Complete verifier | Included |
| Three independent verifier processes | **3/3 PASS** |
| Negative corruption tests | **5/5 rejected** |
| Absolute worldwide publication priority | Unestablished |
| Globally minimal T-count for the two QCLA circuits | Unestablished |
| Full general-purpose FastTODD and field-symmetry compiler | Incomplete |
| Lean formalization | Not produced |

**The strongest experimental finding is the 90-T implementation of the exact 36-wire Feynman `qcla_adder_10` circuit.** It uses no extra qubits, no measurements, and preserves the original workspace behavior. The strongest mathematical finding is the explicit rank-23 tensor and its contraction-distribution lower-bound proof.