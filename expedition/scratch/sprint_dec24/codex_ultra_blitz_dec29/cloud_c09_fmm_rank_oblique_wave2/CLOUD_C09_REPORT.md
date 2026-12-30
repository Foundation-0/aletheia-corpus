# CLOUD_C09_REPORT.md — Wave 2

**Three verified improvements over the supplied Door 72 benchmarks.** The strongest results are a 300-addition circuit for \(2\times6\times8\) and a 616-nonzero rational decomposition for \(4\times4\times4\) at rank 48.

The \(4^3\) certificate passed **Lean 4.37.1 with zero axiom dependencies**. Across four submitted witnesses, the Python verifier rejected **1,260 of 1,260 mutations**.

I did not establish a strict bilinear rank reduction.

### Saved research package

- [CLOUD_C09_REPORT.md — complete report, verifier and Lean certificate](https://chatgpt.com/space/page_4b92c9754ab08191bdcdf5d2750a5519)
- [C++20/OpenMP search engines, lifting code, ALS and Git receipts](https://chatgpt.com/space/page_e7752a8fb0588191815c8c6b06fea860)
- [Complete offline 9×11×11 rational factor matrices](https://chatgpt.com/space/page_f31d014fadcc8191b3eeccb204d420fe)

The cloud filesystem was read-only. I used in-memory Git repositories, compiled the search engines in memory, and loaded the official Lean distribution from memory. The saved package is in private ChatGPT Pages. A persistent local checkout and ordinary `.md` file could not be created.

---

## 1. Live commit receipts

Perminov's repository advanced during this investigation. I checked the new commit before finalizing the comparisons.

| Repository | Final verified HEAD | Branch |
|---|---|---|
| [dronperminov/FastMatrixMultiplication](https://github.com/dronperminov/FastMatrixMultiplication/commit/0213dac7811e4c3c7406b916c0ae55942dd5eb0e) | `0213dac7811e4c3c7406b916c0ae55942dd5eb0e` | master |
| [heht24-cyber/fmm-oblique-records](https://github.com/heht24-cyber/fmm-oblique-records/commit/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd) | `8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd` | main |

**Perminov**

- Initial HEAD was `28f5876c6f31eef50c03b5f72991104df2bd1dbb`.
- Final tree was `9833c1672bcc98dda03aec061721ed91660b1091`.
- One advertised branch and 20 PR heads.
- All 20 PRs were closed. Their numbers were 1, 2, 4, 6–15, 21, 22, 24, 28, 32, 35 and 46.
- The [intervening commit](https://github.com/dronperminov/FastMatrixMultiplication/compare/28f5876c...0213dac7811e4c3c7406b916c0ae55942dd5eb0e) introduced ten rational schemes for other dimensions.
- The final [addition table](https://github.com/dronperminov/FastMatrixMultiplication/blob/0213dac7811e4c3c7406b916c0ae55942dd5eb0e/docs/additions.md) still gives 307 and 487 for the two Door 72 circuit targets.

**Oblique records**

- One advertised branch.
- Open [PR #1](https://github.com/heht24-cyber/fmm-oblique-records/pull/1) at `cdd2b39a41561503a2c460d25b6c4b3c7d7ac0e0`.
- Its changes concern input validation.
- The rank-702 \(9\times11\times11\) source remains available.

The original Git object-store fetches contained 11,819 and 93 objects respectively. The final Perminov commit was checked separately through its complete diff and updated tree.

## 2. Headline record table

I use **N1** for an exact improvement over the supplied Door 72 count and the comparable source witnesses checked. **N2** indicates a verified improvement over the repository baseline whose corresponding Door 72 value was unavailable.

These classifications describe the comparison established here. Global priority and optimality remain unproved.

| Shape | Field | Rank | Metric | Prior record | New record | Delta | Class |
|---|---|---:|---|---:|---:|---:|---|
| **2×6×8** | ℤ ternary | 75 | Additions | 305 | **300** | **−5** | N1 |
| **4×4×4** | ℚ dyadic | 48 | nnz | 681 | **616** | **−65** | N1 |
| **9×11×11** | ℚ dyadic | 702 | nnz | 30,080 | **30,029** | **−51** | N1 |
| 2×5×5 | ℤ ternary | 40 | nnz | 363 | **290** | −73 | N2 |

### Detailed accounting

| Shape | U | V | W | Total |
|---|---:|---:|---:|---:|
| 2×6×8 additions | 57 | 120 | 123 | **300** |
| 2×6×8 nnz | 258 | 549 | 273 | 1,080 |
| 4×4×4 nnz | 200 | 200 | 216 | **616** |
| 9×11×11 nnz | 8,055 | 12,319 | 9,655 | **30,029** |
| 2×5×5 nnz | 92 | 106 | 92 | **290** |

The rank-48 result saves **9.54%** relative to Door 72 and **42.54%** relative to the supplied original 1,072-nonzero benchmark.

The rank-75 circuit saves seven additions relative to live HEAD.

### Targets that remained at the previous benchmark

| Shape | Rank | Metric | Door 72 | Best reproduced |
|---|---:|---|---:|---:|
| 3×8×8 | 146 | Additions | 486 | 486 |
| 3×3×5 | 36 | nnz | 259 | 259 |
| 3×6×6 | 82 | nnz | 1,005 | 1,005 |
| 5×5×5 | 93 | nnz | 967 | 967 |
| 5×6×6 | 130 | nnz | 1,504 | 1,504 |
| 6×6×6 | 153 | nnz | 1,860 | 1,860 |

I excluded these ties from the new-record count.

---

## 3. Rank assault and literature audit

### Current comparison bounds

The following rational upper bounds were checked against the live [Perminov rank table](https://github.com/dronperminov/FastMatrixMultiplication/blob/0213dac7811e4c3c7406b916c0ae55942dd5eb0e/docs/ranks.md) and [Sedoglavic's digest](https://github.com/sedoglavic/fmm_digest/blob/292ac448da19ffbcaa4df8a9a425dc78834e2d5a/fmm_sota.json).

| Shape | ℚ upper bound | Ternary upper bound |
|---|---:|---:|
| 3×3×3 | 23 | 23 |
| 3×3×4 | 29 | 29 |
| 3×3×5 | 36 | 36 |
| 3×3×6 | 40 | 42 |
| 3×4×4 | 38 | 38 |
| 3×4×5 | 47 | 47 |
| 3×4×6 | 54 | 54 |
| 3×5×5 | 58 | 58 |
| 4×4×4 | 48 | 49 |
| 4×4×5 | 61 | 61 |
| 4×5×5 | 76 | 76 |
| 5×5×5 | 93 | 93 |

Additional sources checked include:

- [AlphaTensor, commit 1949163d](https://github.com/google-deepmind/alphatensor/tree/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms)
- [Moosbauer–Poole, rank-93 schemes](https://arxiv.org/abs/2502.04514)
- [Kauers–Moosbauer flip solutions](https://github.com/jakobmoosbauer/flips/tree/e31a0a0f0d2577cee5da047ca7dcae0c61992e40/solutions)
- [Smirnov](https://doi.org/10.1134/S0965542513120129)
- [Mårtensson, Stankovski Wagner and Stapleton](https://arxiv.org/abs/2601.05272)
- [Arai–Ichikawa–Hukushima](https://arxiv.org/abs/2312.16960)
- [Sidebottom's current constructions](https://github.com/gsidebottom/mat_mul/tree/a39a5b6cb900de9a6f461277a1b99b5418b37bcd)

Consequently, \(5^3\) at rank 93 over \(\mathbb Q\) and \(4^3\) at rank 47 over \(\mathbb F_2\) both constitute ties.

### Executed search

The computational work included:

- 143 decoded ternary source schemes.
- An initial 608 million finite-field walk iterations across 19 starting schemes, two fields and 80 restarts per scheme and field.
- Further binary walks on AlphaTensor and rank-93 \(5^3\) schemes.
- Signed ternary annealing with simultaneous basis shears.
- Relaxed intermediate integer coefficients.
- Rank-increasing plus transitions.
- Cyclic Strassen-square walks.
- Regularized ALS and cyclic ALS with rational projection.
- Binary Jacobian elimination, successive lifting and rational reconstruction.
- Signed-vector hypergraph CSE, replacement searches, dead-gate pruning and bounded integer programming.

The [search-engine appendix](https://chatgpt.com/space/page_e7752a8fb0588191815c8c6b06fea860) contains executable C++20/OpenMP kernels and Python drivers.

One binary walk reduced AlphaTensor's \(5^3\) starting decomposition from 96 to 95 terms. A ternary 93-term scheme already implies a binary 93-term scheme, so this did not establish a record.

### An exact obstruction at rank 47

There is a useful secondary result concerning the difficulty of lifting the AlphaTensor \(4^3\) binary decomposition.

| Binary starting point | Variables | Jacobian rank | Nullity | Lift outcome |
|---|---:|---:|---:|---|
| \(2^3,\ r=7\) | 84 | 61 | 23 | Exact rational reconstruction |
| \(3^3,\ r=23\) | 621 | 532 | 89 | Exact rational reconstruction |
| \(4^3,\ r=47\) | 2,256 | 2,117 | 139 | Inconsistent modulo 4 |
| \(5^3,\ r=96\) | 7,200 | 6,836 | 364 | Inconsistent modulo 4 |

For the \(4^3\) point, two independent elimination implementations obtained:

```text
inconsistent modulo 4, dual weight 520
rank 2117 nullity 139
```

Writing the tensor equations as \(F(X)=T\), a lift of the binary tuple \(X_0\) to \(X_0+2Y\) must satisfy

\[
J_F(X_0)Y =
\frac{T-F(X_0)}2 \pmod 2.
\]

The elimination found a combination of 520 equations whose Jacobian row is zero and whose right-hand side is one.

This excludes a lift of **that particular binary residue tuple** modulo four. Other binary decompositions, or rational decompositions with different denominator behavior, remain possible.

---

# 4. Complete deterministic witnesses

## 4.1 Rank-75, 300-addition \(2\times6\times8\) circuit

Source comparison: [Perminov's 307-addition schedule](https://github.com/dronperminov/FastMatrixMultiplication/blob/0213dac7811e4c3c7406b916c0ae55942dd5eb0e/schemes/known/smrt-fmm-schemes/2x6x8_m75_cr307_cn914_ZT_reduced.json).

The successful sequence was

\[
307\longrightarrow301\longrightarrow\boxed{300}.
\]

The entire reduction occurs in the V encoder.

\[
(57,127,123)\longrightarrow(57,120,123).
\]

### Gate encoding

Save the following block as `gates.txt`.

- Three consecutive sections encode U, V and the output decoder.
- Their input counts are 12, 48 and 75.
- The first wire in each section is numbered 1.
- Each six-digit token splits into two three-digit operands.
- An operand \(d\) represents \(d\) when \(d<500\), otherwise \(d-1000\).
- A negative wire number negates its value.
- Each gate appends the sum of its two signed operands.
- Each `:` line lists the section's signed output aliases.
- Coordinates are row-major.
- The 75 products are formed componentwise between the U and V outputs.

Thus `997006` means \(-x_3+x_6\).

```text
001005 002008 003005 997006 003009 997011 996016 995019 005011 006987
993008 993014 007011 992010 008012 009023 991025 009011 991012 010986
011013 011019 012014 012983 013025 014030 015038 016031 983028 983025
983037 019031 978029 024999 025028 028037 032004 035006 037951 039952
039004 044990 046996 953053 049987 050980 053010 054028 054966 945023
945010 060052 060981 938065 064001 935067 067007
: 15 -68 -46 -18 -42 13 -40 27 -52 13 -34 17 47 -66 -60 2 14 3 43 39 53 1 7 2 -36 -22 -46 12 4 45 24 -69 29 -23 -61 -64 58 10 48 38 -28 30 67 21 -16 11 25 -57 -65 -49 -31 56 6 -19 -26 50 63 -23 1 35 -54 7 59 37 24 -20 -31 -44 33 -32 62 14 -51 -55 -41
999033 002010 997050 996051 995049 994038 014030 983022 017041 052054
020024 979037 978057 977031 977039 063981 027031 972031 971032 030046
031032 031037 033057 034950 966036 035073 036949 036040 041048 043065
044934 955077 047077 048079 049055 049054 053069 058990 060080 939068
063003 063993 063076 091989 065981 024093 935074 069082 926078 035064
075977 075907 078989 078037 082086 087959 094104 042104 018106 106940
026108 067109 109920 088038 091949 091941 907101 905108 101977 112967
112113 887061 887057 092102 070110 113105 118975 882068 123915 107990
094128 053129 129941 131934 010131 133026 128900 058132 135983 136954
055132 052139 139012 141011 141985 141016 008144 141899 013146 147963
145887 854104 146953 149997 149007 144847 069154 150079 151117 157153
130856 848140 158857 148947 162009 162945 163025 165951 162834 165933
: 99 30 -49 100 -121 -119 111 -142 10 -76 -95 124 -122 -82 133 164 -167 -137 -120 -62 70 -84 140 -143 87 88 -155 156 127 61 -153 -138 57 55 65 103 78 168 -91 -117 114 -115 136 -72 -56 -98 71 -118 66 -125 60 102 -81 -116 163 -47 -96 -159 90 -151 134 160 31 3 -83 97 -41 -109 89 165 -53 -161 -126 -85 -129
021937 076948 008037 013077 980937 019030 081955 060922 961079 999040
085080 995033 087918 947083 089056 065966 091003 010084 982914 094088
014090 929910 972078 984092 931093 100064 075095 975098 004086 104958
012082 106933 107103 108105 938023 110101 943096 074097 949098 070099
966023 954958 117101 041921 119898 120891 047967 983997 942102 124113
976040 126083 059907 998026 068114 022908 989118 946130 133132 993103
991084 136095 956064 138105 055885 994088 950048 142860 143141 866135
145137 146139 934868 148139 964904 150957 151049 152985 153869 154137
971052 156903 157901 158870 159135 955871 161131 162141 920944 164873
165872 027875 167969 168128 067122 170877 171140 061121 173985 174134
035037 176118 884121 178951 038077 180112 181113 182114 183115 184123
968927 186030 187116 188122 189129 190043 191048 928889 193031 194127
109111 196112 197125
: 144 147 149 155 160 163 166 169 172 175 177 179 185 192 195 198
```

The row-interleaved expanded coefficient string agrees with the original factor matrices. Its SHA-256 digest is

```text
6bfdf49d46a186d7eb9cc1e3b10e93e992f484e2e64b26faa8f53b902f74d0aa
```

## 4.2 Rank-48, 616-nonzero \(4^3\) rational scheme

I started from [Sidebottom's 696-nonzero coefficient data](https://github.com/gsidebottom/mat_mul/blob/a39a5b6cb900de9a6f461277a1b99b5418b37bcd/oblique/base/4x4x4_m48_201.json).

The search considered bases constructed from the 40 projective ternary directions in dimension four and shortlisted 450 bases per axis.

The resulting unimodular transformations are

\[
R_0=
\begin{pmatrix}
0&1&-1&1\\
1&-1&1&0\\
1&0&1&1\\
1&1&0&1
\end{pmatrix},
\quad
R_1=
\begin{pmatrix}
0&0&0&1\\
0&1&-1&-1\\
0&1&0&0\\
1&0&0&0
\end{pmatrix},
\]

\[
R_2=
\begin{pmatrix}
0&0&0&1\\
1&-1&0&-1\\
1&0&-1&-1\\
1&0&0&0
\end{pmatrix}.
\]

Their determinants are \(1,-1,-1\), respectively.

In cyclic orientation the transformation is

\[
X_i' = R_i X_i R_{i+1}^{-1},
\qquad i\pmod3.
\]

The complete resulting matrices are embedded directly in the Lean file below. Each encoded row stores

\[
(2U_r,\ 2V_r,\ W_r)
\]

as 48 balanced base-five digits.

The exact support split is

\[
\boxed{200+200+216=616}.
\]

## 4.3 Rank-702, 30,029-nonzero \(9\times11\times11\) scheme

The starting point is the [pinned oblique rank-702 decomposition](https://github.com/heht24-cyber/fmm-oblique-records/blob/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/schemes_classic_le16/9x11x11_m702_dyadic.json.gz).

The 18 deterministic shears in the verifier reproduce the Door 72 count of 30,080. Six subsequent flips give:

| Flip | First term | Second term | Sign | Saving |
|---|---:|---:|---:|---:|
| 1 | 259 | 274 | −1 | 16 |
| 2 | 360 | 364 | −1 | 16 |
| 3 | 267 | 271 | −1 | 7 |
| 4 | 332 | 306 | +1 | 6 |
| 5 | 641 | 635 | −1 | 5 |
| 6 | 650 | 624 | −1 | 1 |

Term indices are zero-based. For each pair, \(W_a=-W_b\), so the exact operation is

\[
U_a\gets U_a+sU_b,\qquad
V_b\gets V_b+sV_a.
\]

The total saving is

\[
16+16+7+6+5+1=51.
\]

\[
\boxed{30,080-51=30,029}.
\]

The complete deterministic transformation table appears in the Python verifier. The [offline factor-data appendix](https://chatgpt.com/space/page_f31d014fadcc8191b3eeccb204d420fe) additionally contains the directly encoded final matrices, permitting verification without GitHub access.

## 4.4 Rank-40, 290-nonzero \(2\times5\times5\) ternary scheme

The original AlphaTensor JSON contained 373 nonzeros. The smallest comparable ternary JSON I located in the pinned repository contained 363.

The new witness has

\[
92+106+92=\boxed{290}.
\]

The full 40-row balanced base-three table appears as `Z` inside the verifier. I have retained the N2 classification because the supplied Door 72 summary does not specify its benchmark for this shape.

---

# 5. Complete exact Python verifier and mutation suite

Save as `verify.py`, alongside `gates.txt` and `Wave2.lean`.

The verifier uses NumPy object arrays containing Python integers. Rational coefficients are parsed with `Fraction` and scaled exactly.

For the mutations, the verifier first establishes a zero residual over the full tensor. It then uses multilinearity to compute an affected residual coordinate exactly after each single-entry mutation. A nonzero coordinate suffices to reject the mutated scheme.

Every gate is independently replayed on each coordinate basis vector.

```python
import hashlib, re, json, gzip, urllib.request as ur
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import numpy as np

def need(ok):
    if not ok: raise ValueError("certificate rejected")

def verify(n,m,p,A,rank,counts,scale):
    a,b,c=n*m,m*p,n*p
    need([z.shape for z in A]==[(rank,t) for t in (a,b,c)])
    need([np.count_nonzero(z) for z in A]==counts)
    T=np.zeros((a,b,c),dtype=object)
    for x,y,z in zip(*A):
        i,j,k=[np.flatnonzero(v) for v in (x,y,z)]
        need(len(i)*len(j)*len(k)>0)
        T[np.ix_(i,j,k)]+=x[i,None,None]*y[None,j,None]*z[None,None,k]
    for i,j,k in product(range(n),range(m),range(p)):
        T[i*m+j,j*p+k,i*p+k]-=scale
    need(not np.count_nonzero(T))
    hits=0
    for h in range(3):
        for q,(r,t) in enumerate(zip(*np.nonzero(A[h]))):
            if q==80: break
            i=int(np.flatnonzero(A[h-2][r])[0])
            j=int(np.flatnonzero(A[h-1][r])[0])
            idx=[0]*3
            idx[h],idx[h-2],idx[h-1]=t,i,j
            old=A[h][r,t]
            new=-old if q%2 else 0
            v=T[tuple(idx)]+(new-old)*A[h-2][r,i]*A[h-1][r,j]
            hits+=int(v!=0)
    need(hits==240)
    print((n,m,p),rank,counts,sum(counts),T.size,"OK",hits,"/ 240")

s=Path("Wave2.lean").read_text().split("def rows")[1].split("def coeff")[0]
rows=list(map(int,re.findall(r"\d+",s)))
P=np.array([[(r//5**i%5+2)%5-2 for i in range(48)] for r in rows],object)
verify(4,4,4,np.split(P,3,axis=1),48,[200,200,216],4)

def run(n,code,out,ref=None):
    a=list(np.eye(n,dtype=object))
    def read(i):
        need(0<abs(i)<=len(a))
        return a[i-1] if i>0 else -a[-i-1]
    for i,j in code:
        a.append(read(i)+read(j))
        if ref is not None: need(np.array_equal(a[-1],ref[len(a)-1]))
    return np.array(list(map(read,out)),object),a

L=Path("gates.txt").read_text().strip()
maps=[]
hits=0
for n,count in [(12,57),(48,120),(75,123)]:
    body,L=L.split(":",1)
    out,_,L=L.strip().partition("\n")
    out=list(map(int,out.split()))
    signed=lambda v:(int(v)+500)%1000-500
    code=[(signed(t[:3]),signed(t[3:])) for t in body.split()]
    need(len(code)==count)
    x,ref=run(n,code,out)
    for t in range(n):
        col=[0]+[int(h==t) for h in range(n)]
        for i,j in code:
            col.append(sum(col[abs(v)]*(1 if v>0 else -1) for v in (i,j)))
            need(col[-1]==ref[len(col)-2][t])
    maps.append(x)
    for k,(i,j) in enumerate(code):
        bad=code.copy()
        bad[k]=(-i,j)
        try: run(n,bad,out,ref)
        except ValueError: hits+=1
need(hits==300 and not L.strip())
maps[2]=maps[2].T
need(all(abs(x).max()==1 for x in maps))
raw="".join("0+-"[t] for t in np.hstack(maps).flat)
need(hashlib.sha256(raw.encode()).hexdigest()==
     "6bfdf49d46a186d7eb9cc1e3b10e93e992f484e2e64b26faa8f53b902f74d0aa")
print("gate mutations",hits,"/ 300")
verify(2,6,8,maps,75,[258,549,273],1)

Z=[400252371295398560,73346245136143618979,73246804802987820049,
   73396279202098943062,76999783254157919620,329657850661183279425,
   48830788016626962699,72945992764852236002,1021243898560786822179,
   4203267461712259417,3101955806598335059,328256968085307811719,
   328707274208601596130,10812372801950492406,134184605650223579841,
   133734388680132735741,900603398032738110,134288373933381526770,
   141841352006230405809,765932923951967582820,2200537516719681511398,
   660572049285089262900,1000985309249868696729,1313027869860577888542,
   4604755169296825023,109869281573052108222,1977682465773599303304,
   1001033213252107084230,74346876027575517232,12157802725768168122,
   659226779414118847503,376887629230766392500,996928636274207808612,
   54150236825491866,1400883273619769154,1200759624241821352,
   4094007902109646911,2251442406247441812,145891985508683690418,
   341815516119854380593]
Y=np.array([[(r//3**i%3+1)%3-1 for i in range(45)] for r in Z],object)
verify(2,5,5,np.split(Y,[10,35],axis=1),40,[92,106,92],1)

url="https://raw.githubusercontent.com/heht24-cyber/fmm-oblique-records/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/schemes_classic_le16/9x11x11_m702_dyadic.json.gz"
j=json.loads(gzip.decompress(ur.urlopen(url).read()),parse_float=F)
D=256
A=[]
for c,w in zip("uvw",[99,121,99]):
 a=np.zeros((702,w),dtype=object)
 for i,row in enumerate(j[c+"_sparse"]):
    for k,v in row:
        t=F(v)*D
        if t.denominator!=1: raise ValueError()
        a[i,k]=t.numerator
 A.append(a)
u,v,w=A
B=[u.reshape(-1,9,11),v.reshape(-1,11,11),w.reshape(-1,9,11).transpose(0,2,1)]
for i,x,y,s in [(1,3,4,-1),(1,3,2,-1),(1,1,3,1),(1,1,0,-1),
 (1,4,7,-1),(0,0,6,-1),(0,1,7,-1),(0,2,8,-1),(2,1,2,-1),
 (2,8,10,1),(1,5,6,-1),(2,6,9,-1),(1,9,10,-1),(0,4,1,-1),
 (0,5,2,-1),(0,3,0,-1),(1,8,1,1),(2,0,4,-1)]:
 B[i][:,x,:]+=s*B[i][:,y,:]
 B[i-1][:,:,y]-=s*B[i-1][:,:,x]
need(sum(np.count_nonzero(x) for x in A)==30080)
for a,b,s in [(259,274,-1),(360,364,-1),(267,271,-1),
              (332,306,1),(641,635,-1),(650,624,-1)]:
 if not (w[a]==-w[b]).all():raise ValueError()
 u[a]+=s*u[b]
 v[b]+=s*v[a]
verify(9,11,11,A,702,[8055,12319,9655],256**3)
```

### Actual execution output

```text
(4, 4, 4) 48 [200, 200, 216] 616 4096 OK 240 / 240
gate mutations 300 / 300
(2, 6, 8) 75 [258, 549, 273] 1080 9216 OK 240 / 240
(2, 5, 5) 40 [92, 106, 92] 290 2500 OK 240 / 240
(9, 11, 11) 702 [8055, 12319, 9655] 30029 1185921 OK 240 / 240
```

### Verification totals

| Test | Passed |
|---|---:|
| Tensor coordinates evaluated | 1,201,733 |
| Single-coefficient mutations rejected | 960/960 |
| Gate-sign mutations rejected | 300/300 |
| **Total rejection rate** | **100%** |
| Bare Python assertions | 0 |
| Floating-point tensor comparisons | 0 |

The offline reconstruction of the \(9\times11\times11\) factors produced the same verification output.

---

# 6. Complete pure-Init Lean 4.37.1 certificate

**File — `Wave2.lean`**

The certificate checks 48 summands, the exact support count of 616 and all 4,096 integer tensor coordinates.

For a packed row \(r\), each digit is

\[
d_i=\left\lfloor r/5^i\right\rfloor\bmod 5.
\]

Digits \(0,1,2,3,4\) decode to \(0,1,2,-2,-1\).

The first 16 digits encode \(2U\), the next 16 encode \(2V\), and the last 16 encode \(W\). Consequently, the checked integer identity is

\[
\sum_{r=1}^{48}
(2U_r)\otimes(2V_r)\otimes W_r
=4M_{4,4,4}.
\]

```lean
import Init

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rows : List Nat :=
 [309228198605780601501469538768,
 3524291969370096921971955176953378,
 291038304573835300292975015,
 11205073259771156616211531254,
 2842172764950187087059041748046875,
 886714115049704933166504053515625,
 181971816718579770660400390640,
 568434552991283655166687011953375,
 45486376640830421457544937515,
 858335624798201024582383571526875,
 881082028965838849544525146484752,
 143054785445277602958764746312500,
 1818989403586628433863321875,
 2124579623341846771240501250,
 687805440975353124536441650788769,
 568663017487284751224578955234375,
 2887654773118160665094378662500001,
 1327862264603400230407881640625,
 3524655694496646547317529444203125,
 3399327993392944335937828,
 9022187441592227935938517128,
 568434553100062131881811523656625,
 4549295417964494266510042968750,
 2910403013229386011718815,
 2955905368449636557197597656312500,
 14062973856925964382073837,
 5720721781700849592211914062500,
 1100502652119102573419223507518,
 181898940374585151676031250015,
 36394363343715954132080281250,
 143018044194579124501861669922125,
 3524294231361896395683312988297252,
 113732603505009021091463623046875,
 236034412682061206817726328501,
 835916157905086996650701904323750,
 93137443065722656515950,
 3434715839717537164726257358203125,
 859288786407560120048522982812504,
 194368115533515810968017578125018,
 739191819452866911939300636328379,
 9094947037310886462529500000,
 228831197135157592773535312875,
 193267624126747250570225341804393,
 858337443787604572918416781695004,
 194368607481084883403778076183125,
 3433344700047820925712585449261250,
 829913915367797017156604736328125,
 688160362863354394532775879296894]

def coeff (r i : Nat) : Int :=
  let d := r / 5^i % 5
  if d < 3 then Int.ofNat d else Int.ofNat d - 5

def weight (r : Nat) : Nat :=
  ((List.range 48).filter fun i => !(Nat.beq (r / 5^i % 5) 0)).length

def entry (x y z : Nat) : Int :=
  (rows.map fun r =>
    if Nat.beq (r / 5^x % 5) 0 then 0 else
    if Nat.beq (r / 5^(16+y) % 5) 0 then 0 else
    coeff r x * coeff r (16+y) * coeff r (32+z)).sum

def correct (x y z : Nat) : Bool :=
  match entry x y z with
  | .ofNat a => Nat.beq a (if Nat.beq (x % 4) (y / 4) &&
      Nat.beq (x / 4) (z / 4) && Nat.beq (y % 4) (z % 4) then 4 else 0)
  | .negSucc _ => false

def all16 (f : Nat → Bool) : Bool := (List.range 16).all f

theorem certificate :
    rows.length = 48 ∧ (rows.map weight).sum = 616 ∧
    (all16 fun x => all16 fun y => all16 fun z => correct x y z) = true := by
  decide +kernel

#print axioms certificate
```

### Actual Lean execution receipts

```text
Lean (version 4.37.1, x86_64-unknown-linux-gnu,
commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
```

```text
'certificate' does not depend on any axioms
exit 0
```

| Requirement | Result |
|---|---|
| Lean 4.37.1 | PASS |
| Only `Init` imported | PASS |
| `sorry` | 0 |
| `admit` | 0 |
| Declared axioms | 0 |
| Axiom dependencies | 0 |
| `native_decide` | 0 |
| `unsafe` | 0 |
| Kernel reduction | PASS |
| Exact support count | 616 |
| Tensor coordinates checked | 4,096 |

The proof establishes the explicit scaled integer decomposition and its support. It makes no claim that 616 is the minimum achievable support.

---

# 7. Four-layer recursive why-peel

## Layer 1 — Why can an already optimized circuit lose another seven additions?

The circuit problem contains more freedom than the choice of factor matrices.

For a fixed linear map \(A\), the task is to build a directed acyclic graph computing all requested signed linear forms. A helper can be useful even when its defining pair appears only once in the current schedule.

For example, suppose the available forms permit

\[
x=a+b,\qquad y=b+c,\qquad z=a+b+c.
\]

One schedule forms \(z=x+c\). Another forms \(z=y+a\). Both use the same number of gates in isolation, but the second may make \(x\) unnecessary elsewhere.

The successful \(2\times6\times8\) search used a dictionary of signed vectors and relations

\[
v_i=\pm v_j\pm v_k.
\]

It removed optional vectors, recomputed reachable forms, and introduced replacement helpers that restored all required outputs. Dead gates could then be pruned.

That mechanism preserved all three coefficient matrices exactly while reducing the V circuit from 127 to 120 additions.

## Layer 2 — Why can rank-preserving flips reduce support?

Consider two summands sharing their first factor:

\[
a\otimes b_1\otimes c_1+
a\otimes b_2\otimes c_2.
\]

For any suitable scalar \(t\),

\[
\begin{aligned}
& a\otimes(b_1+t b_2)\otimes c_1\\
&\quad+a\otimes b_2\otimes(c_2-t c_1)
\end{aligned}
\]

has exactly the same total tensor.

The newly introduced cross-terms cancel algebraically.

If the two linear combinations eliminate more existing entries than they introduce, the support decreases while the multiplication count remains unchanged.

The \(9\times11\times11\) result is an explicit instance. The 18 basis shears reached the previous 30,080 benchmark. Six paired flips then eliminated another 51 coefficients.

## Layer 3 — Why do sparse-basis conjugations help escape local minima?

In cyclic orientation, the matrix-multiplication form is

\[
T(X,Y,Z)=\operatorname{tr}(XYZ).
\]

The simultaneous action

\[
(X,Y,Z)\mapsto
(PXQ^{-1},QYR^{-1},RZP^{-1})
\]

preserves it because

\[
\operatorname{tr}(PXQ^{-1}QYR^{-1}RZP^{-1})
=\operatorname{tr}(XYZ).
\]

Support is coordinate-dependent. A dense vector in one basis can become sparse in another.

There is an important limitation. Invertible transformations preserve proportionality. A basis change cannot turn two independent factor vectors into proportional vectors.

What it changes is the cost of existing flips, the pattern of coefficient cancellations, and the availability of inexpensive subsequent transformations.

The final rank-48, 616-nonzero witness has **no proportional pairs within any of its three modes**. Ordinary shared-factor flips cannot move directly from this point.

Further exploration therefore requires a broader operation, such as a temporary rank increase, a larger exact local replacement, or a different decomposition family.

## Layer 4 — Where is the rank-23/rank-47 algebraic obstruction?

For fixed rank \(r\), the decomposition equations define the fiber

\[
\mathcal V_r(T)=
\left\{
(U,V,W):
\sum_{\ell=1}^{r}
U_\ell\otimes V_\ell\otimes W_\ell=T
\right\}.
\]

At a solution, the differential is

\[
DF(\dot U,\dot V,\dot W)
=
\sum_{\ell}
\left(
\dot U_\ell\otimes V_\ell\otimes W_\ell+
U_\ell\otimes\dot V_\ell\otimes W_\ell+
U_\ell\otimes V_\ell\otimes\dot W_\ell
\right).
\]

Its kernel contains infinitesimal directions generated by rescaling and changes of basis. Additional tangent directions may fail to extend to genuine solution curves.

For the tested binary points:

- \(3^3\), rank 23, has Jacobian nullity 89.
- \(4^3\), rank 47, has Jacobian nullity 139.

The rank-23 point admits the tested rational lift. The rank-47 point fails the first nontrivial binary lifting condition.

This matters because a rank reduction requires access to a shorter exact decomposition. Moving within a symmetry orbit or decreasing the support of a fixed-rank tuple alone cannot establish one.

The 520-equation obstruction provides a concrete reason why continuing ordinary Hensel lifting from this particular rank-47 seed cannot succeed. It leaves the wider rank-47 rational variety unresolved.

---

# 8. Final assessment

| Objective | Outcome |
|---|---|
| Strict bilinear rank reduction | Unresolved |
| Strict addition-circuit improvement | **305 → 300** |
| Second Door 72 circuit improvement | 486 reproduced |
| Strict rational sparsity improvements | **681 → 616**, **30,080 → 30,029** |
| Additional ternary sparsity improvement | **363 → 290**, provisional against Door 72 |
| Exact Python verification | PASS |
| Mutation rejection | **1,260/1,260** |
| Pure-Init Lean 4.37.1 certificate | **PASS, zero axiom dependencies** |
| Specific binary rank-47 lifting obstruction | Verified |

**The strongest Wave 2 result is the formally certified 616-nonzero rank-48 decomposition of \(4\times4\) matrix multiplication.** The most immediately implementable result is the complete 300-addition rank-75 circuit.

Both go strictly beyond their supplied Door 72 benchmarks.