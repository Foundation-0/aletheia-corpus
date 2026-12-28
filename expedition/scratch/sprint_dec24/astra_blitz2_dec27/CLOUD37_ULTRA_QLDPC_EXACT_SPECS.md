# CLOUD37 — 13 exact-certified CSS codes

## 1. Exact algebraic constructions

All 13 codes use cyclic pair-partition lifts over

\[
G=C_P=\langle t\mid t^P=1\rangle,\qquad
R_P=\mathbb F_2[t]/(t^P-1).
\]

The polynomial supports are **rectangular monomial matrices**, rather than scalar two-block bicycle polynomials \(A,B\).

Define \(A=H_X(t)\), \(B=H_Z(t)\). A support pair \((j,s)\) in polynomial row \(i\) represents \(A_{ij}=t^s\). Unlisted entries are zero.

The binary expansion convention is

\[
(H_X)_{iP+r,\;jP+((r+s)\bmod P)}=1.
\]

The Z matrix is obtained by applying the qubit permutation

\[
D(j,r)=(\pi(j),h_j-r\bmod P)
\]

to every X-check support. Equivalently,

\[
B_{i,\pi(j)}=t^{h_j}A_{ij}(t^{-1}).
\]

All indices are zero-based. All exponents are reduced modulo \(P\).

### Family W6 — 8 × 18 polynomial matrices

Parameters: \((P,b,c,d,e)\), where \(d\) here denotes a shift coordinate.

\[
n=18P,\quad k=2P,\quad w=6.
\]

\[
\pi(j)=(j+9)\bmod18,\qquad h_j=0.
\]

Exact sparse polynomial supports of \(A\):

```python
[
 [(0,0),(6,0),(7,0),(8,0),(10,0),(17,-2*d)],
 [(4,0),(8,0),(9,-2*d),(13,-b-d),(16,-d),(17,-d)],
 [(2,0),(5,0),(6,0),(10,e),(11,c-2*d),(14,-b+c-3*d)],
 [(2,0),(4,b),(5,b+d),(7,0),(9,b+e),(16,b+e)],
 [(3,0),(6,0),(8,2*d),(13,d),(14,0),(15,0)],
 [(0,0),(1,b),(2,b-c+2*d),(4,b-d),(11,b+e),(15,b)],
 [(3,0),(10,2*d),(11,c),(12,c),(15,c),(16,c)],
 [(1,0),(3,d),(7,d),(12,2*d),(14,e),(17,0)]
]
```

Exact sparse polynomial supports of \(B\):

```python
B = [[((j+9)%18, (-s)%P) for j,s in row] for row in A]
```

| P | b | c | d | e | n | k | dX | dZ | w | kd²/n |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 55 | 44 | 1 | 8 | 30 | 990 | 110 | 22 | 22 | 6 | 53.77778 |
| 84 | 47 | 1 | 69 | 56 | 1512 | 168 | 23 | 23 | 6 | 58.77778 |
| 85 | 74 | 1 | 61 | 39 | 1530 | 170 | 23 | 23 | 6 | 58.77778 |
| 86 | 38 | 1 | 74 | 64 | 1548 | 172 | 23 | 23 | 6 | 58.77778 |
| 87 | 17 | 1 | 24 | 58 | 1566 | 174 | 23 | 23 | 6 | 58.77778 |
| 88 | 64 | 1 | 38 | 78 | 1584 | 176 | 23 | 23 | 6 | 58.77778 |

Exact scores are \(484/9\) and \(529/9\), respectively.

### Family W8 — 3 × 8 polynomial matrices

Parameters: \((P,F,G,H,J,K,L)\). The coordinate \(G\) here is an integer shift parameter.

\[
n=8P,\qquad k=2P+4,\qquad w=8.
\]

Define

```python
u = [
    0, G-K, -F+G-K, G-H+J-L,
    J-L, G-H+J-K-L, -F+G+J-K-L, G
]

v = [
    0, -F+G+J-K, -F+G, -H+J,
    -H+J-L, -F+G-H+J-K, -F+G-H+J-L, J
]

x = F-G+K
y = H-J+L

pi = [7,2,1,4,3,6,5,0]
h  = [0,x,x,y,y,x+y,x+y,0]
```

Exact polynomial matrices:

\[
A=
\begin{pmatrix}
1&1&1&1&1&1&1&1\\
t^{-u_0}&t^{-u_1}&t^{-u_2}&t^{-u_3}&t^{-u_4}&t^{-u_5}&t^{-u_6}&t^{-u_7}\\
t^{-v_0}&t^{-v_1}&t^{-v_2}&t^{-v_3}&t^{-v_4}&t^{-v_5}&t^{-v_6}&t^{-v_7}
\end{pmatrix}.
\]

\[
B_{0,\pi(j)}=t^{h_j},\quad
B_{1,\pi(j)}=t^{h_j+u_j},\quad
B_{2,\pi(j)}=t^{h_j+v_j}.
\]

| P | F | G | H | J | K | L | n | k | dX | dZ | w | kd²/n |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 189 | 60 | 131 | 54 | 72 | 68 | 179 | 1512 | 382 | 24 | 24 | 8 | 145.52381 |
| 193 | 112 | 22 | 140 | 55 | 142 | 168 | 1544 | 390 | 24 | 24 | 8 | 145.49223 |
| 194 | 80 | 152 | 100 | 82 | 31 | 161 | 1552 | 392 | 24 | 24 | 8 | 145.48454 |
| 196 | 178 | 171 | 52 | 128 | 116 | 157 | 1568 | 396 | 24 | 24 | 8 | 145.46939 |
| 197 | 6 | 99 | 87 | 176 | 49 | 48 | 1576 | 398 | 24 | 24 | 8 | 145.46193 |
| 198 | 21 | 166 | 22 | 126 | 38 | 23 | 1584 | 400 | 24 | 24 | 8 | 145.45455 |
| 200 | 23 | 131 | 83 | 199 | 126 | 161 | 1600 | 404 | 24 | 24 | 8 | 145.44000 |

Exact score formula:

\[
\boxed{\frac{kd^2}{n}=144+\frac{288}{P}}.
\]

For both families, \(D^2=I\) exchanges the X and Z check spaces, proving \(d_X=d_Z\).

## 2. Weight-5 exclusion theorem

**Theorem (computer-assisted).** Every binary abelian two-block group-algebra CSS code with block support weights \(2+3\), \(n\le1600\), and \(k>0\) satisfies

\[
\boxed{\frac{kd^2}{n}<12}.
\]

This restriction concerns abelian two-block constructions. It does not extend to arbitrary weight-5 CSS codes, non-abelian group algebras, or general lifted products.

### Proof summary

**Step 1. Normalize the supports.**

After monomial translations and restriction to a connected component, write

\[
A=1+g,\qquad B=1+u+v,
\]

with \(G=\langle g,u,v\rangle\) abelian.

Set

\[
\ell=\operatorname{ord}(g),\qquad
Q=G/\langle g\rangle,\qquad m=|Q|.
\]

Let \(T\) denote multiplication by \(1+\bar u+\bar v\) on \(\mathbb F_2[Q]\), and let \(s=\dim\ker T\).

**Step 2. Compute homology and obtain an elementary distance bound.**

Both \(\ker A\) and \(\operatorname{coker}A\) identify with the quotient algebra, with \(B\) inducing \(T\). Consequently,

\[
n=2m\ell,\qquad k=2s.
\]

Some full \(g\)-orbit is a nontrivial logical because \(T\) is singular. Thus

\[
d\le\ell.
\]

Every column of \(T\) is nonzero, and every row has weight at most three. A row basis must cover every column, giving

\[
\operatorname{rank}T\ge m/3,\qquad s\le2m/3.
\]

**Step 3. Reduce to finitely many quotient groups.**

Assuming \(kd^2/n\ge12\) implies

\[
12m\le s\ell,\qquad m\ell\le800.
\]

Hence

\[
\ell\ge18,\qquad m\le44.
\]

Normalize \(\bar u\) to have maximum order among the three support differences. Enumerate presentations

\[
Q=\langle\bar u,\bar v\mid
\bar u^a=1,\ \bar v^b=\bar u^c,\ 
[\bar u,\bar v]=1\rangle,
\]

where \(ab=m\), \(0\le c<a\).

Exactly 16 quotient triples survive the order, rank and length filters:

```text
(a,b,c;s)
(3,1,2;2)
(6,1,2;2)
(6,1,5;2)
(7,1,3;3)
(7,1,5;3)
(3,3,0;2)
(9,1,2;2)
(9,1,5;2)
(9,1,8;2)
(6,2,4;4)
(14,1,3;3)
(14,1,5;3)
(14,1,10;3)
(14,1,12;3)
(15,1,4;4)
(15,1,12;4)
```

**Step 4. Construct sparse logical operators.**

Every lift admits parameters \(I,J\) satisfying

\[
u^a=g^I,\qquad v^b=u^cg^J.
\]

For \(q\in\{1,2,4\}\), use tiles

\[
y_i=h_iB^{q-1}.
\]

The binary Frobenius identity gives

\[
By_i=h_i(1+u^q+v^q),
\]

with tile costs bounded by \(1,3,9\), respectively.

Pair endpoints over each quotient element and align the tile heights along a spanning tree. Each remaining edge has height difference

\[
z=\alpha I+\beta J.
\]

Connect its endpoints by a vertical path of length \(|z-t\ell|\). The resulting operator satisfies

\[
Ax=By.
\]

Nontriviality follows either from nonzero quotient projection of \(y\), or from the orbit-winding parity vector lying outside \(\operatorname{im}T\).

**Step 5. Exhaust the continuous lift parameters.**

Cover \((I/\ell,J/\ell)\in(\mathbb R/\mathbb Z)^2\) using \(480^2\) centered square cells.

For each paired edge choose the nearest winding integer \(t\) at the cell center \((X/L,Y/L)\), where \(L=480\). Then

\[
2L\frac{|z-t\ell|}{\ell}
\le
2|\alpha X+\beta Y-Lt|+|\alpha|+|\beta|.
\]

Let \(D\) be the sum of these integer bounds and \(w_0\) the tile cost. The constructed logical satisfies

\[
d\le w_0+\frac{\ell D}{2L}.
\]

Check the strict integer inequality

\[
s(2Lw_0+\ell D)^2
<
12m\ell(2L)^2
\]

at both endpoints of

\[
\left\lceil\frac{12m}{s}\right\rceil
\le\ell\le
\left\lfloor\frac{800}{m}\right\rfloor.
\]

Convexity establishes the inequality throughout each interval.

The integer cover computation exhausted all 16 surviving quotient triples using two- and four-tile combinations with tile budgets at most 14. Every cell was covered, contradicting the assumed score. \(\square\)

This is a computational proof summary. The finite-cover computation has not been formalized in Lean.

## 3. Standalone Python reconstruction and verifier

Save as `cloud37.py`. Requires Python 3.10+, standard library only. It reconstructs all 13 binary matrices, verifies commutation, ranks, dimensions, weights and duality, and optionally exports sparse JSON.

```python
#!/usr/bin/env python3
import json
import sys
from pathlib import Path
from fractions import Fraction

# (weight, period, shift coordinates...)
SPECS = [
    (6,55,44,1,8,30),
    (6,84,47,1,69,56),
    (6,85,74,1,61,39),
    (6,86,38,1,74,64),
    (6,87,17,1,24,58),
    (6,88,64,1,38,78),
    (8,189,60,131,54,72,68,179),
    (8,193,112,22,140,55,142,168),
    (8,194,80,152,100,82,31,161),
    (8,196,178,171,52,128,116,157),
    (8,197,6,99,87,176,49,48),
    (8,198,21,166,22,126,38,23),
    (8,200,23,131,83,199,126,161),
]

def six(b,c,d,e):
    A = [
        [(0,0),(6,0),(7,0),(8,0),(10,0),(17,-2*d)],
        [(4,0),(8,0),(9,-2*d),(13,-b-d),(16,-d),(17,-d)],
        [(2,0),(5,0),(6,0),(10,e),(11,c-2*d),(14,-b+c-3*d)],
        [(2,0),(4,b),(5,b+d),(7,0),(9,b+e),(16,b+e)],
        [(3,0),(6,0),(8,2*d),(13,d),(14,0),(15,0)],
        [(0,0),(1,b),(2,b-c+2*d),(4,b-d),(11,b+e),(15,b)],
        [(3,0),(10,2*d),(11,c),(12,c),(15,c),(16,c)],
        [(1,0),(3,d),(7,d),(12,2*d),(14,e),(17,0)],
    ]
    return A, [(j+9)%18 for j in range(18)], [0]*18

def eight(F,G,H,J,K,L):
    u = [0,G-K,-F+G-K,G-H+J-L,J-L,
         G-H+J-K-L,-F+G+J-K-L,G]
    v = [0,-F+G+J-K,-F+G,-H+J,-H+J-L,
         -F+G-H+J-K,-F+G-H+J-L,J]
    x,y = F-G+K,H-J+L
    A = [[(j,-s) for j,s in enumerate(row)]
         for row in ([0]*8,u,v)]
    return A,[7,2,1,4,3,6,5,0],[0,x,x,y,y,x+y,x+y,0]

def matrices(w,p,*args):
    A,pi,h = (six if w==6 else eight)(*args)
    n = len(pi)*p
    D = [pi[j]*p+(h[j]-r)%p
         for j in range(len(pi)) for r in range(p)]
    assert sorted(D)==list(range(n))
    assert all(D[D[q]]==q for q in range(n))
    X = [sorted(j*p+(r+s)%p for j,s in row)
         for row in A for r in range(p)]
    Z = [sorted(D[q] for q in row) for row in X]
    return X,Z,D

def bits(row):
    return sum(1<<q for q in row)

def rank(rows):
    piv = {}
    for v in rows:
        while v:
            i = v.bit_length()-1
            if i not in piv:
                piv[i] = v
                break
            v ^= piv[i]
    return len(piv)

def verify(spec):
    w,p,*args = spec
    X,Z,D = matrices(*spec)
    n = len(D)
    d = 22 if p==55 else (23 if w==6 else 24)
    expected_k = 2*p if w==6 else 2*p+4
    for H in (X,Z):
        assert all(len(set(r))==len(r)==w for r in H)
        assert all(0<=q<n for r in H for q in r)
        step = 1 if H is X else -1
        for i,row in enumerate(H):
            rot = sorted(q//p*p+(q+1)%p for q in row)
            assert rot==H[i//p*p+(i+step)%p]
    assert all(sorted(D[q] for q in r)==z for r,z in zip(X,Z))
    bx,bz = list(map(bits,X)),list(map(bits,Z))
    assert all((x&z).bit_count()%2==0 for x in bx for z in bz)
    rx,rz = rank(bx),rank(bz)
    k = n-rx-rz
    assert rx==rz==(8*p if w==6 else 3*p-2)
    assert k==expected_k
    score = Fraction(k*d*d,n)
    print(f"[[{n},{k},{d}]] w={w} ranks={rx},{rz} "
          f"score={score} ({float(score):.8f}) CSS=PASS")
    return dict(n=n,k=k,w=w,period=p,shifts=args,
                dX=d,dZ=d,checks={"X":X,"Z":Z})

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for spec in SPECS:
        R = verify(spec)
        if "--export" in sys.argv:
            out = Path("cloud37")
            out.mkdir(exist_ok=True)
            name = f"{R['n']}-{R['k']}-{R['dX']}.json"
            (out/name).write_text(json.dumps(R,indent=1))
    print("All 13 CSS constructions verified.")
```

Run:

```bash
python3 cloud37.py
python3 cloud37.py --export
```

### Expected rank transcript

```text
n     k    d   w   rankX  rankZ
990   110  22  6    440    440
1512  168  23  6    672    672
1530  170  23  6    680    680
1548  172  23  6    688    688
1566  174  23  6    696    696
1584  176  23  6    704    704
1512  382  24  8    565    565
1544  390  24  8    577    577
1552  392  24  8    580    580
1568  396  24  8    586    586
1576  398  24  8    589    589
1584  400  24  8    592    592
1600  404  24  8    598    598
```

**Verification boundary:** The compact script checks the algebraic constructions and dimensions. The supplied distances are the results of the previous exhaustive C++17 runs. This script does not independently recompute minimum distances. Its optional JSON export is a reconstruction format for local formalization, without challenge-specific provenance or witness fields.