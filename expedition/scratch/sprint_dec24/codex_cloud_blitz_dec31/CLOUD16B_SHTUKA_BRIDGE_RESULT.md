# Exact bridge between `ShtukaCondition` and `ShtukaOf`

**Verdict.** The two definitions share a dilation operator. The moving-leg problem admits an exact combinatorial characterization, and the height-flag problem admits a finite arithmetic prototype with genuine noncommuting Frobenius witnesses. A tensor-complexity bridge requires an additional compatibility condition.

The reconstructed verifier passed under **Python 3.12 and `python3 -O`**, using exclusively integer arithmetic.

## Executive verdict

| Level | Result | Status |
|---|---|---|
| N0 | Dilation, two-flag splitting, determinant balance, classical tensor-rank bounds | Standard |
| N1 | Necessary and sufficient leg-path criterion | Proved below for the stated flag data |
| N1 | Finite seven-axiom prototype with genuine Frobenius matrices | Constructed |
| N1 | Exact uniqueness criterion and minimal failure examples | Proved and checked |
| N1 | Height-rank inequality and sharp conditional leg bound | Proved and checked |
| N2 | Comparison preserving actual ultrafilter fibres, Gaussian heights and Gestalten | Open here |

N1 denotes an exact result established in this report, without a claim of historical priority.

## 1. The structural bridge

### 1.1 Shared operator and obstruction — N0

On positive indices both definitions use the pullback

\[
(D_cX)(u)=X(u/c),\qquad D_cD_d=D_{cd}.
\]

This is translation by \(-\log c\) in logarithmic coordinates. It commutes with pointwise maps of filtration spaces.

- `ShtukaCondition` prescribes the defects of \(D_tT=T\) along finitely many moving intervals.
- Ax 2 compares \(D_{1/m}Z\) with \(Z\) generically.
- Ax 4 adds conjugation and bounded transport for arbitrary Frobenius powers.

**Compact-support obstruction.** Suppose a proposed comparison preserves and reflects triviality, and realizes Frobenius transport as exact isomorphisms

\[
T(p^ju)\cong T(u),\qquad j\ge0
\]

for every \(u>0\) and some \(p>1\). Compact support makes the left side trivial for sufficiently large \(j\). Hence \(T\) is everywhere trivial.

Consequently no such faithful comparison accommodates nonzero legs. This argument does not establish a contradiction with the original Ax 4, whose fibrewise boundedness and generic equivalences are weaker.

### 1.2 Exact leg feasibility theorem — N1

Use the stated finite decreasing filtrations \(P^0=D\), \(P^{i\gg0}=0\), with trivial filtration concentrated in weight zero.

**Theorem.** Prescribed nonzero leg types are realizable precisely when their entries admit permutations \(v_i\) satisfying

\[
\boxed{
S_j=\sum_{i=1}^jv_i\in\mathbb N^n
\quad(1\le j\le m),\qquad S_m=0.
}
\]

This characterizes the filtration data specified in the question. Additional geometric restrictions on admissible jets would require checking the converse separately.

**Proof.**

First, \(T\) is constant on each gap between legs. For sufficiently close \(x<y\) inside a gap, choose an allowed \(t\) just above \(y/x\), using density, so that \(y/t\) lies in the interval of left constancy at \(x\). The dilation condition gives \(T(y)=T(x)\). Chain these comparisons along the gap.

Left constancy attaches each leg to its preceding gap. Compact support gives a chain

\[
P_0=\mathbf0,\ P_1,\ldots,P_m=\mathbf0,
\qquad \operatorname{pos}(P_{i-1},P_i)=\lambda_i.
\]

For two consecutive flags the integers \(m_{ab}\) count transitions \(a\to b\) by simultaneous splitting of two filtrations. Their row and column sums are the respective graded dimensions.

Match incoming and outgoing copies at each intermediate weight. The resulting \(n\) paths start and end at zero, stay nonnegative, and have increments equal to the entries of each leg type.

Conversely, given such paths, fix a basis \(e_1,\ldots,e_n\) and define

\[
P_j^a=\operatorname{span}\{e_r:S_{j,r}\ge a\}.
\]

Use these flags successively on the gaps. Choose \(1+\varepsilon\) below every successive leg ratio, ensuring that a dilation crosses at most one leg. All three geometric conditions follow. \(\square\)

### 1.3 Conservation laws and higher-rank obstructions

Write \(\delta_i=\sum_{\lambda\in\lambda_i}\lambda\) and \(H_j=\sum_{i\le j}\delta_i\). Then

\[
\boxed{\sum_i\delta_i=0,\qquad H_j\ge0.}
\]

The multiplicative determinant identity is \(\prod_iq^{\delta_i}=1\) for every \(q>0\).

There is also a leg-location identity

\[
\boxed{
\prod_i a_i^{\delta_i}
=\prod_{j<m}(a_j/a_{j+1})^{H_j}<1
}
\]

for every nonempty realizable chain. Indeed \(H_j\) is the total weight, positive somewhere. Equivalently,

\[
-\sum_i\delta_i\log a_i
=\int_0^\infty\operatorname{wt}(T(u))\,d\log u.
\]

**Total balance is insufficient.** In dimension two put

\[
u=(0,1),\qquad v=(-1,1),\qquad w=(-1,0).
\]

| Leg sequence | Result |
|---|---|
| \(u,v,v,w\) | Realizable |
| \((0,2),v,(-2,0)\) | Balanced, impossible |
| \(u,(-2,2),v,w\) | Coordinate sums can vanish, but a negative intermediate weight is unavoidable |

The first sequence admits three distinct intermediate lines in a two-dimensional space. These cannot all be simultaneously coordinate lines. Nevertheless its types also admit a split realization.

The second sequence cannot recover the weights \((0,2)\) required before its last leg.

Thus the adjacent Bruhat intersection tables yield genuine obstructions beyond determinant balance. The path proof establishes sufficiency for these prescribed differences alone. Additional Hall or Littlewood–Richardson constraints would require extra structure or prescribed endpoints beyond this problem.

## 2. Exact finite height-flag model — N1

### 2.1 Explicit finite conventions

Take one residue level over \(k=\mathbf F_\ell\), one place, and a \(d\)-dimensional algebra \(A\). Allow arbitrary subspaces \(B_s\subseteq A\) independently at positive integer scales. Generic equivalence is replaced by equality.

Define the increasing real filtration

\[
F_b(B)=
\begin{cases}
0&b<0,\\
B&0\le b<1,\\
A&b\ge1.
\end{cases}
\]

In adapted coordinates take the full Minkowski lattice \(\mathbb Z^d\), assigning basis weights \(w_i=0\) on \(B\) and \(1\) on its complement. Its squared norm is

\[
Q(z)=\sum_i4^{w_i}z_i^2.
\]

The span of reductions of vectors with \(Q(z)\le4^{\lfloor b\rfloor}\) is precisely \(F_b(B)\). The tensor powers have the explicit diagonal quadratic forms

\[
Q_t(z)=\sum_{\mathbf i}4^{\sum_jw_{i_j}}z_{\mathbf i}^2.
\]

The inverse image of \(B\) under reduction has index \(\ell^{d-\dim B}\). These give full local lattices and canonical tensor filtrations. They constitute our finite Minkowski replacement for Ax 3.

Put

\[
L(x)(z)=\tau(zx),\qquad
\operatorname{ht}_\tau(B)=\dim L(B).
\]

For perfect trace this is exactly \(\dim B\).

| Axiom | Finite test |
|---|---|
| 1 | \(U=h^2,\ 1\le m\le s\), giving \(\operatorname{ht}_\tau(B_s)\le sh/m\) for every such \(m\), equivalently height at most \(h\) |
| 2 | \(B_{ms}=B_s\) |
| 3 | Full inverse-image lattices and the tensor norms above |
| 4 | Equality of filtrations under Frobenius conjugation in both directions for all powers |
| 5 | With \(\theta=1/\log P\), require \(F_p\in F_{\theta\log p}(B_s)\) |
| 6 | Unique family among all competitors satisfying tests 1 and 5 |
| 7 | Filtered multiplication, unit and trace duality with scalar target jumping at 1 |

All comparisons in test 5 reduce to the integer condition \(p<P\). No logarithm is numerically evaluated.

### 2.2 Uniqueness theorem

Let

\[
W=\operatorname{span}_k\{\rho(F_p):p<P,\ p\text{ unramified}\}.
\]

For perfect trace, the candidates are exactly

\[
W\subseteq B_s,\qquad \dim B_s\le h.
\]

Consequently existence and uniqueness hold precisely when

\[
\boxed{\dim W=\min(h,d).}
\]

The proof is basis extension. If there is available dimension outside \(W\), adjoining one vector produces a second candidate.

For degenerate trace and \(W\ne A\), the corresponding necessary and sufficient criterion is

\[
\boxed{\dim L(W)=h,\qquad \ker L\subseteq W.}
\]

Indeed any extra vector in the kernel costs zero height. Otherwise, once the height is saturated, every extension increases height.

### 2.3 When transport and duality follow

Uniqueness makes the family constant, proving test 2.

Test 4 follows precisely when every Frobenius normalizes \(W\). For perfect trace, test 7 follows precisely when

\[
1\in W,\qquad WW\subseteq W,\qquad W=W^\perp.
\]

For the duality statement let \(\beta_b=0\) for \(b<1\) and \(k\) otherwise. Boundedness at exponent \(b\) means

\[
\tau(F_c(B)x)\subseteq\beta_{c+b}
\quad\text{for every }c.
\]

Its solution spaces are respectively \(0,W^\perp,A\) in the three filtration ranges. Thus equality with the original filtration is equivalent to self-annihilation.

A scalar target jumping at **zero** instead admits every \(x\) at exponent zero. This destroys self-duality for every proper short subspace.

Uniqueness alone does not imply these additional algebraic properties.

### 2.4 Genuine noncommuting Frobenius realization

Take the splitting field of

\[
f(X)=X^3-4X^2-X-3
\]

and adjoin \(\sqrt{-311}\). Irreducibility modulo 2 and discriminant \(-1207\) give Galois group \(S_3\) for the cubic splitting field. Its quadratic subfield differs from the adjoined one, giving \(S_3\times C_2\).

Represent \(S_3\) by

\[
r=\begin{pmatrix}0&-1\\1&-1\end{pmatrix},
\qquad
s=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\]

and the central involution \(g\) by swapping two blocks. This representation is integral and lifts to \(\mathbb Z_{13}\).

Modulo 13 take

\[
A=M_2(\mathbf F_{13})[C_2]\subset M_4(\mathbf F_{13}),
\qquad \tau(X+Yg)=\operatorname{tr}Y.
\]

The exact splitting computations are

| \(p\) | Cubic roots mod \(p\) | Quadratic sign | Chosen Frobenius |
|---:|---:|:---:|---|
| 2 | 0 | + | \(r\) |
| 3 | 1 | + | \(s\) |
| 5 | 1 | + | \(rs\) |
| 7 | 3 | + | \(1\) |
| 11 | 0 | − | \(rg\) |

The first four matrices have absolute basis determinant \(3\). Multiplication by the fifth supplies the other four dimensions, with combined determinant of absolute value \(9\).

Set \(P=11,\ h=4\). Then

\[
W=M_2(\mathbf F_{13})\subset A.
\]

This even matrix algebra is normalized by every Frobenius, contains the unit, and is self-annihilating under the perfect cross pairing

\[
\tau((X+Yg)(X'+Y'g))=\operatorname{tr}(XY'+YX').
\]

**All seven finite tests hold**, including transport for arbitrarily large powers.

For comparison, using only the first short witness with \(P=3,h=1\) uniquely selects \(\langle r\rangle\). It fails normalization by \(s\) and excludes the unit. This demonstrates why Ax 4 and Ax 7 need their own structural hypotheses.

### 2.5 Minimal counterexamples

Take \(A=\mathbf F_2[C_2]\) in its regular matrix representation, \(g^2=1\), with

\[
\tau(a+bg)=b,\qquad h=1,\quad P=5.
\]

For \(\mathbf Q(\sqrt{-2})\), 3 splits and 5 is inert. Thus \(W=\langle1\rangle\). The same seven-test argument applies.

There are exactly five subspaces.

| Selection tests | Number of candidates | Distinct witnesses |
|---|---:|---|
| Both, perfect trace | 1 | \(\langle1\rangle\) |
| Drop low height | 2 | \(\langle1\rangle,A\) |
| Drop shortness | 4 | \(\langle1\rangle,\langle g\rangle\) |
| Degenerate augmentation trace \(\tau'(a+bg)=a+b\) | 2 | \(\langle1\rangle,A\) |

The augmentation pairing has rank one. Both latter lattices consequently have trace-height one.

Dimension two is minimal with a nonempty short witness list, since an invertible witness spans any one-dimensional algebra.

**Logical limitation — N0.** If height, shortness and equivalence are all trace-independent, changing trace cannot affect Ax 6. The third counterexample necessarily uses the explicitly declared trace-dependent height. Competitors in Ax 6 need only satisfy the retained selection tests.

## 3. Arithmetic tensor complexity

### 3.1 Rank versus height — N0/N1

Let \(S=\mathbb Z/\ell^n\), let \(A\) be free of rank \(d\), and let \(R\) denote its minimal bilinear multiplication rank over \(S\). Assume a short direct summand of rank \(h\) satisfying the perfect finite Ax 7 above.

Then

\[
\boxed{d=2h,\qquad 2h\le R\le4h^2-2h+1.}
\]

**Proof.** Perfect pairing and self-annihilation give \(d=2h\). Applying trace to any multiplication decomposition produces a perfect bilinear form, requiring at least \(d\) terms after residue reduction.

For the upper bound choose a basis beginning with \(1\). Compute the \((d-1)^2\) products off the unit row and column, \(x_0y_0\), and

\[
(x_0+x_i)(y_0+y_i),\qquad i>0.
\]

Subtracting diagonal products recovers every mixed sum \(x_0y_i+x_iy_0\), which multiplies the same basis vector. This costs \(d^2-d+1\) products. \(\square\)

In particular the least positive integer \(h\) satisfying \(4h^2-2h+1\ge R\) is a necessary height. Exactly \(h\) additional dimensions enter at filtration degree one.

| Algebra | Short part and trace | \(h\) | \(R\) | Minimum legs with \(h\) slots |
|---|---|---:|---:|---:|
| \((\mathbb Z/25)[x]/(x^2-x)\) | Constants, \(x\)-coefficient | 1 | 2 | 4 |
| \(\mathbf F_2[C_2]\) | Constants, \(g\)-coefficient | 1 | 3 | 6 |
| \(M_2(\mathbf F_2)\) | \(\langle I,E_{12}\rangle\), ordinary trace | 2 | 7 | 8 |
| Five-prime algebra | Even part, odd trace | 4 | 14 | 8 |

The first three attain the integer height lower bound.

Evaluation at 0 and 1 gives rank two in the first example. The second algebra is the dual numbers, with a three-product formula. Strassen gives seven for the third. Evaluation at \(g=\pm1\) splits the last into two matrix blocks.

The standard Alder–Strassen lower bound \(R\ge2d-t\) over a field, with \(t\) maximal two-sided ideals, gives respectively \(3,7,14\) for the last three examples. Reduction and integral Strassen also give rank seven for \(M_2(S)\) at every level, independently of flag existence.

### 3.2 Sharp conditional moving-leg bound — N1

**Rank alone forces no leg complexity.** The two original definitions contain no assignment of scalar multiplication gates to geometric legs. An unrelated two-leg excursion is possible for arbitrarily large algebra rank.

Impose the following additional compatibility rule. Use \(N\) binary jet coordinates over \(\mathbb Q\), allowing one scalar product of linear forms per newly active coordinate, with free linear processing and storage.

Then

\[
\boxed{
R\le\sum_{i,j}\max(\lambda_{ij},0)
\le N\lfloor m/2\rfloor,\qquad
m_{\min}=2\lceil R/N\rceil .
}
\]

Every binary path must return to zero after each activation. This proves the upper capacity bound. Alternating all coordinates on and off schedules an optimal decomposition in batches, proving sharpness.

The table uses \(N=h\), interpreting a basis of the dual of \(A/W\) as formal rational coordinate labels. Arithmetic operations remain over \(S\).

This scheduling rule is additional structure. The unique constant finite height family itself has no scale jumps.

## 4. Standalone exact verifier

Reconstructed from the supplied notes and executed successfully in both interpreter modes. It checks the finite witnesses, multiplication formulas, all five minimal candidates, scalar-target duality, tensor weights and optimal schedules for widths one through four.

The general proofs and classical tensor-rank lower bounds above are mathematical inputs.

```python
from itertools import permutations, product

def check(c):
    if not c:
        raise RuntimeError("check failed")

def paths(*legs):
    z = (0,)*len(legs[0])
    states = {z}
    for leg in legs:
        states = {w for v in states for p in permutations(leg)
                  if min(w := tuple(a+b for a,b in zip(v,p))) >= 0}
    return z in states

u,v,w = (0,1),(-1,1),(-1,0)
check(paths(u,v,v,w))
check(not paths((0,2),v,(-2,0)))
check(not paths(u,(-2,2),v,w))

def det(rows):
    if not rows:
        return 1
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in rows[1:]])
               for i,x in enumerate(rows[0]) if x)

def base(d):
    return [tuple(int(i==j) for j in range(d)) for i in range(d)]

def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))

def mat(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def crossed(x,y):
    a,b=x[:4],x[4:]
    c,d=y[:4],y[4:]
    return plus(mat(a,c),mat(b,d))+plus(mat(a,d),mat(b,c))

def quad(x,y):
    a,b=x
    c,d=y
    return (a*c,a*d+b*c+b*d)

def group(x,y):
    a,b=x
    c,d=y
    return (a*c+b*d,a*d+b*c)

# Ordered basis, first half short
def flag(q,B,mul,tr):
    h=len(B)//2
    G=[[tr(mul(x,y)) for y in B] for x in B]
    check(G==list(map(list,zip(*G))) and det(G)%q in (1,q-1))
    check(det(B)%q in (1,q-1))
    for x,y in product(B[:h],repeat=2):
        check(tr(mul(x,y))%q==0)
        for z in B[:h]:
            check(tr(mul(mul(x,y),z))%q==0)

P=[2,3,5,7,11]
def squares(p):
    return {x*x%p for x in range(p)}
check(-311%8==1 and all(-311%p for p in P))
check([(-311%p in squares(p)) for p in P[1:]]==[True]*3+[False])
a,b,c=-4,-1,-3
D=a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
check(D==-1207 and all(D%p for p in P))
check([sum((x**3+a*x*x+b*x+c)%p==0 for x in range(p))
       for p in P]==[0,1,1,3,0])
I=(1,0,0,1)
r,s=(0,-1,1,-1),(0,1,1,0)
t=mat(r,s)
H=[r,s,t,I]
check(mat(mat(r,r),r)==mat(s,s)==mat(t,t)==I)
check(t!=mat(s,r) and abs(det(H))==3)
check(mat(s,mat(r,s))==mat(r,r) and mat(r,r)[0]%13!=0)
Z=(0,)*4
check(abs(det([x+Z for x in H]+[Z+mat(x,r) for x in H]))==9)
flag(13,base(8),crossed,lambda x:x[4]+x[7])
for g in H:
    inv=mat(r,r) if g==r else g
    for x in base(8):
        y=crossed(crossed(Z+g,x),Z+inv)
        check((y[4:]==Z)==(x[4:]==Z))
        check(crossed(crossed(Z+inv,y),Z+g)==x)

# F2[C2], bits in order 1,g
check((-2)%3 in squares(3) and (-2)%5 not in squares(5))
spaces=[{0},{0,1},{0,2},{0,3},set(range(4))]
def count(low=True,short=True,bad=False):
    def image(x):
        i,j=x%2,x//2
        return (i^j,i^j) if bad else (j,i)
    return sum((not low or len(set(map(image,B)))<=2)
               and (not short or 1 in B) for B in spaces)
check([count(),count(False),count(True,False),count(bad=True)]==[1,2,4,2])
flag(2,base(2),group,lambda x:x[1])
flag(25,base(2),quad,lambda x:x[1])
E,F,G,J=base(4)
flag(2,[I,F,G,J],mat,lambda x:x[0]+x[3])

# Exhaust M2(F2) at both scalar degrees
for k,size in [(-1,1),(0,4),(1,16)]:
    def ok(x,L):
        for i,y in enumerate([I,F,G,J]):
            z=mat(y,x)
            if k+i//2<L and (z[0]+z[3])%2:
                return False
        return True
    X=list(product(range(2),repeat=4))
    check(sum(ok(x,1) for x in X)==size)
    if k==0:
        check(all(ok(x,0) for x in X))
        check(all(ok(x,1)==(x[0]==x[3] and x[2]==0) for x in X))

def formulas(x,y):
    a,b=x[:2]
    e,f=y[:2]
    if len(x)==2:
        p,q,z=a*e,b*f,(a+b)*(e+f)
        yield (p,z-p)
        yield (p+q,z-p-q)
    else:
        c,d=x[2:]
        g,h=y[2:]
        A=(a+d)*(e+h)
        B=(c+d)*e
        C=a*(f-h)
        D=d*(g-e)
        L=(a+b)*h
        M=(c-a)*(e+f)
        N=(b-d)*(g+h)
        yield (A+D-L+N,C+L,B+D,A-B+C+M)

for n in (2,4):
    for x,y in product(base(n),repeat=2):
        fs=(quad,group) if n==2 else (mat,)
        for f,z in zip(fs,formulas(x,y),strict=True):
            check(f(x,y)==z)

# Split M2[C2] and interpolate modulo 13
for x,y in product(base(8),repeat=2):
    def at(a,t):
        return plus(a[:4],tuple(t*b for b in a[4:]))
    P,M=(next(formulas(at(x,t),at(y,t))) for t in (1,-1))
    out=tuple(7*(p+t*m)%13 for t in (1,-1) for p,m in zip(P,M))
    check(out==crossed(x,y))

# Tensor squared lengths
weights=[0]*4+[1]*4
check([sum(4**(i+j)<=4**k for i,j in product(weights,repeat=2))
       for k in range(3)]==[16,48,64])

for h,R in [(1,2),(1,3),(2,7),(4,14)]:
    check(2*h<=R<=4*h*h-2*h+1)
    if h<=2:
        check(4*(h-1)**2-2*(h-1)+1<R)
    for n in range(1,5):
        dp={0:0}
        m=2*((R+n-1)//n)
        for i in range(1,m+1):
            nxt={}
            for a,v in dp.items():
                for b in range(1<<n):
                    if a!=b:
                        gain=(b & ~a).bit_count()
                        nxt[b]=max(nxt.get(b,0),v+gain)
            dp=nxt
            check((dp.get(0,0)>=R)==(i==m))
print("OK")
```

**Verified execution**

```text
python3       OK
python3 -O    OK
```

## 5. Remaining N2 gap

The missing infinite theorem would have to construct a comparison preserving the actual local fibres, their exponent calculus, trace-polarized Gaussian tensor filtrations and the Frobenius action, while specifying how generic equivalence retains or discards compact moving-leg defects.

The finite construction isolates exactly where additional information enters. The geometric side supplies path conservation. The arithmetic side supplies height saturation, normalization and trace polarity. The conditional complexity theorem connects them once multiplication gates receive explicit geometric meaning.

No equivalence of the original two shtuka definitions, or identification with integral spectral geometry, has been established.