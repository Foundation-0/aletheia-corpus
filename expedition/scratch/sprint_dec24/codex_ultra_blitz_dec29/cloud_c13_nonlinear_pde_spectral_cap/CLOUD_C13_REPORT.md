**Two computer-assisted proofs completed.** The Python verifier passed with exact rational arithmetic, all 179 adversarial mutations were rejected, and Lean 4.37.1 compiled all six arithmetic theorems with zero axiom dependencies.

[**CLOUD_C13_REPORT.md — complete, verified Markdown source**](https://chatgpt.com/space/page_01f992f77efc8191a40f873c625b0653)

I cloned `Foundation-0/physics0` into memory and inspected commit `a83b24953312f65c6359ff72f0113ddac48e6427`. The workspace is read-only, so I preserved the report as a private Markdown source document and verified its contents after saving. No repository commit was made.

The two results qualify as **N1 candidates**. I cannot establish N2 priority from the literature examined. The Lean kernel covers the arithmetic implications, while the infinite-dimensional analytic arguments are supplied below.

---

# CLOUD_C13_REPORT.md

## 1. Two exact certificates

**Pattern theorem.** On the square torus of period $2\pi$ in both variables put $N=-\Delta$, $0<s\le1/1800$, $t=s^2$. The cubic Swift–Hohenberg equation

$$u_\tau=[-(N-4)(N-5)+t(1122-129N)]u-u^3$$

has a real steady branch $u=s v(t)$, even in each coordinate. It has no nonidentity translation symmetry. Exchanging coordinates cannot give a translate, even up to overall sign. Local uniqueness holds in the indicated even-even ball. The linear symbol is $\mu-(N-b)^2$ with $b=(9-129t)/2$ and $\mu=b^2-20+1122t$.

**Spectral theorem.** For the Friedrichs operator on the line

$$H=-d^2/dx^2+W(x),\qquad W(x)=(x^2-9)^2(1+x^2/36),$$

the first two levels are even and odd respectively, and $\lambda_3\ge12$. The splitting is about $2.71993347704811461\,10^{-14}$.

Let $D=10^{200}$, with the exact integers $E,O$ printed in both source files below. These are outward enclosures.

| Quantity | Interval | Decimal width | Status |
|---|---|---:|---|
| $\|v-c\|$ | $[0,1/200]$ | 0.005 | N1 candidate |
| $\|u-c/1800\|$ at $s=1/1800$ | $[0,1/360000]$ | $2.777\ldots\,10^{-6}$ | N1 candidate |
| $\lambda_1$ | $[E/D,(E+1)/D]$ | $10^{-200}$ | N1 candidate |
| $\lambda_2$ | $[O/D,(O+1)/D]$ | $10^{-200}$ | N1 candidate |
| $\lambda_2-\lambda_1$ | $[(O-E-1)/D,(O-E+1)/D]$ | $2\,10^{-200}$ | N1 candidate |

**Prior art.** N0 denotes established methods, N1 a candidate new instance or quantitative certificate, N2 a demonstrated research advance. No N2 or priority claim. The [physics0 snapshot](https://github.com/Foundation-0/physics0/tree/a83b24953312f65c6359ff72f0113ddac48e6427) was cloned into memory and searched across 820 files. No matching certificate surfaced. This check covers that snapshot only.

[Gameiro–Lessard, §5.2](https://www.math.mcgill.ca/jplessard/papers/DdimDomains.pdf) already validate 2D Swift–Hohenberg patterns on a rectangle. [Blanco–Lessard](https://arxiv.org/abs/2608.15613) treat a square with dihedral symmetry. The specific claim here concerns broken exchange symmetry at the joint shells 4 and 5 and the sign of a generated mode. Under $x=3z$, $(9/2)H$ has kinetic term $-\partial_z^2/2$ and potential $(729/8)(z^2-1)^2(z^2+4)$, in the [Friedberg–Lee–Zhao family](https://arxiv.org/abs/0709.1997) with $g=27/2,a=4$. Their ground-state iteration supplies no input here. See also [Nakao–Plum–Watanabe, ch. 10](https://doi.org/10.1007/978-981-13-7669-6_10) for eigenvalue bounds.

Other N0 comparators have different targets, including [van den Berg et al.](https://doi.org/10.1137/140984506) on connecting orbits, [Arioli–Koch](https://arxiv.org/abs/2009.12762) on Navier–Stokes Hopf bifurcation, [Chen–Hou](https://arxiv.org/abs/2305.05660) on blowup stability estimates and [Castro–Gómez-Serrano–Pascual-Caballo](https://arxiv.org/abs/2605.03920) on Burgers–Hilbert instability. No matched precision record or fluid singularity result is claimed.

## 2. Analytic proof

### Fourier contraction

Use complex Fourier coefficients with basis $e^{ik\cdot x}$, real and constant on independent sign orbits, and norm $\sum_k |v_k|(11/10)^{|k_1|+|k_2|}$. This closed weighted $\ell^1$ space is complete and a convolution algebra by the triangle inequality on indices. Products below denote convolution. Let $P$ keep the orbits

$$C=((2,0),(0,2),(1,2),(2,1)),\qquad Q=I-P.$$

The exact center $c$ has per-index values $(4,0,3,5)$ there and zero elsewhere. Thus $\bar u=sc$ and $a=\|c\|=6534/125$. Write $n=|k|^2$, $L=(n-4)(n-5)$, $B=1122-129n$. Off $P$, for $n<8$ the possibilities are $0,1,2$, giving $L=20,12,6$ and $|B|=1122,993,864$. For $n=8+j$, $j\ge0$, $L=12+7j+j^2$ and $|B|\le90+129j$. Consequently $\ell=\|L^{-1}Q\|\le1/6$ and $\|L^{-1}BQ\|\le144$.

The bounded formulation after scaling is

$$G_t(v)=(P(Bv-v^3),\,Qv-tL^{-1}Q(Bv-v^3)).$$

For $s>0$ its zeros are exactly the steady solutions in scaled coordinates, coefficient by coefficient. At $t=0$, $G_0(c)=0$. The head derivative $M=P(B-3c^2)P$ in orbit coordinates has inverse

$$R=\frac1{15840}\begin{pmatrix}105&0&-240&24\\0&330&0&0\\-120&0&400&-128\\12&0&-128&48\end{pmatrix}.$$

The verifier checks $RM=I$ and each weighted absolute column sum divided by the input orbit weight, giving $\|R\|\le m=1/20$. Set

$$A(y,z)=(R(y+3P(c^2z)),z),\qquad F_t=I-AG_t.$$

This triangular operator is invertible and $ADG_0(c)=I$. Its tail-input norm is at most $K=1+3ma^2$. With $f=L^{-1}Qc^3$ and $h=RP(c^2f)$,

$$F_t(c)-c=-t(3h,f),\quad D_0=3\|h\|+\|f\|=\frac{30116899991681916213581}{2792345692500000000}.$$

For $T=1/1800^2$, $r=1/200$ the following rational majorants hold.

$$Y_0=1/300\ge TD_0,\qquad Z_1=1/5\ge TK(144+3\ell a^2),$$

$$Z_2=16\ge(m+TK\ell)(6a+3r).$$

Indeed the change in $DG_t(c)$ from $t=0$ occurs only in the tail row and has norm at most $t(144+3\ell a^2)$. For $\|w\|\le r$ the cubic derivative changes by multiplication by $3(2cw+w^2)$ up to sign, of norm at most $(6a+3r)\|w\|$. Applying the two columns of $A$ gives the displayed bound. Thus the derivative norm on the ball is at most $q=Z_1+Z_2r=7/25$. The image radius is at most $71/15000$, with strict polynomial margin $-1/3750$. Banach gives existence and uniqueness. The analytic implicit function theorem applies since $I-DF_t$ is invertible by the Neumann series. Exponential summability gives holomorphy for $|\operatorname{Im}x_j|<\log(11/10)$, with termwise differentiation on smaller strips.

The first iterate has $(0,2)$ coefficient $-3t(4052525/6006)$. Its distance from the fixed point is at most $tD_0q/(1-q)$, strictly less than $2(11/10)^2$ times the absolute value of this coefficient for $t>0$. Hence $v_{0,2}<0$. Its modulus is at most $r$, whereas $v_{2,0}\ge4-r$. Translations preserve moduli. The nonzero indices $(2,0),(1,2),(2,1)$ generate $\mathbb Z^2$ since their two-row minors include 2 and $-3$. Thus the translation stabilizer is trivial.

### Spectral separation and Temple bound

The confining polynomial gives compact form embedding by local Rellich compactness and the vanishing mass bound outside large intervals from $\inf W$ there. Each parity sector is unitarily equivalent to a half-line problem with Neumann or Dirichlet condition at zero. Impose one extra trace condition $u(3)=0$. On $[0,2]$, $W\ge25$. On $[2,3]$ put $t=3-x$, and on $[3,\infty)$ put $t=x-3$. Write $g$ for the function in the new variable. For either interval use

$$\int(|g'|^2+(W-12)|g|^2)=\int(|g'-pg|^2+(W-12-p'-p^2)|g|^2)+[p|g|^2].$$

On the left take $p=1/t-4t+3t^3$, so $p(1)=0$. The remainder is

$$t^2[16(t-3/8)^2+11/4+9t^2(1-t^2)+(6-t)^2(3-t)^2/36]\ge0.$$

On the right take $p=1/t-4t$. The remainder is

$$t^2[20+12t+t^2+(6+t)^2(3+t)^2/36]\ge0.$$

At zero, $|g(t)|^2/t\le\int_0^t|g'|^2\to0$. Integrate first away from zero with compact support at infinity and pass to the limit, using cutoffs at infinity in the form norm. The code checks the identities by interpolation at nine distinct rational points after implicit clearing of $t^2$ denominators, degree at most eight. Thus the constrained form is at least 12 times the squared norm. Min–max gives a second level at least 12 in each parity.

Let $h_n=\mathrm{He}_n(6x)e^{-9x^2}$ for probabilists' Hermite polynomials. The recurrence and oscillator equation give

$$xh_n=(h_{n+1}+nh_{n-1})/6,\qquad Hh_n=(36n+99-1359x^2/4+x^4/2+x^6/36)h_n.$$

Indeed $-d^2/dx^2+324x^2$ has eigenvalue $36n+18$ here. For parity $p$ use $h_{2i+p}/(2^i i!)$. After dropping the common $\sqrt{2\pi}/6$ the Gram diagonal is $(2i+p)!/(2^i i!)^2$. The trial generator uses 560 coordinates and rational floors. Its accuracy is never assumed. The full product $Hv$ needs exactly three extra available coordinates because the potential raises degree by at most six. The code retains all of them.

For each trial set $\mu=\langle Hv,v\rangle/\|v\|^2$, $\sigma^2=\|Hv\|^2/\|v\|^2-\mu^2$. Opposite parity makes the two Ritz and Gram matrices diagonal. After normalization the first upper test is scalar and the joint upper test at $(O+1)/D$ checks both leading minors by Sylvester. For $k=E,O$ the verifier gives

$$k/D+1/(100D)\le\mu<(k+1)/D<7,\qquad 0\le\sigma^2<1/(100D).$$

In either parity the lowest level $\lambda\le\mu$ is the only one below 12. Integrating $(x-\lambda)(x-12)\ge0$ on the spectral support gives $(\mu-\lambda)(12-\mu)\le\sigma^2$. Therefore $\lambda\ge\mu-\sigma^2/(12-\mu)>k/D$. The disjoint intervals fix the order and subtraction gives the gap.

## 3. Python verifier

Run with `python3 -I -B -O verify.py`. The printed offset and variance are the floors of $1000(D\mu-k)$ and $10^{225}\sigma^2$. The suite changes center coefficients and signs, radii, both tail estimates, the square completion, endpoint integers and trial-vector signs. The count refers only to these tests.

```python
from fractions import Fraction as Q
from itertools import product
from math import factorial

def check(b):
    if not b:
        raise ValueError

def conv(a,b):
    d={}
    for (i,j),u in a.items():
        for (k,l),v in b.items():
            p=i+k,j+l
            d[p]=d.get(p,0)+u*v
    return d

def orbit(p):
    i,j=p
    return set(product((i,-i),(j,-j)))

C=[(2,0),(0,2),(1,2),(2,1)]
def expand(a):
    return {k:v for p,v in a.items() for k in orbit(p) if v}

def n(k):
    return sum(x*x for x in k)

def B(k):
    return 1122-129*n(k)

def L(k):
    return (n(k)-4)*(n(k)-5)

def norm(a):
    return sum(abs(v)*Q(11,10)**(abs(i)+abs(j)) for (i,j),v in a.items())

def matrix0(c):
    d=conv(c,c)
    return [[B(i)*(i==j)-3*conv(d,expand({j:1})).get(i,0)
             for j in C] for i in C]

R=[[Q(x,15840) for x in row] for row in
   [[105,0,-240,24],[0,330,0,0],[-120,0,400,-128],[12,0,-128,48]]]

def head(a):
    return expand({i:sum(r*a.get(k,0) for r,k in zip(row,C))
                   for i,row in zip(C,R)})

T=Q(1,1800**2)
Y,U,V=Q(1,300),Q(1,5),16
def pattern(co,r=Q(1,200),ell=Q(1,6),bnd=144):
    c=expand(dict(zip(C,co)))
    d=conv(c,c)
    b=conv(d,c)
    check(all(b.get(i,0)==B(i)*c.get(i,0) for i in C))
    M=matrix0(c)
    for i,row in enumerate(R):
        for j,col0 in enumerate(zip(*M)):
            check(sum(x*y for x,y in zip(row,col0))==(i==j))
    m=Q(1,20)
    for i in C:
        e=expand({i:1})
        check(norm(head(e))<=m*norm(e))
    f={i:Q(v,L(i)) for i,v in b.items() if L(i)}
    h=head(conv(d,f))
    D=norm(f)+3*norm(h)
    a=norm(c)
    K=1+3*m*a*a
    for k in product(range(3),repeat=2):
        if L(k):
            check(ell*L(k)>=1 and bnd*L(k)>=abs(B(k)))
    check(ell*12>=1 and bnd*12>=90 and bnd*7>=129)
    check(T*D<=Y and T*K*(bnd+3*ell*a*a)<=U)
    check((m+T*K*ell)*(6*a+3*r)<=V)
    check(r>0 and Y+U*r+V*r*r<r)
    q=U+V*r
    check(q<1 and D*q/(1-q)<2*Q(11,10)**2*3*h[0,2])
    return D,h[0,2]

def sos(c=3):
    def W(x):
        return (x*x-9)**2*(1+x*x/36)
    for i in range(1,10):
        t=Q(i,10)
        a=1/t-4*t
        b=a+c*t**3
        z=-1/t**2-4
        l=16*(t-Q(3,8))**2+Q(11,4)+9*t*t*(1-t*t)
        l+=(6-t)**2*(3-t)**2/36
        h=(6+t)**2*(3+t)**2/36+20+12*t+t*t
        check(W(3-t)-12-b*b-z-3*c*t*t==t*t*l)
        check(W(3+t)-12-a*a-z==t*t*h)
    check(1-4+c==0 and 25>=12)

def col(n):
    a={n:Q(1)}
    b={n:36*n+99}
    for c in [Q(-1359,4),Q(1,2),Q(1,36)]:
        for _ in range(2):
            d={}
            for k,v in a.items():
                d[k+1]=d.get(k+1,0)+v/6
                if k:
                    d[k-1]=d.get(k-1,0)+k*v/6
            a=d
        for k,v in a.items():
            b[k]=b.get(k,0)+c*v
    return b

def scale(i):
    return 2**i*factorial(i)

def matrix(N,p):
    return [{k//2:v*scale(k//2)/scale(j) for k,v in col(2*j+p).items()}
            for j in range(N)]

def trim(x):
    return Q(x*10**150//1,10**150)

def trial(H,x):
    N=len(H)
    a=[{j:H[j][i] for j in range(max(0,i-3),min(i+4,N))}
       for i in range(N)]
    for i in range(N):
        a[i][i]-=x
    v=[Q(0)]*N
    v[30]=Q(1)
    for i in range(N):
        check(a[i][i]>0)
        for j in range(i+1,min(i+4,N)):
            w=a[j][i]/a[i][i]
            v[j]=trim(v[j]-w*v[i])
            for k in range(i+1,min(N,i+4)):
                a[j][k]=trim(a[j].get(k,0)-w*a[i][k])
    for i in reversed(range(N)):
        v[i]=trim((v[i]-sum(a[i].get(j,0)*v[j] for j in range(i+1,min(i+4,N))))/a[i][i])
    return [a*10**120//v[30] for a in v]

def moments(H,v,p):
    N=len(v)
    w=[Q(0)]*(N+3)
    for a,b in zip(H,v):
        for i,z in a.items():
            w[i]+=z*b
    def dot(a,b):
        return sum(x*y*Q(factorial(2*i+p),scale(i)**2) for i,(x,y) in enumerate(zip(a,b)))
    d=dot(v,v)
    m=dot(w,v)/d
    return m,dot(w,w)/d-m*m

D=10**200
E=662808119231542064333630054965402163568930987286109241428446979947207279804774007855111763917804751450451274553583224174202748637654259863997264781315233924759759283687406346487774374544553298814894400
O=662808119231544784267107103080012489414126281135839460656811746523362680742584721454873480766210373997474496686495036911739709354054312706078273177483339688780678534358871316638490941361539530634449770

def certify(m,e,k):
    l,u=Q(k,D),Q(k+1,D)
    check(l+Q(1,100*D)<=m<u<7)
    check(0<=e<Q(1,100*D)<(m-l)*(12-m))
    check(l<m-e/(12-m))

def reject(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return 1
    raise RuntimeError("mutation survived")

co=[4,0,3,5]
r=Q(1,200)
print("D0,h",*pattern(co))
print("image,rate",Y+U*r+V*r*r,U+V*r)
sos()
bad=0
for i in range(4):
    for j in range(1,17):
        a=co.copy()
        a[i]+=Q((-1)**j*j,10**9)
        bad+=reject(pattern,a)
for i in (0,2,3):
    a=co.copy()
    a[i]*=-1
    bad+=reject(pattern,a)
for j in range(1,17):
    bad+=reject(pattern,co,Q(64+j,1000))
    bad+=reject(pattern,co,r,Q(1,6)-Q(j,10000))
    bad+=reject(pattern,co,r,Q(1,6),144-j)
    bad+=reject(sos,3-j)
print("pattern/SOS rejected",bad)
means=[]
for p,k in enumerate((E,O)):
    H=matrix(560,p)
    v=trial(H,Q(k//10**90,10**110))
    m,e=moments(H,v,p)
    certify(m,e,k)
    means.append(m)
    print("parity,offset,variance",p,int(1000*(m*D-k)),int(e*10**225))
    for j in range(1,17):
        bad+=reject(certify,m,e,k+(-1)**j*j)
    for j in range(26,34):
        a=v.copy()
        a[j]*=-1
        bad+=reject(certify,*moments(H,a,p),k)
u=Q(O+1,D)
check(E+1<O and u>means[0] and (u-means[0])*(u-means[1])>0)
print("gap numerator center",O-E)
check(bad==179)
print("rejected",bad,"of 179")
```

### Actual mutation suite output

```text
D0,h 30116899991681916213581/2792345692500000000 4052525/6006
image,rate 71/15000 7/25
pattern/SOS rejected 131
parity,offset,variance 0 963 1276025
parity,offset,variance 1 838 842520
gap numerator center 2719933477048114610325845195293849730219228364766576155400937810713599761716848405622547023222132911812737536960716400052842081008396168105764020919250671464970150716566816986231819555370
rejected 179 of 179
```

## 4. Pure Init arithmetic kernel

Use Lean 4.37.1. All rational quantities in the ball lemma share a positive denominator $d$. The polynomial is multiplied by $d^3$. For Temple use units $1/(100D)$ for energies and their square for variance. The inputs $a,b,w$ are lower bounds for the mean excess over the lower endpoint and separation, and an upper bound for variance, respectively. They are $1,5(100D),100D$ in these units. The lemma uses $g$ as an upper bound for the mean minus the lowest level satisfying the product bound. For the analytic application one may take the rational $g=w/b$ and $l=m-g$ as a rational lower bound for the level, then clear any further denominators, scaling variance quadratically. The kernel proves arithmetic implications and endpoint checks. Fourier analysis, the variational principle and the Python computations remain outside Lean.

```lean
import Init

def poly (d y u v t : Nat) := y*d*d + t*(u*d + v*t)

theorem ball {d y u v r t s : Nat}
    (ht : t ≤ r) (hs : s*(d*d) ≤ poly d y u v t)
    (hp : poly d y u v r < r*(d*d)) : s < r := by
  have mono : poly d y u v t ≤ poly d y u v r :=
    Nat.add_le_add_left (Nat.mul_le_mul ht
      (Nat.add_le_add_left (Nat.mul_le_mul_left v ht) _)) _
  exact Nat.lt_of_not_le fun h =>
    Nat.not_le_of_lt hp (Nat.le_trans (Nat.mul_le_mul_right _ h)
      (Nat.le_trans hs mono))

theorem rate {d y u v r : Nat}
    (hp : poly d y u v r < r*(d*d)) : u*d + v*r < d*d :=
  Nat.lt_of_not_le fun h => Nat.not_le_of_lt hp
    (Nat.le_trans (Nat.mul_le_mul_left r h) (Nat.le_add_left _ _))

theorem temple {lo a m l g b w : Nat}
    (hm : lo+a ≤ m) (he : m ≤ l+g) (ht : g*b ≤ w)
    (hc : w < a*b) : lo < l := by
  have hg : g < a := Nat.lt_of_not_le fun h =>
    Nat.not_le_of_lt hc (Nat.le_trans (Nat.mul_le_mul_right b h) ht)
  exact Nat.lt_of_not_le fun h =>
    Nat.not_le_of_lt (Nat.add_lt_add_left hg lo)
      (Nat.le_trans hm (Nat.le_trans he (Nat.add_le_add_right h g)))

theorem gap {e u v o : Nat} (h : e ≤ u) (k : v ≤ o) (p : u < v) : e < o :=
  Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le p k)

theorem radius : poly 600 2 120 9600 3 < 3*(600*600) := by
  decide +kernel

def D : Nat := 10^200
def E : Nat := 662808119231542064333630054965402163568930987286109241428446979947207279804774007855111763917804751450451274553583224174202748637654259863997264781315233924759759283687406346487774374544553298814894400
def O : Nat := 662808119231544784267107103080012489414126281135839460656811746523362680742584721454873480766210373997474496686495036911739709354054312706078273177483339688780678534358871316638490941361539530634449770

theorem numeric :
    100*(E+1) < 100*O ∧ 100*(O+1) < 7*(100*D) ∧
    100*D < 1*(5*(100*D)) := by
  decide +kernel

#print axioms ball
#print axioms rate
#print axioms temple
#print axioms gap
#print axioms radius
#print axioms numeric
```

### Actual Lean verification output

```text
Lean (version 4.37.1, x86_64-unknown-linux-gnu,
commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)

'ball' does not depend on any axioms
'rate' does not depend on any axioms
'temple' does not depend on any axioms
'gap' does not depend on any axioms
'radius' does not depend on any axioms
'numeric' does not depend on any axioms
```

## 5. Four layers of why

1. **Why keep a few modes?** They carry the exact resonance and the small splitting. The finite data specify test objects.
2. **Why can omitted modes be controlled?** The Fourier complement has explicit multiplier bounds. The Hermite residual has finite support and the form inequality controls the whole remaining spectrum.
3. **Why do these estimates prove existence and ordering?** Contraction repairs the Fourier defect in a complete space. Parity separation and Temple turn the residual variance into a bound on the correct eigenvalue.
4. **Why does this imply regularity?** Exponential Fourier weights control every spatial derivative on a narrower strip. The argument concerns steady patterns and a confining Hamiltonian. It gives no dynamical stability or Euler blowup conclusion.

---

### Final verification ledger

| Check | Result |
|---|---|
| Exact Fourier convolution and inverse | PASS |
| Infinite-dimensional radii polynomial | PASS, $-1/3750$ |
| Strict contraction | PASS, $7/25$ |
| Spectral square-completion identities | PASS |
| Exact Rayleigh–Ritz and Temple bounds | PASS |
| Alternate Hermite scale with 610 coordinates per parity | Same enclosures |
| Adversarial mutations | **179/179 rejected** |
| Python optimized execution | PASS |
| Python warnings-as-errors execution | PASS |
| Lean 4.37.1 | **6/6 theorems compiled** |
| Lean axiom dependencies | **0** |
| Repository modification | None, read-only workspace |
| Novelty | N1 candidates, independent review pending |

The [saved report](https://chatgpt.com/space/page_01f992f77efc8191a40f873c625b0653) contains the complete Markdown source. I extracted and reran both programs from that saved copy successfully.