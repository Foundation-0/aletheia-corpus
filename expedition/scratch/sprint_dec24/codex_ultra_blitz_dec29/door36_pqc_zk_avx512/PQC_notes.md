## Forward transforms for ML-KEM and ML-DSA

Both SIMD variants and the scalar oracle accept one or more ordinary arrays of 256 canonical 32-bit coefficients. Input and output are disjoint. Both SIMD paths include the same packing, permutations and unpacking. All table indices, branches and loop limits depend only on public parameters. No timing or side-channel certification follows from this property.

For each half-length from 128 down by factors of two, traverse blocks left to right and use the next twiddle $z_k=g^{\operatorname{rev}_b(k)}\bmod q$ starting at $k=1$. The butterfly outputs $a+z_k x,a-z_k x$ modulo $q$.

* [FIPS 203, Algorithm 9](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=35) uses $(q,g,b)=(3329,17,7)$ and stops at half-length 2. Pair $i$ contains the even and odd coefficient polynomials evaluated at $17^{2\operatorname{rev}_7(i)+1}$. The power of two dividing $q-1$ is exactly 256, so this is the incomplete transform.
* [FIPS 204, Algorithm 41](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=53) uses $(8380417,1753,8)$ and continues through half-length 1. Output $i$ evaluates the full polynomial at $1753^{2\operatorname{rev}_8(i)+1}$.

Root generation uses modular squaring, with products at most $8380416^2=70231372333056<2^{46}$. Scalar butterfly products satisfy the same bound. Scalar sums and biased differences are below $2q$. Only plan creation uses a 128-bit temporary for the 75-bit numerator $w2^{52}$.

### ML-KEM on 32 signed 16-bit lanes

Take $R=65536$, $q^{-1}\bmod R=62209$, $c=\operatorname{center}_q(zR)$, $s=cq^{-1}\bmod R$. The plan's shift is at most 218103808 and its unsigned product to prepare $s$ is at most $65535\cdot62209=4076866815<2^{32}$. For each $x$, take $y$ as the signed low 16 bits of $xs$. Then
$$
t=\frac{xc-yq}{R}
=\left\lfloor\frac{xc}{R}\right\rfloor-
\left\lfloor\frac{yq}{R}\right\rfloor
\equiv xz\pmod q.
$$
The equal low limbs cancel, including when either signed product is negative. Signed high products and a low product implement this identity exactly. The low selection implements reduction modulo $R$ by design. Even the signed interpretation of the underlying $xs$ product has magnitude at most $14508\cdot32768<2^{29}$.

The eager path adds $q$ if $t<0$, then canonicalizes $a\pm t$ via unsigned minima. The lazy path keeps both signs for seven layers. For $|a|,|x|\le M$, $|c|\le1664$, $|y|\le32768$, put
$$
T=\left\lfloor\frac{1664M+32768q}{65536}\right\rfloor,
\qquad M'=M+T.
$$
Starting at $M=3328$ yields $T=(1749,1793,1838,1885,1933,1982,2032)$ and $M'=(5077,6870,8708,10593,12526,14508,16540)$. Thus $|xc-yq|\le133225984<2^{27}$. The signed output has a certified margin $\log_2(32768/16540)\approx0.9863$ bits. The exact reachable extrema below are tighter.

For final $h=\lfloor20159x/2^{26}\rfloor$, the product magnitude is at most 333429860 and $h\in[-5,4]$. Since $20159q-2^{26}=447$ and $16540\cdot447<2^{26}$, the quotient differs from $x/q$ before flooring by strictly less than $1/q$. The floor can be one low at negative multiples of $q$. In all cases $|hq|\le16645$ and $r=x-hq\in[0,q]$. Unsigned $\min(r,(r-q)\bmod 2^{16})$ produces the unique canonical output. Wrapped candidates in unsigned minimum operations only select the correct sign. The first three layers operate across registers, the final four keep each new dword permutation until one inverse permutation restores pair order.

### ML-DSA on eight IFMA52 lanes

Put $R=2^{52}$, $\mu=\lfloor R/q\rfloor=537395648$, $\rho=R-q\mu=3145280$. Write $S(x,w)=xw-q\lfloor x\lfloor wR/q\rfloor/R\rfloor$ and $B(A)=A-q\lfloor A\mu/R\rfloor$. The identity
$$
S(x,w)=q\left\{x\lfloor wR/q\rfloor/R\right\}+x(wR\bmod q)/R
$$
bounds $S$ in $[0,q]$ whenever $x(q-1)<R$. Here braces denote fractional part. With $x<q$ and nonzero $w$, $S=q$ is impossible because $q$ prime implies $x=0$ in that case. The eager code therefore needs only the two output corrections per butterfly. Likewise $B(A)=q\{A\mu/R\}+A\rho/R$ lies in $[0,2q)$ for $0\le A<R$, and in $[0,q]$ if $A\rho<R$.

For adjacent levels use parent $z=z_k$, children $u=z_{2k},v=z_{2k+1}$ and four inputs $a,b,c,d$ at successive quarter strides. The eager path runs four butterflies. The fused path computes
$$
T=S(c,z),\quad U=B(bu+d(zu\bmod q)),\quad
V=B(bv+d(-zv\bmod q)),\quad L=a+T,\quad H=a+q-T.
$$
The four outputs are $L+U,L+2q-U,H+V,H+2q-V$. Expanding $u(b+zd)$ and $v(b-zd)$ gives exactly the ordinary two layers. If all inputs lie in $[0,M]$, then $L,H\in[0,M+q]$, and every result including the temporary biased sum lies in $[0,M+3q]$.

| Pair of levels | Input cap $M$ | Dot cap $2M(q-1)$ | Output cap |
|---|---:|---:|---:|
| 1, 2 | 8380416 | 140462744666112 | 33521667 |
| 3, 4 | 33521667 | 561851028946944 | 58662918 |
| 5, 6 | 58662918 | 983239313227776 | 83804169 |
| 7, 8 | 83804169 | 1404627597508608 | 108945420 |

Every dot, partial dot, single product and quotient times $q$ is below $R$. The largest certified dot leaves $\log_2(2^{52}/1404627597508608)\approx1.681$ bits in the IFMA limb, or 12.681 bits to the signed 64-bit boundary. The quotient estimates deliberately take the high limb of a $52\times52$ product with zero addend. No full such product is stored in one lane. The final $108945420\rho=342663850617600<R$ allows $B$ followed by one unsigned minimum. The eager sums and biased differences stay below $2q$ except for explicitly wrapped unsigned minimum candidates.

### Exact reachable extrema

The following bounds use all possible independent canonical inputs. Each row gives the global minimum and maximum over lanes and inputs. The last column refers to the lazy values before final canonicalization. The integer interval proof below reproduces every row.

| ML-KEM layer | $xc$ | $t$ | Outputs |
|---|---:|---:|---:|
| 1 | −2522624 … 0 | −1702 … 1650 | −1702 … 5030 |
| 2 | −7630510 … 2503050 | −1767 … 1696 | −3417 … 6797 |
| 3 | −5047833 … 9916506 | −1727 … 1810 | −5191 … 8478 |
| 4 | −12496572 … 13331958 | −1843 … 1859 | −6952 … 10321 |
| 5 | −16127334 … 14894928 | −1903 … 1885 | −8837 … 12140 |
| 6 | −19228312 … 17584854 | −1948 … 1923 | −10691 … 14022 |
| 7 | −22816227 … 22827816 | −2000 … 1998 | −12670 … 16006 |

ML-DSA global minima in this table are all zero.

| ML-DSA layer pair | $cz$ max | $T$ max | Raw dot max | $U,V$ max | Output max |
|---|---:|---:|---:|---:|---:|
| 1, 2 | 40294665928704 | 8380416 | 63080396881920 | 8424466 | 33521667 |
| 3, 4 | 184258239807206 | 8380417 | 381655804739688 | 8646954 | 58647266 |
| 5, 6 | 465697289898120 | 8380417 | 648963257282778 | 8833643 | 83718420 |
| 7, 8 | 663105614941308 | 8380417 | 1322904156990180 | 9304310 | 108846386 |

At any block, equal-position inputs of the next butterfly depend on disjoint sets of original coefficients. Each has the same reachable integer interval $[l,h]$ by induction on the transform tree. For ML-KEM, enumerate the one-dimensional image of every integer in that interval under the fixed twiddle. Intervals shifted by each image value cover their convex hull whenever consecutive shifts differ by at most the interval length. The proof checks that condition for every block. This also proves attainability of both endpoints, which interval upper bounds alone would leave open.

For ML-DSA, any interval of length at least $q$ contains all residues. Thus $T$ ranges over all nonzero residues, with 0 added when $l=0$ and $q$ added when $h\ge q$. The first sum and biased difference yield contiguous intervals of length at least $2q-1$. Since each reduced dot lies in $[0,2q-1]$, the same overlap argument applies. To decide whether $r$ is attainable as a reduced dot, solve
$$
A=wx+vy=r+qj,\qquad 0\le r\mu-j\rho<R,\qquad x,y\in[l,h].
$$
The second inequality is equivalent to $j=\lfloor A\mu/R\rfloor$. Divisibility by $g=\gcd(w,v)$ restricts $j$ to a progression modulo $g$. For each such $j$, divide by $g$, solve the linear congruence for $x$ modulo $v/g$, and intersect with the exact interval imposed by $y$. Searching inward from the proved bounds on $r$ finds both extrema. This uses integer arithmetic alone.

Run this supplemental derivation independently of the binary. The enclosed program does no random sampling and uses no source files or imports from the implementation.

~~~sh
export CUDA_VISIBLE_DEVICES=""
for flags in '-I -B' '-I -O -B' '-I -B -W error'
do
    sed -n '/^~~~python$/,/^~~~$/p' PQC_notes.md | sed '1d;$d' | taskset -c 3 python3 $flags -
done
~~~

~~~python
from math import gcd

def require(ok):
    if not ok:
        raise ArithmeticError("interval proof failed")

def root(k, bits, p, g):
    return pow(g, int(f"{k:0{bits}b}"[::-1], 2), p)

def extrema(values):
    return min(values), max(values)

def output_bounds(blocks):
    return min(x for x, _ in blocks), max(y for _, y in blocks)

q = 3329
blocks = [(0, q-1)]
for level in range(7):
    nxt, products, residues = [], [], []
    for i, (l, h) in enumerate(blocks):
        z = root(2**level+i, 7, q, 17)
        c = (65536*z+1664) % q - 1664
        products.extend((l*c, h*c))
        image = sorted({(x*c-q*((x*c*62209+32768) % 65536-32768))//65536
                        for x in range(l, h+1)})
        require(all(b-a <= h-l+1 for a, b in zip(image, image[1:])))
        u, v = image[0], image[-1]
        residues.extend((u, v))
        nxt.extend([(l+u, h+v), (l-v, h-u)])
    blocks = nxt
    print("K", level+1, extrema(products), extrema(residues), output_bounds(blocks))
require(output_bounds(blocks) == (-12670, 16006))

q = 8380417
R = 1 << 52
mu, rho = divmod(R, q)

def dot_bounds(w, v, l, h):
    amin, amax = l*(w+v), h*(w+v)
    require(amax < R)
    g = gcd(w, v)
    a, b = w//g, v//g
    gi, ai = pow(q, -1, g), pow(a, -1, b)
    lo = -(-amin*rho//R)
    hi = (amax*rho + q*(R-1))//R
    def feasible(r):
        start = max(-((r-amin)//q), -((R-1-r*mu)//rho))
        end = min((amax-r)//q, r*mu//rho)
        for j in range(start+(-r*gi-start) % g, end+1, g):
            n = (r+q*j)//g
            low = max(l, -((b*h-n)//a))
            high = min(h, (n-b*l)//a)
            if low+(n*ai-low) % b <= high:
                return True
        return False
    return (next(r for r in range(lo, hi+1) if feasible(r)),
            next(r for r in range(hi, lo-1, -1) if feasible(r)))

blocks = [(0, q-1)]
for level in range(4):
    nxt, products, singles, dots, residues = [], [], [], [], []
    for i, (l, h) in enumerate(blocks):
        k = 4**level+i
        z, u, v = (root(j, 8, q, 1753) for j in (k, 2*k, 2*k+1))
        zu, nv = z*u % q, -z*v % q
        require(l >= 0 and h-l+1 >= q and h*(q-1) < R)
        r, s = int(l > 0), q-int(h < q)
        x, y = l+r, h+s
        a, b = l+q-s, h+q-r
        require(min(y-x, b-a)+1 >= 2*q-1)
        e, f = dot_bounds(u, zu, l, h)
        g, j = dot_bounds(v, nv, l, h)
        nxt.extend([(x+e, y+f), (x+2*q-f, y+2*q-e),
                    (a+g, b+j), (a+2*q-j, b+2*q-g)])
        dots.extend((l*(u+zu), l*(v+nv), h*(u+zu), h*(v+nv)))
        products.extend((l*z, h*z))
        residues.extend((e, f, g, j))
        singles.extend((r, s))
    blocks = nxt
    print("D", level+1, extrema(products), extrema(singles),
          extrema(dots), extrema(residues), output_bounds(blocks))
require(output_bounds(blocks) == (0, 108846386))
~~~

### Operation counts and related work

Count one modular result per product or dot reduction, one per separate sum or difference normalization, and one per final coefficient normalization. Corrections inside those reductions are included in their cost. Instruction counts are reported separately.

| Transform | Eager product reductions | Eager output corrections | Lazy product or dot reductions | Lazy final normalizations | Total reduction sites saved |
|---|---:|---:|---:|---:|---:|
| ML-KEM | 896 | 1792 | 896 | 256 | 1536/2688 = 4/7 |
| ML-DSA | 1024 | 2048 | 768 | 256 | 2048/3072 = 2/3 |

For **product reductions alone** the savings are 0% and 25%, respectively. The delayed ML-DSA path exchanges four scalar twiddle products for five per four-input group. Both need fully counted lane arithmetic. Each eager group takes 12 IFMA instructions per vector of groups and each delayed group takes 11. The final Barrett pass adds 64 IFMA instructions per transform, so total IFMA instructions rise from 384 to 416. Potential speedups come from fewer dependent corrections and more independent chains. The Kyber product sequence stays intact while the add/subtract chains shorten. Exact port occupancy needs counters or an appropriate calibrated model.

[Seiler's 2018 AVX2 work](https://crypto.ethz.ch/publications/Seiler18.html) establishes integer Montgomery arithmetic for NTTs. [Improved Plantard arithmetic](https://ji-peng.com/uploads/tches2022/paper.pdf) demonstrates signed range expansion and different lazy schedules for Kyber and NTTRU on Cortex-M4. An [ISCAS implementation](https://epapers2.org/iscas2025/ESR/paper_details.php?paper_id=2172) covers both Kyber and Dilithium in hardware. These are N0 precedents. Here the concrete IFMA two-term grouping and interval certificates are N1 implementation work. There is no N2 priority claim or direct benchmark against those projects.
