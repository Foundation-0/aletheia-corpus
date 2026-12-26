## Results

I found a purely algebraic solution to Q1(b) that clears **both requested thresholds**, a counterexample to the proposed \(6B\) forest bound, and a nearly optimal rational certificate for Q2(b).

Assuming the stated switching and owner-cover reductions, the new constants are

\[
\boxed{\alpha=\frac{1729}{1000},\qquad
\beta=\frac{1199}{5000}.}
\]

| Bound | Previous | New certified bound |
|---|---:|---:|
| Unrestricted | 62.2238 | **62.01877504** |
| Binary | 57.0288 | **56.836803** |

The proof uses a square-root Bellman inequality for small increments and a coupled fourth-moment certificate elsewhere. It requires no differentiation, exponential functions, or limiting probability arguments.

I verified the polynomial certificates using exact Python `Fraction` arithmetic. Lean itself is unavailable in this workspace, so these are mathematical certificates ready for formalization, without a compiled Lean verification.

## Q1. A short algebraic Bellman improvement

Write \(a=\|v_0\|\), \(s=\sum_j\mathbb E\|W_j\|^2\), and \(t^2=a^2+s\). Assume independent centered increments.

Set

\[
b=\frac{25}{16},\quad k=\frac{144}{157},
\quad d=\frac{127}{250}.
\]

### Lemma 1. Algebraic one-step inequality

Let \(h\ge6c>0\), \(R^2=\|z\|^2+h^2\), and
\(R'^2=\|z+w\|^2+h^2\). Then

\[
\boxed{
R'\ge R+\frac{\langle z,w\rangle}{R}
+\frac{k h^2\|w\|^2}{2R^3}.
}
\]

Indeed, put \(l=\langle z,w\rangle/R\). The exact identity is

\[
(R'-R-l)(R'+R+l)=\|w\|^2-l^2.
\]

Cauchy–Schwarz gives

\[
\|w\|^2-l^2\ge \frac{h^2}{R^2}\|w\|^2.
\]

The elementary square-root tangent inequality gives

\[
R'\le R+l+\frac{\|w\|^2}{2R}.
\]

Using \(2h\|z\|\le R^2\),

\[
\begin{aligned}
R'+R+l
&\le 2R+2l+\frac{c^2}{2R}\\
&\le 2R\left(1+\frac{c}{2h}+\frac{c^2}{4h^2}\right)\\
&\le 2R\frac{157}{144}.
\end{aligned}
\]

This proves the claim.

### Lemma 2. Bellman telescoping

Let \(\sigma^2=\mathbb E\|W\|^2\) and \(H^2=h^2+b\sigma^2\). Then

\[
\boxed{
\mathbb E\sqrt{\|z+W\|^2+h^2}
\ge \sqrt{\|z\|^2+H^2}-d(H-h).
}
\]

By Lemma 1 and centering, it suffices to show, for \(y=h/R\),

\[
\left(1+\frac b{144}\right)
\left(y-\frac{k}{b}y^3\right)\le d.
\]

Here we used

\[
\frac{H+h}{2h}\le1+\frac b{144}.
\]

**Exact cubic SOS certificate.** Put \(q=k/b\), and choose
\(D=d/(1+b/144)\). We have

\[
27qD^2\ge4.
\]

For \(y\ge0\),

\[
\boxed{
D-y+qy^3
=q(y-3D/2)^2(y+3D)
+\left(\frac{27qD^2}{4}-1\right)y
+D-\frac{27qD^3}{4}.
}
\]

For a cleaner nonnegative certificate, use the equivalent identity below, which avoids the negative constant in that expansion:

\[
\boxed{
27qD^2-27qy^2(1-qy^2)^2
=(27qD^2-4)+(3qy^2-1)^2(4-3qy^2).
}
\]

Here \(0\le y\le1\) and \(q<1\). Squaring is therefore safe.

### Lemma 3. Small-increment bound

Telescope Lemma 2 backwards, starting with \(h_0=6c\). With \(h_*^2=36c^2+bs\),

\[
u\ge\sqrt{a^2+h_*^2}-dh_*-(1-d)6c.
\]

In fact,

\[
\sqrt{a^2+h_*^2}-dh_*
\ge(1-d)\sqrt{ba^2+h_*^2}.
\]

To see this, rationalize both square-root differences and use
\(b-1\le db\) and \(\sqrt{a^2+h_*^2}\ge h_*\).

Consequently,

\[
\boxed{u\ge\frac{123}{250}\left(\frac54t-6c\right).}
\]

If \(c/t\le3/250\), this gives

\[
\frac ut\ge
\frac{123}{250}\left(\frac54-\frac{18}{250}\right)
=0.579576>\frac{1000}{1729}.
\]

Thus the desired bound holds throughout the small-increment region. The case \(c=0\) is immediate.

## Q2(b). Coupled fourth-moment SOS

This handles the remaining region \(x=c/t\ge3/250\).

Write \(\theta=a/t\), and use your polynomial

\[
Q=3-2\theta^4+4x\theta(1-\theta^2)+x^2(1-\theta^2).
\]

Fourth-moment interpolation gives \(u/t\ge1/\sqrt Q\). Our target reduces to

\[
(1-\beta x)^2Q\le\alpha^2,\qquad x\le1/\beta.
\]

### The key two-square reduction

For any rational \(r>0\), put

\[
L=x^2+8rx+4r^2,\qquad
N=2(1+r^2)x.
\]

There is an exact identity

\[
\boxed{
3+x^2+2r^4+2N\theta-L\theta^2-Q
=2(\theta^2-r^2)^2+4x\theta(\theta-r)^2.
}
\]

Completing the square eliminates \(\theta\) entirely.

Define the degree-six polynomial

\[
P_r(x)=\alpha^2L-
(1-\beta x)^2\big[(3+x^2+2r^4)L+N^2\big].
\]

Then

\[
\begin{aligned}
L[\alpha^2-(1-\beta x)^2Q]
={}&P_r(x)\\
&+(1-\beta x)^2\big[
(L\theta-N)^2\\
&\quad+2L(\theta^2-r^2)^2
+4Lx\theta(\theta-r)^2\big].
\end{aligned}
\]

Everything remaining is univariate.

### Exact interval certificates

For \(\alpha=1729/1000,\ \beta=1199/5000\), use these five intervals.

| Left endpoint | Right endpoint | \(r\) | Smallest transformed coefficient |
|---:|---:|---:|---:|
| \(3/250\) | \(1/20\) | \(9/50\) | \(0.00004402\) |
| \(1/20\) | \(1/4\) | \(1/3\) | \(0.00791392\) |
| \(1/4\) | \(3/4\) | \(4/9\) | \(0.00260883\) |
| \(3/4\) | \(4/5\) | \(4/9\) | \(0.00071737\) |
| \(4/5\) | \(5000/1199\) | \(4/9\) | \(0.00071737\) |

The transformed coefficients are those of

\[
(1+z)^6P_r\left(\frac{l+hz}{1+z}\right).
\]

All seven coefficients on every interval are positive, verified exactly. Equivalently, if they are \(C_0,\ldots,C_6\),

\[
(h-l)^6P_r(x)=
\sum_{j=0}^6 C_j(x-l)^j(h-x)^{6-j}.
\]

This is particularly convenient for Pure-Init rational algebra.

### Nearly sharp fourth-moment-only fallback

At \(\alpha=\sqrt3\), I obtain

\[
\boxed{
0.23801332807<\beta_{\rm optimal}
\le0.23801332808.
}
\]

A low-height choice is

\[
\boxed{\beta=\frac{139}{584}=0.238013698630\ldots}
\]

An even closer choice is \(1107/4651\).

The lower bound follows by substituting the single rational point

\[
(\theta,x)=
\left(\frac{446922}{10^6},\frac{824463}{10^6}\right).
\]

Thus the fourth-moment-only approach cannot reach either requested threshold at \(\alpha=\sqrt3\).

## Q2(a). The forest bound \(8B\) is sharp

There is a branching-tree obstruction to \(6B\).

Take a complete \(D\)-ary rooted tree of depth \(n+1\), with binary signs \(X_v\). Define

\[
m_v=\frac1D\sum_{w\text{ child of }v}X_w.
\]

Let \(\mathbb E_j\) denote the uniform average over level \(j\), and define the degree-two polynomial

\[
f=\sum_{j=1}^n
\mathbb E_j[(X_v-m_{\mathrm{parent}(v)})m_v].
\]

Put \(A_j=\mathbb E_jm_v^2\). By Cauchy–Schwarz and AM–GM,

\[
\begin{aligned}
|f|
&\le\sum_{j=1}^n\sqrt{(1-A_{j-1})A_j}\\
&\le\frac12\sum_{j=1}^n(1-A_{j-1}+A_j)\\
&\le\frac{n+1}{2}.
\end{aligned}
\]

For each true parent-child edge between levels \(j,j+1\), its quadratic coefficient is

\[
\frac{1-1/D}{D^{j+1}}.
\]

Hence the forest of these edges satisfies

\[
\sum_{e\in F}\Delta(e)=4n(1-1/D).
\]

Consequently,

\[
\boxed{
\frac{\sum_{e\in F}\Delta(e)}{B}
\ge \frac{8n}{n+1}(1-1/D)\longrightarrow8.
}
\]

Already \(D=n=10\) gives \(72/11>6\).

For the owner rule, choose equal biases and break ties toward the deeper endpoint. Every child's true parent coefficient dominates the competing same-level-parent coefficients by a factor \(D-1\). Alternatively, perturb the biases strictly by depth. The resulting owner forest contains precisely those true parent-child edges.

Taking biases arbitrarily close to \(1/4\) also saturates the local weight factor \(3\sqrt3/16\). Therefore the binary owner constant \(3\sqrt3/2\) is sharp for this owner construction.

I have no corresponding sharpness result for the unrestricted \(4B\) owner cover.

## Exact Python verifier

The following reproduces the rational certificate checks. It uses only the standard library.

```python
from fractions import Fraction as F
from math import comb

def cert(A, b, r, l, h):
    # A = alpha^2
    L = [4*r*r, 8*r, 1]
    P = [A*i for i in L] + [F(0)]*4
    W = [1, -2*b, b*b]

    for i, u in enumerate(L):
        for j, v in enumerate([3+2*r**4, 0, 1]):
            for k, w in enumerate(W):
                P[i+j+k] -= u*v*w

    for k, w in enumerate(W):
        P[2+k] -= 4*(1+r*r)**2*w

    return [
        sum(p*comb(i,j)*l**(i-j)
            *comb(6-i,k-j)*h**j
            for i,p in enumerate(P)
            for j in range(max(0,k+i-6), min(k,i)+1))
        for k in range(7)
    ]

def check(A, b, left, steps):
    for r, right in steps:
        C = cert(A,b,F(r),left,F(right))
        assert min(C) >= 0
        print(float(min(C)))
        left = F(right)
    assert left == 1/b

a, b = F(1729,1000), F(1199,5000)

# Bellman constants
d, B, k = F(127,250), F(25,16), F(144,157)
assert (1+B/144)**2*4*B < 27*k*d*d
assert B-1 <= d*B
assert (1-d)*(F(5,4)-6*F(3,250))*a > 1

# Final constants
assert (4*a+4*b)**2 < F(6202,100)
assert F(17321,10000)**2 > 3
assert (4*a+F(3,2)*F(17321,10000)*b)**2 < F(5684,100)

check(a*a,b,F(3,250),[
    ('9/50','1/20'),
    ('1/3','1/4'),
    ('4/9','3/4'),
    ('4/9','4/5'),
    ('4/9',1/b)
])

# Sharp fallback lower witness
t, x = F(446922,10**6), F(824463,10**6)
Q = 3-2*t**4+4*t*(1-t*t)*x+(1-t*t)*x*x
assert Q*(1-F(23801332807,10**11)*x)**2 > 3

# Sharp fallback upper certificates
for b in [F(23801332808,10**11),
          F(1107,4651), F(139,584), F(5,21)]:
    r = F(446922,10**6)
    check(F(3),b,F(1,20),[
        ('1/3','1/4'),
        (r,'4/5'),
        (r,'82446/100000'),
        (r,'82447/100000'),
        (r,'1'),
        (r,1/b)
    ])
```

For the fallback's omitted interval \(0\le x\le1/20\), use

\[
1-4\theta+27\theta^4
=(3\theta-1)^2(3\theta^2+2\theta+1)\ge0
\]

to obtain \(Q\le3+x+x^2\). Then
\((1-\beta x)^2(3+x+x^2)\le3\) follows directly for all the listed fallback values.

**My recommendation for the Lean attack** is the hybrid Bellman plus five-interval certificate. It clears both numerical targets with relatively low-degree algebra. The stronger \(F_2/F_3\) kernel targets below \(55\) and \(48\) remain open in this work.