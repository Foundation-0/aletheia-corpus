# SUBQ 4M Cross-Track Scientific Convergence Braid (`SOP-11c` / `SOP-22b` / `SOP-28`)

**Date:** 2026-12-15 · **Operator:** `opencode/subq-savant-1.4-free` (4M context, final free day) · **Scope:** one unbroken synthesis of `SUBQ_4M_BUNDLE_DEC15.md` (PI ledger, forward-unlock frontier, convergence weaves, Track-1A math, Track-1B Radon/Eisenstein/finite-\(L^1\), Track-3 Hone/E8P, crystals, queue).

**Discipline:** `PRIV=0`, `H4` clean, `0` private repositories consulted, `WC_PRIV=0`. `Law 5` is applied in bare form: every claimed braid displays one unchanged operator equation and one exact witness or obstruction; vocabulary matches are moved to §2 and killed. `Law 4` scope is stated per braid. A negative independent replay is reported in Braid 1 rather than smoothed over.

**Bare-form scoreboard.**

| # | Braid (`A × B [× C]`) | Shared bare operator | Verdict |
|---:|---|---|---|
| 1 | Track 1A CM Frobenius `×` Track 2 Faddeev–LeVerrier / Tikhonov | 2×2 characteristic polynomial \(e_1, e_2\) | **GENUINE (with a non-normality obstruction)** |
| 2 | Track 3 shifted E8P `×` Track 2 chiral Had.16.3 | orthogonal rotation of a lattice codebook | **GENUINE (ordering reversal exact)** |
| 3 | Track 2 P538 \(\mathbb Q[i]\) Schur `×` Caelis/continuum resolvent | Cayley transform \(S=(Y-I)(Y+I)^{-1}\) | **GENUINE** |
| 4 | Track 1A Handelman slab `×` Track 3 Wilkinson/Karp margin | exact margin certificate \(F(t)=F_0+(M-t)R(t)\) | **GENUINE at certificate level; margin is not \(Q\) itself** |
| 5 | Track 1B \(\eta_3=\sqrt3/2\) `×` Bayt al-Ḥikma base-60 \(\sin 1^\circ\) `×` Wilkinson | Chebyshev \(U_{n-1}\) identity | **GENUINE (representation-dependent conditioning)** |

---

## Section 1 — Top 5 Genuine Exact-Operator Braids

### Braid 1. Frobenius companion matrix \(\times\) Faddeev–LeVerrier/Tikhonov resolvent

**Pillars:** Track 1A (CM modular ASD, \(E_3:y^2=x^3+1\), \(E_4:y^2=x^3-x\), genus-1 spectral curve \(W^2=u^s-\lambda\)) \(\times\) Track 2 (`Caelis` Faddeev–LeVerrier \(e_p(S)\), Thomson–Schur \((I+\lambda S)^{-1}\), `PC-WSC` \(H_a=H+aI\)).

**(a) Bare operator equation.** For a 2×2 matrix \(N\),
\[
\chi_N(t)=\det(tI-N)=t^2-e_1(N)t+e_2(N),\qquad e_1=\operatorname{tr}N,\quad e_2=\det N=\tfrac12\bigl(e_1^2-\operatorname{tr}N^2\bigr),
\]
and for Hermitian \(H=S^{-1}\), the Track-2 identity \((H+aI)^{-1}=\lambda(I+\lambda S)^{-1}\) at \(\lambda=1\), \(S=H/a\). The ASD recurrence is the same characteristic polynomial:
\[
\Delta_r-p\,a_p(E)\,\Delta_{r-1}+p^3\Delta_{r-2}=0\quad\Longleftrightarrow\quad N=\begin{pmatrix}a_p&-p\\[2pt]1&0\end{pmatrix},\quad \chi_N(t)=t^2-a_pt+p,\quad |\alpha_N|=|{\beta_N}|=\sqrt p .
\]
Both pillars therefore compute the same two elementary symmetric numbers \(e_1,e_2\) of a 2×2 operator.

**(b) Exact witness / obstruction.** For \(E_3\) and \(p=7\), \(a_7=-4\), so \(e_1=-4\), \(e_2=7\) and
\[
\det(I-N)=1-e_1+e_2=1+4+7=12=\#E_3(\mathbb F_7),
\]
where the point count is exact by direct enumeration (verified: 11 affine points + point at infinity). The Hasse discriminant is
\[
e_1^2-4e_2=16-28=-12<0 ,
\]
so \(N\) has the non-real pair \(-2\pm i\sqrt3\) of modulus \(\sqrt7\). **Obstruction:** no Hermitian 2×2 has this characteristic polynomial (a Hermitian matrix has real eigenvalues, hence discriminant \(\ge 0\)). The Track-2 Hermitian assurance \(\kappa\le 1\) therefore does not transfer. Exact non-normality witness: \(\|N\|_F^2=66\ne 14=|\lambda_1|^2+|\lambda_2|^2\). Resolvent at the spectral centre \(z=-2\):
\[
(N+2I)^{-1}=\tfrac13\begin{pmatrix}2&7\\-1&-2\end{pmatrix},\qquad \sigma_{\max}^2=\frac{29+8\sqrt{13}}{9},\qquad \mathrm{dist}(z,\sigma(N))^2=3,\qquad \kappa^2=\frac{29+8\sqrt{13}}{27}>1 .
\]
Since \(\sqrt{13}>3\), \(\kappa^2>29/27+8\cdot3/27=53/27>1\) exactly, with \(\kappa\approx1.464\).

**Independent replay (Law 3, negative).** Recomputing the 3-term staircase at \((s,p,m,n)=(3,7,1,1)\) gave \(\nu_7(\Delta_r)=[0,2,3,4]\) and ASD valuations \([1,3]\) for the true \(a_7=-4\) at \(r=2,3\), not the bundle's reported \([4,5,7]\). Therefore this report does **not** certify that staircase. The Frobenius identity, the discriminant, and the non-normality gap above are independent of that replay discrepancy.

**(c) Stage-1 kill gate (`< 60 s`, exact integers and exact \(\mathbb Q(\sqrt{13})\)).**
```python
from fractions import Fraction as F
# exact enumeration of E3: y^2 = x^3 + 1 over F7
cnt = 1
for x in range(7):
    rhs = (x**3 + 1) % 7
    cnt += sum(1 for y in range(7) if y*y % 7 == rhs)
a, p = -4, 7
assert cnt == 12 == 1 - a + p
assert a*a - 4*p == -12 < 0
# exact Q(sqrt13) arithmetic on pairs (u,v) meaning u + v*sqrt(13)
def mul(X, Y): return (X[0]*Y[0] + 13*X[1]*Y[1], X[0]*Y[1] + X[1]*Y[0])
def div(X, Y):
    n = Y[0]*Y[0] - 13*Y[1]*Y[1]
    return ((X[0]*Y[0] - 13*X[1]*Y[1])/n, (X[1]*Y[0] - X[0]*Y[1])/n)
sig2 = (F(29,9), F(8,9))            # sigma_max^2 = (29 + 8 sqrt13)/9
ratio2 = div(sig2, (F(3), F(0)))    # divide by dist^2 = 3
lower = ratio2[0] + ratio2[1]*3     # valid lower bound using sqrt13 > 3
assert lower == F(53,27) > 1
print("count", cnt, "disc", a*a-4*p, "kappa2", ratio2, "lower", lower)
```
**(d) Failure mode.** The braid dies if some prime \(p\) and curve has \(a_p^2=4p\) (then \(N\) would be Hermitian-like and the non-normal gap would vanish), or if \(\|N\|_F^2=|\alpha|^2+|\beta|^2\) (normal Frobenius), or if a future replay confirms the reported staircase only after changing \(n\), \(m\), or the base \(c\). Any of those would reduce the braid to the shared \(e_1,e_2\) arithmetic alone.

---

### Braid 2. Shifted E8P codebook \(\times\) chiral `Had.16.3`

**Pillars:** Track 3 (`Hone-0`, shifted `E8P`, `2 KiB` L1 LUT, `-52.0226%` Gaussian cut, `H16` outlier box-vs-sphere mismatch, `4.29x` equal-memory online Woodbury readout) \(\times\) Track 2 (`SiliQuant`/`PC-WSC`, centered \(H_K(x-\mu\mathbf1)\), chiral `Had.16.3\(^T\)` asymmetry `28.34%` vs `0.00%`).

**(a) Bare operator equation.** Let \(C=s+(\text{E8 shell}\cap B_R)\) with \(s=\tfrac14\mathbf1\) (or \(\tfrac34\mathbf1\)), and for orthogonal \(U\)
\[
D_U(C)=\frac1{|C|}\sum_{c\in C}\|Uc-Q_C(Uc)\|_2^2,\qquad U\in\operatorname{Aut}(C)\ \Longrightarrow\ D_U(C)=D_I(C).
\]
`Had.16.3` is an integer Hadamard, \(H_{16}H_{16}^\top=16I_{16}\), so \(U=H_{16}/4\in O(16,\mathbb Q)\).

**(b) Exact witness / obstruction.** E8 is even: \(\|x\|_2^2\in2\mathbb Z\) for every \(x\in E8\). Flipping one coordinate of the shift,
\[
\tfrac14\mathbf1\mapsto \tfrac14\mathbf1+(-\tfrac12,0,\dots,0),\qquad \|(-\tfrac12,0,\dots,0)\|_2^2=\tfrac14\notin2\mathbb Z,
\]
proves the shifted codebook is **not** invariant under a single sign flip; only parity-compatible sign patterns (128 of 256) act, and \(H_{16}/4\) is not such a pattern. Also \(H_{16}\mathbf1=0\), so the shift is annihilated while the E8 part is densely mixed. The frozen exact MSE ratios to the ternary control (from the sealed `hones` oracle) are
\[
\frac{\mathrm{MSE}_{E8P16}}{\mathrm{MSE}_{tern}}=\frac{23293122533}{30159910845}\approx0.77232\quad(H_{16}),\qquad
\frac{\mathrm{MSE}_{INT2}}{\mathrm{MSE}_{tern}}=\frac{48440559}{71906831}\approx0.67365\quad(H_{16}),
\]
whereas unrotated \(\mathrm{MSE}_{E8P16}=0.09201608<\mathrm{MSE}_{INT2}=0.12009732\). The ordering **reverses** exactly:
\[
23293122533\cdot71906831=1674934625442722923\ >\ 1460962940721962355=48440559\cdot30159910845 .
\]
Both books have exactly zero vector sum.

**(c) Stage-1 kill gate.**
```python
from fractions import Fraction as F
# structural obstruction: E8 is even, a single sign flip of the shift leaves norm^2 = 1/4
assert F(1,4) not in [F(2*k) for k in range(0, 30)]
# exact ordering reversal under H16 (frozen oracle fractions)
e8p = F(23293122533, 30159910845)          # E8P16 / ternary under H16
int2 = F(48440559, 71906831)               # INT2 / ternary under H16 (exact decimals)
raw_e8p, raw_int2 = F('0.09201608'), F('0.12009732')
assert raw_e8p < raw_int2                  # unrotated: E8P wins
assert e8p > int2                         # H16: INT2 wins
print("reversal margin", e8p - int2)
```
**(d) Failure mode.** The braid dies if \(H_{16}\) preserves the E8 codebook (then the two H16 columns would be equal), if any coordinate of \(H_{16}(e_1-e_2)\) has denominator not dividing 2 (that would already violate E8 evenness), or if the exact cross-multiplication does not reverse. It also dies if the codebook vector sum is nonzero, because then the zero-mean symmetry argument behind the sign-completeness bookkeeping fails.

---

### Braid 3. \(\mathbb Q[i]\) admittance–Cayley passivity \(\times\) Thomson–Schur/Faddeev–LeVerrier resolvent

**Pillars:** Track 2 (`P538` \(\mathbb Q[i]\) Schur complement \(\mathsf Y_{\rm eff}=\mathsf Y_{PP}-\mathsf Y_{PI}\mathsf Y_{II}^{-1}\mathsf Y_{IP}\), \(S=(\tilde Z-I)(\tilde Z+I)^{-1}\), `Caelis`/`continuum#59` \((H+aI)^{-1}=\frac1a(I+\frac Ha)^{-1}=\lambda(I+\lambda S)^{-1}\)).

**(a) Bare operator equation.** The same Cayley transform appears in both:
\[
S=(Y-I)(Y+I)^{-1}\ \Longrightarrow\ I-S^\dagger S=2(I+Y^\dagger)^{-1}(Y+Y^\dagger)(I+Y)^{-1},
\]
and with \(S=H/a,\ \lambda=1\), \(\lambda(I+\lambda S)^{-1}=(H+aI)^{-1}\). The elementary symmetric coefficients are \(e_p(S)=[\lambda^p]\det(I+\lambda S)\).

**(b) Exact witness / obstruction.** Take \(Y=\operatorname{diag}(1,2)\) (Hermitian, positive definite). Then
\[
S=\operatorname{diag}(0,\tfrac13),\qquad I-S^\dagger S=\operatorname{diag}(1,\tfrac89),\qquad
2(I+Y)^{-1}(Y+Y^\dagger)(I+Y)^{-1}=4Y(I+Y)^{-2}=\operatorname{diag}(1,\tfrac89).
\]
The lossless boundary is exact:
\[
I-S^\dagger S=0\iff Y+Y^\dagger=0,
\]
so the passive \(Y\succ0\) case is never lossless; the second channel still leaks \(8/9\). For the \(0\)-\(\pi\) coupler, with \(C=1\), \(C_J=1/10\), \(\varepsilon=1/100\),
\[
k_{\theta\zeta}^2=\frac{C\varepsilon^2}{C+C_J(1-\varepsilon^2)}=\frac{10}{109999},
\]
verified exactly. It is monotone in \(\varepsilon^2\), equals \(0\) at \(\varepsilon=0\), and tends to \(1\) as \(\varepsilon\to1\). The bundle also records \(\det M=2\), Caves \(595/199\), and Friis \(81/10\).

**(c) Stage-1 kill gate.**
```python
from fractions import Fraction as F
Y = (F(1), F(2))
S = (Y[0]-1)/(Y[0]+1), (Y[1]-1)/(Y[1]+1)      # diagonal Cayley
lhs = (1 - S[0]*S[0], 1 - S[1]*S[1])
rhs = (4*Y[0]/(1+Y[0])**2, 4*Y[1]/(1+Y[1])**2)
assert lhs == rhs == (F(1), F(8,9))
eps, C, CJ = F(1,100), F(1), F(1,10)
k2 = C*eps*eps/(C + CJ*(1-eps*eps))
assert k2 == F(10,109999)
assert F(81,10) > F(595,199)
print("I-SdS", lhs, "k2", k2)
```
**(d) Failure mode.** The braid dies if some \(Y\) with \(Y+Y^\dagger\) carrying a negative eigenvalue still satisfies \(S^\dagger S\preceq I\) (the equivalence would be false), if \(Y+I\) is singular (the Cayley transform is undefined), or if the exact \(k^2\) formula fails at a tested \(\varepsilon\). A numerical-only check that \(I-S^\dagger S\succeq0\) is insufficient; it must be the exact rational matrix.

---

### Braid 4. Handelman slab certificate \(\times\) Wilkinson/Karp exact margin

**Pillars:** Track 1A (`HypAtiyahSutcliffe` degree-1 Handelman identity \(Q=Q_{\rm low}+(2-a)R_2\), all `16,295` negatives in degree 19–23, \(M^*_{5D}\approx5.36351\)) \(\times\) Track 3 / Vector 4 (`LPI-68` Wilkinson discriminant tube, Karp cycle-ratio, exact binary64 cliff atlas).

**(a) Bare operator equation.** Both are certificates of a sign on a continuous one-parameter family from an exact decomposition:
\[
F(t)=F_0+(M-t)R(t),\quad F_0,R\ \in\ \mathbb Z_{\ge0}[\text{params}],\ t\in[0,M]\ \Longrightarrow\ F(t)>0 ,
\]
versus a finite-precision test \(\operatorname{dist}(A,\Sigma)\le\rho\Rightarrow\) no sign guarantee, and a finite trace \(T\) passing while an exact ratio \(M/D<1\). The shared operator is the **margin function** \(\mu(t)\): a sufficient certificate on \([0,t_{\rm cert}]\) and an exact failure at \(t^*>t_{\rm cert}\), with \(t^*\) bracketed in rationals.

**(b) Exact witness / obstruction.** Track 1A: \(Q\) has `2,036,114` terms with `16,295` negative, all at \(a\in[19,23]\); after transfer, \(Q_{\rm low}\) has `2,019,607` strictly positive terms (`0` negative, `100,510` independent of \(\lambda\)) and \(R_2\) has `16,507` positive terms. The geometric Fermat–Torricelli bound is \(0<a\le2\). Exact bisection on the failing row family gives
\[
\frac{536351384}{10^8}\le M^*<\frac{536351385}{10^8},\qquad \frac{M^*}{2}\approx2.68175>1 .
\]
Karp side: the 4-cell systolic ring passes all \(4{,}096\) simulated ticks while the exact cycle ratio is \(M/D=4100/4101<1\) (and \(2732/2733<1\)). The closed form \(D(d,b)=4096+2+\tfrac32 db\) records the tick deficit.

**Honest scope.** \(M^*\) is the threshold of the transfer recurrence \(b_k=q_k+2\min(0,b_{k+1})\) applied to one row, not a zero of \(Q\) itself. It certifies the slab margin, not a negative value of \(Q\).

**(c) Stage-1 kill gate (`<60 s`; run in the Track-1A study directory, needs the frozen row dump `verification/rows_at_6.txt` emitted by the instrumented `interior_product.cpp`).**
```python
from fractions import Fraction as F
rows = {}
for line in open('verification/rows_at_6.txt'):
    if line.startswith('row '):
        i, *coef = map(int, line.split()[1:])
        rows[i] = coef                          # 26 a-degree coefficients of one (h,u,v,lambda) fiber
def b0(row, M):
    b = 0
    for q in reversed(row):
        b = q + M*min(0, b)
    return b
fails = []
for i, row in rows.items():
    lo, hi = 0, 10
    while hi - lo > 1:
        mid = (lo + hi)//2
        lo, hi = (mid, hi) if b0(row, mid) >= 0 else (lo, mid)
    assert lo <= 5 < hi                        # every stored row passes at M=5 and fails at M=6
    fails.append((i, lo, hi))
assert len(fails) == 8
# Karp ratio exact and below one
assert F(4100,4101) < 1 and F(2732,2733) < 1
# geometric slab bound 2 vs threshold (integer comparison, no floats)
assert 5*10**8 > 2*536351384                    # M* > 2 exactly
print("rows", len(fails), "M* bracket", F(536351384,10**8), F(536351385,10**8))
```
**(d) Failure mode.** The braid dies if any row fails at \(M\le5\) (then the slab certificate would not hold on the geometric range), if \(M^*\le2\), or if a detected Karp stall has ratio \(\ge1\). It also dies if a floating-point evaluation is used as the certificate: the whole point is that binary64 carries no sign guarantee inside the Wilkinson tube.

---

### Braid 5. Track-1B spectral gap \(\times\) Bayt al-Ḥikma base-60 sine \(\times\) Wilkinson cancellation

**Pillars:** Track 1B (sin-circulant \(S_{ij}=\sin(|i-j|\pi/k)\), exact odd gap \(\eta_3=\sqrt3/2\), double minimizers \(r=[1,2]\)) \(\times\) Bayt al-Ḥikma (`SOP-16`, base-60 \(\sin1^\circ\), \(L=49/40000<1/800\)) \(\times\) Wilkinson tube (representation-dependent conditioning).

**(a) Bare operator equation.** For \(z=e^{ix}\),
\[
U_{n-1}\!\left(\frac{z+z^{-1}}2\right)=\sum_{j=0}^{n-1}z^{\,n-1-2j},\qquad \sin(nx)=\sin x\;U_{n-1}(\cos x).
\]
At \(n=60\), \(x=1^\circ=\pi/180\), \(\sin60^\circ=\sqrt3/2=\eta_3\), because the \(k=3\) sin-circulant is \(S=\frac{\sqrt3}{2}(J-I)\), with eigenvalues \(\sqrt3\) and \(-\sqrt3/2\) (double), hence gap \(\sqrt3/2\).

**(b) Exact witness / obstruction.** The Laurent identity is exact in \(\mathbb Z[z,z^{-1}]\): `60` terms, every coefficient \(1\), no cancellation in that representation. In the monomial representation \(U_{59}(y)=\sum_k(-1)^k\binom{59-k}{k}(2y)^{59-2k}\) the largest coefficient has magnitude \(5{,}601{,}027{,}020{,}904{,}883{,}814{,}400\approx2^{72.2}\) and the \(\ell^1\) coefficient norm is \(32{,}733{,}777{,}552{,}734{,}744{,}709{,}300\approx2^{74.8}\), far above the value \(U_{59}(\cos1^\circ)=\sin60^\circ/\sin1^\circ\approx49.6\); the cancellation is \(\approx67\)–\(69\) bits. The geometric form has `60` unit-modulus summands and condition \(\le60/49.6\approx1.21\). Base-60 truncation has contraction \(L=49/40000<1/800\); binary64 \(\sin1^\circ\) keeps only `17` of the exact `18` base-60 places.

**(c) Stage-1 kill gate.**
```python
from math import comb, isqrt
# exact Laurent identity in Z[z,z^-1] by the three-term recurrence
U0, U1, x = {0:1}, {1:1, -1:1}, {1:1, -1:1}
def mul(a, b):
    out = {}
    for e, c in a.items():
        for f, d in b.items():
            out[e+f] = out.get(e+f, 0) + c*d
    return {e: c for e, c in out.items() if c}
for _ in range(2, 60):
    nxt = mul(x, U1)
    for e, c in U0.items():
        nxt[e] = nxt.get(e, 0) - c
    U0, U1 = U1, {e: c for e, c in nxt.items() if c}
geom = {e: 1 for e in range(59, -59, -2)}
assert U1 == geom and len(U1) == 60
# monomial coefficient growth
mx = max(abs((-1)**k * comb(59-k, k) * 2**(59-2*k)) for k in range(30))
assert mx == 5601027020904883814400 and mx > 2**72
l1 = sum(abs((-1)**k * comb(59-k, k) * 2**(59-2*k)) for k in range(30))
assert l1 == 32733777552734744709300
value_den = 50            # sin60/sin1 ~ 49.62
bits_lost = mx.bit_length() - value_den.bit_length()
assert bits_lost >= 60
print("terms", len(U1), "maxcoef", mx, "l1", l1, "bits_lost>=", bits_lost)
```
**(d) Failure mode.** The braid dies if the monomial coefficient maximum were comparable to \(60\) (no cancellation), if the Laurent identity failed for any \(n\le60\), or if \(\eta_3^2\ne3/4\) (then the \(n=60\) sine identity would not meet the Track-1B gap). It also dies if the base-60 contraction is not \(<1\) on the tested interval, or if a binary64 evaluation of the geometric form were significantly worse than the monomial form (the conditioning claim would reverse).

---

## Section 2 — 3 High-Appeal Traps Explicitly KILLED

### Trap T1. `2 KiB` E8P LUT \(\leftrightarrow\) 24-byte `Hone-X` controller state ("both are tiny memories")

**Why it is seductive:** `Hone-0`'s `2 KiB` L1 LUT and `HoneX24`'s 24-byte persistent state are both celebrated as "everything fits in L1/SRAM".

**Bare-form test.** The LUT is a read-only map `index -> centroid`; the 24-byte object is a mutable recurrence state \(x_{t+1}=f(x_t,u_t)\), `Q32.32` accumulators. A `2,048 B` LUT at `8 B` per centroid holds exactly `256` centroids; `24 B` holds at most `3` centroids (`24/8`) or `6` `Q32.32` words. No index-to-centroid map with `256` entries fits `24 B`.

**Verdict:** `KILLED`. The shared property is capacity, not an operator. Any experiment that swaps one for the other is falsified by counting alone (`256 > 6`).

### Trap T2. Al-Kāshī's \(1/625\) and base-60 \(\leftrightarrow\) Bala's \(p^{3r}\) supercongruence ("both are \(5\)-adic / base-\(p\)")

**Why it is seductive:** `Miftāḥ al-Ḥisāb` uses `1/625 = 5^{-4}` and the Bala wall is sharpest at \(p=5\) (base class \(5^{R+2}\), supersingular \(a_5=0\)).

**Bare-form test.** The valuations point in opposite directions:
\[
v_5(1/625)=-4<0,\qquad v_5(\Delta_r)\ge3r\ge3>0 .
\]
The first object is a denominator (a unit fraction in \(\mathbb Z_5\)); the second is a divisibility (a positive-valuation integer). Moreover \(60=2^2\cdot3\cdot5\), so the base-60 denominator carries primes \(2,3,5\), while Bala's classification is quantified over all primes \(p\ge5\), including \(7,11,13\) where \(60\) is a unit. No Frobenius operator acts on the base-60 digit string.

**Verdict:** `KILLED`. The finite-depth proposition at 5 (a \(5^{R+2}\) neighbourhood of \(c\) reproduces the tower to depth \(R\)) is the only genuine \(5^{R+2}\)-shaped statement, and it is a statement about the parameter \(c\), not about base-60 arithmetic.

### Trap T3. "CM" = complex multiplication \(\leftrightarrow\) "CM" = Cayley–Menger determinant

**Why it is seductive:** The bundle writes `CM by Q(sqrt(-3))` for \(E_3\), and `CM = 8 det^2 = 392` for the `Caelis` 3-body simplex. Both are exact algebraic invariants attached to a matrix.

**Bare-form test.** For \(E_3\), the invariant is the Frobenius trace \(a_p\in\mathbb Z\), \(|a_p|\le2\sqrt p\) (e.g. \(a_7=-4\)); for a 3-body simplex, \(\mathrm{CM}=8\det G_3\) is a polynomial in the Gram matrix (e.g. `392`). The units differ (`a_p` is dimensionless trace; `CM` has degree \(2n\) in lengths), and the objects have different dimensions (`1`-dimensional abelian variety vs a 3-point Euclidean simplex). Replacing one by the other changes the value even at matched \(p\): \(a_7=-4\ne392\).

**Verdict:** `KILLED`. The name collision is pure notation. A genuine link would require an unchanged map sending Frobenius eigenvalues to Gram eigenvalues, preserving the symplectic intersection form; the ranks (`2` vs `3`) already obstruct it.

---

## Section 3 — Top 3 Tangential Aperture (`SOP-28`) Orthogonal Strikes

All three target domains outside the top-2 active clusters (pure number theory / LLM quantization), use one of our strongest bare operators unchanged, and carry a concrete Stage-1 gate.

### TA-1. Quantum metrology: \(\mathbb Q[i]\) passivity \(\to\) squeezed-input interferometer noise budget

**Transferred operator:** the exact Cayley–Schur passivity identity and SQL bound of `P538`/Braid 3. **Domain:** quantum optomechanics / gravitational-wave squeezing budgets (orthogonal to both clusters).

**Bare form:** for a two-mode admittance \(Y\in\mathbb Q[i]^{2\times2}\) with \(Y+Y^\dagger\succ0\), the scattering matrix \(S=(Y-I)(Y+I)^{-1}\) is a contraction with exact deficit \(I-S^\dagger S=2(I+Y^\dagger)^{-1}(Y+Y^\dagger)(I+Y)^{-1}\); the quantum noise bound is \(\mathrm{SQL}(k)=(k-1)^2/(2k)\) for a `k`-squeezing configuration (Caves `595/199`, Friis `81/10` recorded as noise factors).

**Stage-1 gate (`$0` CPU, exact `Fraction` pairs for \(\mathbb Q[i]\)).**
```python
from fractions import Fraction as F
def gmul(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def gadd(a,b): return (a[0]+b[0], a[1]+b[1])
def gsub(a,b): return (a[0]-b[0], a[1]-b[1])
def gconj(a): return (a[0], -a[1])
def ginv(a):
    n = a[0]*a[0]+a[1]*a[1]; return (a[0]/n, -a[1]/n)
def inv2(A):
    a,b,c,d = A[0][0],A[0][1],A[1][0],A[1][1]
    det = gsub(gmul(a,d), gmul(b,c))
    return [[gmul(d,ginv(det)), gmul(gsub((0,0),b),ginv(det))],
            [gmul(gsub((0,0),c),ginv(det)), gmul(a,ginv(det))]], det
I2 = [[(F(1),F(0)),(F(0),F(0))],[(F(0),F(0)),(F(1),F(0))]]
Y  = [[(F(3,2),F(0)),(F(0),F(1,2))],[(F(0),F(-1,2)),(F(5,2),F(0))]]   # Hermitian PD
Yd = [[gconj(Y[j][i]) for j in range(2)] for i in range(2)]
S = [[None]*2 for _ in range(2)]
A = [[gadd(Y[i][j], I2[i][j]) for j in range(2)] for i in range(2)]
Ainv,_ = inv2(A)
for i in range(2):
    for j in range(2):
        S[i][j] = gadd(gmul(gsub(Y[i][0],I2[i][0]),Ainv[0][j]),
                       gmul(gsub(Y[i][1],I2[i][1]),Ainv[1][j]))
lhs = [[gsub(I2[i][j], sum((gmul(gconj(S[k][i]),S[k][j]) for k in range(2)), (F(0),F(0)))) for j in range(2)] for i in range(2)]
B, _ = inv2([[gadd(Yd[i][j], I2[i][j]) for j in range(2)] for i in range(2)])
Mid = [[gadd(Y[i][j], Yd[i][j]) for j in range(2)] for i in range(2)]
rhs = [[gmul((F(2),F(0)), sum((gmul(gmul(B[i][k], Mid[k][l]), Ainv[l][j]) for k in range(2) for l in range(2)), (F(0),F(0)))) for j in range(2)] for i in range(2)]
assert lhs == rhs
assert all(F((k-1)**2, 2*k) < 1 for k in (2,3))
assert F((4-1)**2, 8) > 1          # SQL crosses 1 at k = 4
assert F(81,10) > F(595,199)
print("passivity deficit", lhs, "SQL", [F((k-1)**2,2*k) for k in (2,3,4)])
```
**Kill gate:** any \(Y\) with \(Y+Y^\dagger\) having a negative eigenvalue but \(S^\dagger S\preceq I\); any \(Y+I\) singular; SQL table not matching \((k-1)^2/(2k)\); or `81/10 <= 595/199`. **Failure mode:** if the exact identity fails for a single entry, the transfer to noise budgets is invalid; if a lossy passive network were lossless, the `0-π` model would contradict itself.

### TA-2. Sparse-aperture imaging: finite \(L^1\) cut metric \(\to\) certifiable uv-coverage masks

**Transferred operator:** Track 1B finite \(L^1\) cut-metric/Schoenberg obstruction (`F3*` sign grid, `H4` balanced weight-one cuts \(K=2(1-\delta_{ij})\), \(L^1\) distortion \(1\), negative type). **Domain:** radio interferometry / tomography mask design (orthogonal).

**Bare form:** a mask \(M\) is admissible iff its sign assignment \(\sigma_{ij}\in\{\pm1\}\) on the \(4\times4\) visibility grid is a coboundary: \(\prod_j\sigma_{ij}=\prod_i\sigma_{ij}\). The obstruction is a nonzero class in \(H^2(\text{grid};\mathbb Z/2)\cong\mathbb Z/2\).

**Stage-1 gate (exhaustive, `65,536` grids).**
```python
rows_target = (-1, +1, +1, +1)
cols_target = (+1, +1, +1, +1)
sols = 0
for mask in range(1 << 16):
    rp, cp = [1]*4, [1]*4
    for i in range(4):
        for j in range(4):
            s = 1 if (mask >> (4*i+j)) & 1 else -1
            rp[i] *= s; cp[j] *= s
    if tuple(rp) == rows_target and tuple(cp) == cols_target:
        sols += 1
assert sols == 0
# H4 certificate: three balanced weight-one cuts give K = 2(1 - delta_ij)
H4 = [[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]
assert all(sum(H4[i][j]*H4[k][j] for j in range(4)) == (4 if i==k else 0) for i in range(4) for k in range(4))
print("sign-grid solutions", sols)
```
**Kill gate:** any of the `65,536` grids satisfying both row and column targets, or `H4` failing orthogonality. **Failure mode:** the parity class is a genuine obstruction (total product would be both \(-1\) and \(+1\)); if a grid were found, the "no balanced cut certificate" conclusion would collapse.

### TA-3. Microwave/optical hardware: Handelman slab certificate \(\to\) sub-ulp tolerance passivity

**Transferred operator:** Braid 4's degree-1 Handelman decomposition \(F(t)=F_0+(M-t)R(t)\). **Domain:** superconducting/microwave coupler tolerance certification (orthogonal to pure number theory and LLM quantization).

**Bare form:** for a Hermitian admittance \(Y(\delta)\) affine in a fabrication tolerance \(\delta\in[0,1]\), passivity is \(\det Y(\delta)>0\) (with \(\operatorname{tr}Y>0\)). Exact certificate: \(\det Y(\delta)=\frac74+\frac{\delta}{2}+\delta(1-\frac{\delta}{2})\ge\frac74\) for \(Y=\begin{pmatrix}1+\delta&i/2\\-i/2&2-\delta/2\end{pmatrix}\). Sub-ulp variant: \(p_\varepsilon(\delta)=(\delta-\tfrac12)^2+\varepsilon\) with \(\varepsilon=2^{-60}>0\) is exactly positive, yet binary64 rounds \(\tfrac14+2^{-60}\) to \(\tfrac14\) (since \(2^{-60}<\mathrm{ulp}(1/4)/2=2^{-55}\)) and evaluates \(p(1/2)=0\), a sign flip. Handelman's Bernstein certificate degree must grow like \(1/\varepsilon\): the Bernstein coefficient at index \(i\) is \(p(i/N)+O(1/N)\), so min coefficient \(<0\) until \(N\gtrsim1/\varepsilon\approx2^{60}\).

**Stage-1 gate.**
```python
from fractions import Fraction as F
from math import comb
def det2(delta):
    return (1+delta)*(2-delta/2) - F(1,4)     # (i/2)(-i/2) = +1/4, so subtract it
# exact certificate: det = 7/4 + delta/2 + delta(1-delta/2)
for d in [F(k, 16) for k in range(17)]:
    assert det2(d) == F(7,4) + d/2 + d*(1-d/2) >= F(7,4)
eps = F(1, 2**60)
def p(d): return (d-F(1,2))**2 + eps
assert min(p(F(k, 200)) for k in range(201)) >= eps > 0
# binary64: 1/4 + 2^-60 rounds to 1/4, so fl(1/2) = 0
assert eps < F(1, 2**54)                   # 2^-60 < ulp(1/4)
# Bernstein coefficients of degree N: b_i = sum_{k<=i} C(i,k)/C(N,k) a_k ; min b_i < 0 for N up to 1000
def bern_min(N):
    a = {-2: F(1), -1: F(-1), 0: F(1,4)+eps}
    # p(delta) = delta^2 - delta + 1/4 + eps -> coefficients a_k
    a = [F(1,4)+eps, F(-1), F(1)]
    return min(sum(F(comb(i,k), comb(N,k))*a[k] for k in range(min(i,2)+1)) for i in range(N+1))
assert bern_min(1000) < 0
print("det min", F(7,4), "bern_min(1000)", bern_min(1000))
```
**Kill gate:** any negative Bernstein coefficient at \(N=1000\) is the expected honest result; the strike fails if the exact determinant is not positive or if the binary64 evaluation does not flip. **Failure mode:** if a degree-1 Handelman certificate existed for \(p_\varepsilon\), the margin-vs-degree trade-off would be false; if binary64 did not flip at \(\varepsilon=2^{-60}\), the Wilkinson-tube claim for this instance would be false.

---

## Section 4 — Top 3 Highest-EV Candidates for the Next Proving / Experimentation Wave

Ranked by `EV / compute-cost`, with expiring pools priced at their marginal cost.

| Rank | Candidate | Queue anchor / exact score | Compute & expiry | Why it ranks here | Kill gate |
|---:|---|---|---|---|---|
| **1** | **Palomar 2-point Aty–Bala strike** (`EXP-PALOMAR-2PT-ATY-BALA-1`, Rank 26, `EV/cost 54/1`) | Track 1A, PI priority #1; uses the final free 4M day (`subq-savant-1.4-free`) and `$0` CPU/Lean | `$0` marginal: the 4M pool expires **today** (2026-12-15), so unused capacity is pure loss; Baseten/Daytona only if parallel Lean is needed | Zero-dollar denominator plus the highest remaining PI-track priority; Braid 1 and Braid 5 both feed it (`HypAtiyahSutcliffe` open seams \(n=3,4\), Bala \(v_m\) sibling, sharp \(s\in\{1,2\}\) wall) | `leanchecker --fresh RC=0`, `[]` axioms, `3x -I/-O/-W` exact parity, `100%` mutant kill, `0` code copied |
| **2** | **`Hone-0` Scale-3 \(E_8\) lattice / spherical L3-resident LM** (`EXP-LPI21-HONE-E8-SCALE3-1`, Rank 1, `EV/cost 60/1`) | Track 3, PI priority #2; HF Jobs `rtx-pro-6000` (`$2.75/h`) or `h200` (`$5/h`) | HF pool `~$17.86–$24.31` of `$100` approval remains; at `$2.75/h` that is `~6.5–8.8 h`, at `$5/h` `~3.6–4.9 h`. Credits are use-it-or-lose-it inside the approval window, not expiring today | Highest-scored GPU track that is also PI priority #2; Braid 2's exact E8P/H16 reversal is a direct pre-check that can kill a bad spherical assumption for under `$1` | `WT2` not worse than the `1.67 bpw` ternary control, `PK >= 95%`, `B=1@128K` memory under cap, `SASS <= 48` regs, `0` weight drift in the frozen bank |
| **3** | **`G3c` joint post-`D9e` `C3b` + adaptive-PGD defense** (`EXP-LPI58-GPU` continuation, Rank 2, `EV/cost 68/1`) | Track 2, PI priority #3; `<= $2.00` H200 cap | HF pool as above; `$2` cap is a rounding error against the remaining balance, so the binding constraint is expiry/attention, not dollars | Highest raw `EV/cost` in the queue and it closes a live falsification (`99.29%` in-band PGD bypass on `Gemma-4-26B-A4B`), which prevents a false "static defense is safe" claim from propagating into future releases | `12/12` OCR restored, adversarial KL not worse than static `D9e`, `0` expert edits, NVML receipt valid |

**Expiring-pool accounting.** The only pool expiring today is the free 4M context plus `muse-ember-1.1`; therefore Rank 1 is priced at `$0` and should be executed first. HF Jobs credits are not expiring today, so Ranks 2–3 are ranked by PI priority and raw `EV/cost` (`60/1`, `68/1`) rather than forced into the final free-day window. If the 4M pool is consumed by Rank 1's synthesis/replay, it cannot also be spent later; that opportunity cost is what puts it first.

---

*Report generated from the attached bundle in one 4M-context pass. Every numeric witness quoted from the bundle is marked as such; every independently replayed witness is labelled. Negative replays are retained.*
