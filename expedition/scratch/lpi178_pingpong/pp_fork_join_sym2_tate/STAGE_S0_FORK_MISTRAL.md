# Stage S0 — Fork A (blinded): Spectral-Defect Asymmetry & Exact Sym^2 E Moment Tomography

Scope: Fronts 1 and 3 of the candidate-B problem specification (exact Sym^2 E trace/moment
identities; exact empirical verification on explicit curves), plus the exact Hodge-primitive
computations on E x E requested as a supplement. All work was done blinded and independently;
no sibling fork outputs were read. All arithmetic in this stage is exact integer/rational
(`int` / `fractions.Fraction`); zero floating-point claims anywhere.

Deliverables of this stage:
- `work/sym2_moments_exact.py` — self-contained exact Z/Q verifier (246 checks, all pass).
- This memo, recording all verbatim theorems, formulas, and exact tables.
- No writes were made to the PR staging repo (that repo does not exist yet; staging is the
  final formalizer/stager's role, not this fork's).

---

## Front 1 — Exact symmetric-square trace identities and moment tomography

### Theorem 1.1 (Sym^2 trace identity, exact)
Let E/Q be an elliptic curve, p a prime of good reduction, a_p = p + 1 - #E(F_p), and let
alpha, beta be the Frobenius eigenvalues (alpha + beta = a_p, alpha*beta = p). The
symmetric-square Frobenius has eigenvalues alpha^2, alpha*beta = p, beta^2, hence

    b_p := Tr(Frob_p | Sym^2 E) = alpha^2 + p + beta^2 = (alpha+beta)^2 - 2*alpha*beta + p
         = a_p^2 - p.

Verified independently in the verifier via point counting over F_{p^2}:
#E(F_{p^2}) = p^2 + 1 - (alpha^2 + beta^2) = p^2 + 1 - (a_p^2 - 2p), so

    b_p = a_p^2 - p = p^2 + p + 1 - #E(F_{p^2}),

and this identity was checked exactly for every good prime p <= 64 on all seven curves
(independent F_{p^2} point count; zero mismatches).

### Theorem 1.2 (Chebyshev form)
Write a_p = 2*sqrt(p)*cos(theta_p) (Hasse). Then the normalized trace

    x_p := b_p / p = a_p^2/p - 1 = 4cos^2(theta_p) - 1 = U_2(cos theta_p) = 1 + 2cos(2 theta_p),

where U_2 is the Chebyshev polynomial of the second kind, U_2(cos t) = sin(3t)/sin(t)
= 4cos^2 t - 1; equivalently x_p = 1 + 2*T_2(cos theta_p) with T_2 the Chebyshev polynomial
of the first kind. In particular x_p is a rational number in [-1, 3], asymmetric about 0
(unlike a_p/sqrt(p) in [-2, 2]).

### Theorem 1.3 (sharp asymmetric Weil interval, exact integer form)
Real envelope: since x_p = 1 + 2cos(2 theta_p), b_p = p*(1 + 2cos 2theta_p) lies in [-p, 3p].
Integer-sharp form: for every prime p (good reduction),

    -p <= b_p <= 3p - 3,

with exact endpoint characterizations:
- b_p = -p  iff  a_p = 0  (lower endpoint attained exactly at supersingular/inert primes);
- b_p = 3p - 3  iff  a_p^2 = 4p - 3  iff  4p - 3 = (2k+1)^2  iff  p = k^2 + k + 1 and
  |a_p| = 2k + 1.

Proof of the upper bound: Hasse gives a_p^2 <= 4p. Since a_p^2 is 0 or 1 mod 4, the values
4p (not a perfect square for prime p), 4p-1 (== 3 mod 4) and 4p-2 (== 2 mod 4) are excluded,
so a_p^2 <= 4p - 3, i.e. b_p <= 3p - 3. Equivalently x_p <= 3 - 3/p < 3: the value x_p = 3
is never attained at a prime. Both endpoints and their characterizations were verified
exactly on all good primes p <= 10000 for all seven curves (zero violations), and the
attainment lists for p <= 500 are recorded in Section "Front 3" below (e.g. 37a1 attains
b_3 = 6 = 3*3 - 3 with a_3 = -3; 389a1 attains b_7 = 18 = 3*7 - 3 with a_7 = -5).

### Theorem 1.4 (exact non-CM Sato-Tate moments of x_p)
For non-CM E, theta_p is Sato-Tate distributed (density (2/pi) sin^2 theta on [0, pi]), so
y = a_p/sqrt(p) = 2cos(theta) is semicircle on [-2,2] with exact moments
E[y^(2n)] = Catalan(n) (Wallis reduction: E[y^(2n)] = 2*C(2n,n) - C(2n+2,n+1)/2 = C_n),
odd moments vanish. With x = y^2 - 1 and the binomial expansion of (y^2-1)^k:

    (m_1, m_2, m_3, m_4, m_5, m_6) = (0, 1, 1, 3, 6, 15)   [non-CM]

(e.g. m_3 = E[y^6] - 3E[y^4] + 3E[y^2] - 1 = 5 - 6 + 3 - 1 = 1; m_4 = 14 - 20 + 12 - 4 + 1 = 3.)
This confirms the problem statement's non-CM values (0, 1, 1, 3).

### Theorem 1.5 (exact CM moments of x_p) — with a falsification finding
For CM E with CM field K: among good primes, half are inert in K (a_p = 0, so x_p = -1
exactly) and half are split, with Hecke angles equidistributed uniformly, so on the split
half x_p = 4cos^2(theta) - 1 = 1 + 2cos(phi) with phi uniform on [0, 2pi). Using the exact
uniform moments E[cos^(2n) phi] = C(2n,n)/4^n (odd moments vanish), the split-half moments
of x = 1 + 2cos(phi) are

    split half:  (m_1..m_6) = (1, 3, 7, 19, 51, 141),

and mixing with weight 1/2 on the constant -1 gives

    (m_1, m_2, m_3, m_4, m_5, m_6) = (0, 2, 3, 10, 25, 71)   [CM].

Derivation cross-checked three independent ways (all exact, all agreeing):
1. Hecke mixture as above (inert half delta_{-1}, split half 1 + 2cos phi).
2. Sato-Tate group Haar measure: for CM the ST group is N(T) = T union wT inside SU(2);
   on T (theta uniform) tr Sym^2 = (tr g)^2 - 1 = 4cos^2 theta - 1; on wT, tr g = 0 so
   tr Sym^2 = -1 constantly. Same mixture, same moments.
3. Direct expansion in y = a_p/sqrt(p): CM y-moments are E[y^(2n)] = (1/2)*0 + (1/2)*C(2n,n)
   (half delta_0, half arcsine), giving E[y^2]=1, E[y^4]=3, E[y^6]=10, E[y^8]=35, and
   x = y^2 - 1 yields m_2 = 3-2+1 = 2, m_3 = 10-9+3-1 = 3, m_4 = 35-40+18-4+1 = 10.

FALSIFICATION FINDING: the problem statement claims CM moments E[x^2]=2, E[x^3]=2, E[x^4]=7.
The exact values are E[x^2]=2 (agrees), E[x^3]=3, E[x^4]=10 (the claimed 2 and 7 are
incorrect). Note the claimed m_3 = 2 is exactly the MINIMUM of m_3 on the moment slice
(m_1,m_2)=(0,2) over the box [-1,3] (Theorem 2.1 below), attained by the two-point
distribution (2/3)delta_{-1} + (1/3)delta_2 — i.e. the claimed value corresponds to an
extremal two-point distribution, not to the true Hecke-equidistributed CM law. The empirical
data (Section Front 3) decisively supports (0,2,3,10): at n = 1228 good primes the CM curves
give m_3 in [2.85, 2.90] and m_4 in [9.56, 9.67], and the verifier checks exactly
|m_3_emp - 3| < |m_3_emp - 2| and |m_4_emp - 10| < |m_4_emp - 7| for all three CM curves.

---

## Front 2 — Exact obstruction: why a purely 2nd-moment spectral-defect bound is blind to the [-1,3] skewness

The prior sharp bound has the shape B(k,c,d) = 2*k*c^2*(d+2)/(d-k+2) for a d-dimensional
spectral operator with k-dimensional defect subspace and uniform (symmetric) cap c. It
factors through second-moment/cap data only. The following exact results quantify the
obstruction.

### Theorem 2.1 (exact moment-cone slices on the asymmetric box [-1,3])
Among all probability distributions supported in [-1,3]:
- Slice (m_1, m_2) = (0, 1):  m_3 ranges exactly over [0, 8/3].
  - min 0: primal (1/2)delta_{-1} + (1/2)delta_1; dual certificate q(x) = x^2 + x - 1 with
    x^3 - q(x) = (x+1)(x-1)^2 >= 0 on [-1,3], so m_3 >= E[q] = m_2 + m_1 - 1 = 0.
  - max 8/3: primal (9/10)delta_{-1/3} + (1/10)delta_3; dual certificate
    q(x) = (7/3)x^2 + (17/9)x + 1/3 with q(x) - x^3 = -(x-3)(x+1/3)^2 >= 0 on [-1,3], so
    m_3 <= E[q] = (7/3)*1 + 0 + 1/3 = 8/3.
- Slice (m_1, m_2) = (0, 2):  m_3 ranges exactly over [2, 14/3].
  - min 2: primal (2/3)delta_{-1} + (1/3)delta_2; dual q(x) = 3x^2 - 4 with
    x^3 - q(x) = (x+1)(x-2)^2 >= 0, so m_3 >= E[q] = 3*2 - 4 = 2.
  - max 14/3: primal (9/11)delta_{-2/3} + (2/11)delta_3; dual
    q(x) = (5/3)x^2 + (32/9)x + 4/3 with q(x) - x^3 = -(x-3)(x+2/3)^2 >= 0, so
    m_3 <= E[q] = (5/3)*2 + 4/3 = 14/3.

All certificates (polynomial identities, interval sign conditions, primal moment
computations) are verified exactly in the verifier. Consequences:
- On the non-CM slice (0,1), the true Sym^2 value m_3 = 1 and the reflection-symmetric
  value m_3 = 0 are both feasible with identical (m_1, m_2) — hence identical B(k,c,d) —
  while differing in skewness. No bound factoring through 2nd-moment data can separate them.
- On the CM slice (0,2), the box asymmetry forces m_3 >= 2 > 0 (skewness is partially
  forced), but m_3 = 2, 3, and 14/3 are all feasible with identical 2nd-moment data, so the
  exact CM signature m_3 = 3 (and m_4 = 10) cannot be certified by any 2nd-moment bound.
- What is necessary and sufficient to break the degeneracy: a 3rd/4th-moment functional
  (exact values in Theorems 1.4/1.5), or one-sided cap data (c_-, c_+) = (1, 3) instead of
  a single symmetric cap.

### Theorem 2.2 (sharp cap constants under the asymmetric box [-1,3])
Around the mean mu = 0, the box [-1,3] forces any symmetric cap c = max(|-1|, |3|) = 3,
while the true second moments are m_2 = 1 (non-CM) and m_2 = 2 (CM). Substituting into
B(k,c,d) = 2kc^2(d+2)/(d-k+2) with d = 3 (Sym^2 is 3-dimensional), k = 1:

    Sym^2 box cap:   B(1, 3, 3) = 45/2 ;  variance-matched B(1, 1, 3) = 5/2 ;  ratio = 9.
    GL_2  box [-2,2]: B(1, 2, 2) = 32/3 ; variance-matched B(1, 1, 2) = 8/3 ; ratio = 4.

So at EQUAL true variance (m_2 = 1 for both a_p/sqrt(p) on [-2,2] and x_p on [-1,3],
non-CM), the asymmetric box inflates the symmetric-cap defect constant by the exact factor
9/4 relative to GL_2, and by 9 relative to the variance-matched constant. By contrast, the
mean-anchored sharp box variance bound Var <= (mu - a)(b - mu) gives 3 for [-1,3] (attained
by (3/4)delta_{-1} + (1/4)delta_3) versus 4 for [-2,2] (attained by (1/2)delta_{-2} +
(1/2)delta_2) — the asymmetric box is tighter under a one-sided (asymmetry-aware) bound.
The obstruction is therefore precisely: symmetric-cap 2nd-moment bounds must pay c^2 = 9
and cannot see m_3 at all; asymmetry-aware (one-sided cap or higher-moment) data is required
to exploit the [-1,3] structure.

---

## Exact Hodge-primitive computations on S = E x E (supplement to Front 2)

Intersection facts used (all exact): F_1 = {0}xE, F_2 = Ex{0}, Delta = diagonal;
F_i^2 = Delta^2 = 0, F_1.F_2 = 1, F_i.Delta = 1; for phi in End(E) with graph Gamma_phi:
Gamma_phi.F_1 = 1, Gamma_phi.F_2 = deg(phi), Gamma_phi.Gamma_psi = deg(phi - psi),
Gamma_phi^2 = 0. H = F_1 + F_2 (ample, H^2 = 2).

### Theorem 3.1 (non-CM, rho = 3)
NS(E x E) has Gram matrix G = [[0,1,1],[1,0,1],[1,1,0]] in the basis (F_1, F_2, Delta):
- det G = 2; characteristic polynomial lambda^3 - 3lambda - 2 = (lambda-2)(lambda+1)^2,
  eigenvalues exactly {2, -1, -1}, signature (1, 2) (Hodge index).
- H^perp = ker(v -> v.H) has Z-basis u = F_1 - F_2, v = Delta - F_1 - F_2 (saturated;
  minors gcd = 1), with restricted Gram exactly [[-2,0],[0,-2]].
- Hence -Q|_{H^perp} is positive definite, isomorphic to 2 times the standard rank-2
  lattice: minimal norm 2, discriminant exactly 4 = det(G) * H^2.

### Theorem 3.2 (CM, rho = 4)
For CM by the order Z[omega], omega^2 - t*omega + n = 0, in the basis
(F_1, F_2, Delta, Gamma_omega) the Gram matrix has
- det = t^2 - 4n exactly (the order discriminant; e.g. Z[i]: -4, Z[zeta_3]: -3,
  Z[(1+sqrt(-7))/2]: -7), signature (1, 3);
- H^perp has Z-basis (1,-1,0,0), (-2,0,1,0), (-(1+n),0,0,1) (saturated), and
  det(Gram(H^perp)) = det(NS) * H^2 = 2(t^2 - 4n) exactly
  (|disc| = 8, 6, 14 for the three orders above); -Q|_{H^perp} is positive definite
  (verified by exact Sylvester criterion), so the Hodge-primitive complement is again a
  positive-definite lattice after sign flip — the square-completion / k^2-scaling key
  transfers to -Q|_{H^perp} with these exact discriminants.

### Theorem 3.3 (exact isogeny / endomorphism rank-gap criterion)
For phi in End(E) with trace t_phi and degree d_phi, let phi_bar = t_phi - phi (conjugate)
and A_phi := Gamma_phi - Gamma_{phi_bar}. Then exactly:
- A_phi lies in H^perp (both graphs have the same intersection 1 + d_phi with H);
- Q(A_phi) = -2*deg(phi - phi_bar) = -2*(4*d_phi - t_phi^2) = -2*Delta_phi, where
  Delta_phi := 4*d_phi - t_phi^2 > 0 iff phi not in Z (Cayley-Hamilton:
  (phi - phi_bar)^2 = t_phi^2 - 4*d_phi = -Delta_phi; Cauchy-Schwarz equality t^2 = 4d
  iff phi = phi_bar iff phi in Z);
- for phi = u + v*omega in Z[omega]: 4*d_phi - t_phi^2 = v^2*(4n - t^2) exactly, so
  Q(A_phi) = -2*v^2*(4n - t^2), and A_phi = 0 iff v = 0 iff phi in Z.

Consequently End(E) != Z iff rho(NS) >= 4 iff there exists a nonzero Hodge-primitive class
of the form Gamma_phi - Gamma_{phi_bar} with norm exactly -2*Delta_phi < 0. All identities
were verified exactly in the verifier for eight endomorphisms per CM order (gamma vectors
checked against every direct intersection formula; e.g. for Z[(1+sqrt(-7))/2], phi = omega
gives Q(A) = -14 = -2*1*7, phi = 2*omega gives Q(A) = -56 = -2*4*7).

### Theorem 3.4 (graph additivity lemma, exact)
In NS(E x E): Gamma_{a+b} = Gamma_a + Gamma_b + (deg(a+b) - deg(a) - deg(b))*F_1 - F_2.
(Verified exactly via all intersection pairings; used to build all graph classes.)

---

## Front 3 — Exact empirical verification (verifier `work/sym2_moments_exact.py`)

Method (all exact): a_p computed by completing the square in y and Legendre symbols
(tables built by exact squaring mod p); cross-validated against full brute-force point
counting for all odd p <= 30 on every curve, and b_p = a_p^2 - p cross-validated
independently via #E(F_{p^2}) for all good p <= 64 (F_{p^2} square test via the exact norm
criterion "z is a square in F_{p^2} iff Norm(z) is a square in F_p", itself validated
against full F_{p^2} x F_{p^2} brute force at p = 3, 5, 7 on every curve; p = 2 handled by
brute force over F_4). Curves (minimal models; bad primes = prime support of Delta):

    11a1 : y^2 + y = x^3 - x^2 - 10x - 20      Delta = -11^5        bad = {11}      j = -122023936/161051   non-CM
    14a1 : y^2 + xy + y = x^3 + 4x - 6         Delta = -2^6 * 7^3   bad = {2, 7}     j = 9938375/21952      non-CM
    37a1 : y^2 + y = x^3 - x                   Delta = 37           bad = {37}       j = 110592/37          non-CM
    389a1: y^2 + y = x^3 + x^2 - 2x            Delta = 389          bad = {389}      j = 1404928/389        non-CM
    27a1 : y^2 + y = x^3 - 7                   Delta = -3^9         bad = {3}        j = 0                  CM by Z[zeta_3]
    32a1 : y^2 = x^3 - x                       Delta = 2^6          bad = {2}        j = 1728               CM by Z[i]
    49a1 : y^2 + xy = x^3 - x^2 - 2x - 1       Delta = -7^3         bad = {7}        j = -3375              CM by Z[(1+sqrt(-7))/2]

Note on 27a1: the short model y^2 = x^3 - 432 quoted in the problem statement is
Q-isomorphic to the minimal model y^2 + y = x^3 - 7 via x = 4X, y = 8Y + 4 (exact polynomial
identity (8Y+4)^2 - ((4X)^3 - 432) = 64*(Y^2 + Y - X^3 + 7) verified in the verifier; the
two models give identical a_p at all odd p <= 500). The minimal model has bad primes {3}
only; all conclusions are unaffected.

CM characterization verified exactly (both directions, zero mismatches, all good
p <= 10000): inert in K iff a_p = 0, split iff a_p != 0 —
27a1: 617 inert / 611 split; 32a1: 619 inert / 609 split; 49a1: 620 inert / 608 split.
Non-CM supersingular counts (a_p = 0) for good p <= 10000: 11a1: 15, 14a1: 24, 37a1: 9,
389a1: 8 (density zero, as expected).

### Exact tables: good primes p <= 500, a_p and b_p = a_p^2 - p (verbatim from verifier output)

```
### 11a1 primes
2 3 5 7 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131
137 139 149 151 157 163 167 173 179 181 191 193 197 199 211 223 227 229 233 239 241 251 257 263 269
271 277 281 283 293 307 311 313 317 331 337 347 349 353 359 367 373 379 383 389 397 401 409 419 421
431 433 439 443 449 457 461 463 467 479 487 491 499
### 11a1 a_p
-2 -1 1 -2 4 -2 0 -1 0 7 3 -8 -6 8 -6 5 12 -7 -3 4 -10 -6 15 -7 2 -16 18 10 9 8 -18 -7 10 -10 2 -7
4 -12 -6 -15 7 17 4 -2 0 12 19 18 15 24 -30 -8 -23 -2 14 10 -28 -2 -18 4 24 8 12 -1 13 7 -22 28 30
-21 -20 -17 -26 -5 -1 -15 -2 2 -30 20 22 -18 -11 40 -11 35 -12 12 -11 -27 20 23 -8 20
### 11a1 b_p
2 -2 -4 -3 3 -13 -19 -22 -29 18 -28 23 -7 17 -17 -34 83 -18 -62 -57 21 -47 136 -48 -97 153 217 -9
-32 -63 193 -88 -39 -49 -147 -108 -147 -23 -137 46 -132 98 -177 -193 -199 -67 138 97 -4 343 661
-177 278 -253 -67 -169 513 -273 43 -267 283 -243 -167 -312 -148 -282 147 437 551 88 41 -78 303 -354
-382 -164 -393 -397 491 -19 63 -107 -312 1161 -322 776 -313 -317 -342 262 -79 42 -427 -99
### 14a1 primes
3 5 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131 137
139 149 151 157 163 167 173 179 181 191 193 197 199 211 223 227 229 233 239 241 251 257 263 269 271
277 281 283 293 307 311 313 317 331 337 347 349 353 359 367 373 379 383 389 397 401 409 419 421 431
433 439 443 449 457 461 463 467 479 487 491 499
### 14a1 a_p
-2 0 0 -4 6 2 0 -6 -4 2 6 8 -12 6 -6 8 -4 0 2 8 -6 -6 -10 0 -4 12 2 6 -16 18 18 14 -18 8 -4 -16
-12 -12 -12 20 24 14 -18 20 -4 8 18 -4 -6 24 -10 -18 18 0 -12 -16 -10 -6 -22 24 2 -24 -10 6 8 14
-24 -28 18 -24 8 14 -16 36 18 20 -18 14 6 -10 24 -34 8 -12 18 -10 12 32 -6 -36 -16 -12 -4
### 14a1 b_p
1 -5 -11 3 19 -15 -23 7 -15 -33 -5 21 97 -17 -23 3 -51 -71 -69 -15 -47 -53 3 -101 -87 37 -105 -77
129 193 187 57 175 -87 -141 93 -23 -29 -35 219 385 3 127 201 -195 -159 97 -213 -197 337 -141 73 67
-263 -125 -15 -177 -245 201 283 -303 265 -213 -281 -267 -141 229 435 -29 217 -303 -177 -123 913 -65
3 -77 -213 -383 -321 145 723 -375 -299 -125 -357 -317 561 -431 817 -231 -347 -483
### 37a1 primes
2 3 5 7 11 13 17 19 23 29 31 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131
137 139 149 151 157 163 167 173 179 181 191 193 197 199 211 223 227 229 233 239 241 251 257 263 269
271 277 281 283 293 307 311 313 317 331 337 347 349 353 359 367 373 379 383 389 397 401 409 419 421
431 433 439 443 449 457 461 463 467 479 487 491 499
### 37a1 a_p
-2 -3 -2 -1 -5 -2 0 0 2 6 -4 -9 2 -9 1 8 -8 8 9 -1 4 -15 4 4 3 18 -12 -16 -18 1 -12 -6 4 -5 16 23
-18 -12 9 18 5 -4 -26 3 2 -13 -17 -16 7 6 -6 14 -2 0 19 -6 -31 12 12 4 -2 -17 0 22 22 -2 -25 -10 6
8 -15 8 -19 15 20 4 -5 18 20 7 -24 -30 9 28 1 36 18 30 -22 -2 14 -24 -28 12
### 37a1 b_p
2 6 -1 -6 14 -9 -17 -19 -19 7 -15 40 -39 34 -52 5 3 -3 10 -72 -63 142 -73 -81 -92 221 37 147 211
-126 13 -101 -123 -124 105 372 161 -23 -92 145 -156 -175 483 -188 -195 -42 66 29 -180 -197 -203 -45
-247 -257 98 -233 690 -133 -137 -267 -289 -18 -311 171 167 -327 288 -247 -313 -289 -134 -303 -12
-154 17 -373 -372 -77 -9 -370 155 469 -352 345 -442 847 -133 439 21 -463 -283 89 293 -355
### 389a1 primes
2 3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131
137 139 149 151 157 163 167 173 179 181 191 193 197 199 211 223 227 229 233 239 241 251 257 263 269
271 277 281 283 293 307 311 313 317 331 337 347 349 353 359 367 373 379 383 397 401 409 419 421 431
433 439 443 449 457 461 463 467 479 487 491 499
### 389a1 a_p
-2 -2 -3 -5 -4 -3 -6 5 -4 -6 4 -8 -3 12 -2 -6 3 -8 -5 -10 -7 -13 -12 -8 -9 -4 -6 0 2 9 11 2 -2 16
10 -10 -6 -20 8 15 -19 15 -4 -18 8 -2 7 -5 12 -8 -6 5 -30 22 8 -24 3 -8 17 -12 -9 -10 26 -7 19 -22
4 -18 9 -10 14 -20 2 -22 4 -7 24 -22 -1 -35 -16 11 29 16 35 -24 -9 -14 -27 28 36 20 -27 -36
### 389a1 b_p
2 1 4 18 5 -4 19 6 -7 7 -15 27 -32 101 -43 -17 -50 3 -42 29 -24 90 61 -25 -16 -85 -67 -107 -105
-32 -6 -127 -133 117 -49 -51 -121 237 -103 52 182 44 -175 131 -133 -195 -162 -198 -83 -165 -197
-214 659 233 -193 313 -260 -207 12 -137 -202 -193 369 -262 48 167 -315 -13 -266 -249 -157 41 -363
111 -363 -334 179 83 -408 806 -165 -310 408 -183 782 127 -376 -265 266 317 817 -87 238 797
### 27a1 primes
2 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131
137 139 149 151 157 163 167 173 179 181 191 193 197 199 211 223 227 229 233 239 241 251 257 263 269
271 277 281 283 293 307 311 313 317 331 337 347 349 353 359 367 373 379 383 389 397 401 409 419 421
431 433 439 443 449 457 461 463 467 479 487 491 499
### 27a1 a_p
0 0 -1 0 5 0 -7 0 0 -4 11 0 8 0 0 0 -1 5 0 -7 17 0 0 -19 0 -13 0 2 0 20 0 0 23 0 -19 14 -25 0 0 0
-7 0 23 0 11 -13 -28 0 -22 0 0 17 0 0 0 0 29 26 0 32 0 -16 0 35 0 -1 5 0 -37 0 0 35 -13 29 0 0 -34
0 -31 0 -19 0 2 -28 0 0 -10 0 23 0 0 -25 0 32
### 27a1 b_p
-2 -5 -6 -11 12 -17 30 -23 -29 -15 84 -41 21 -47 -53 -59 -60 -42 -71 -24 210 -83 -89 264 -101 66
-107 -105 -113 273 -131 -137 390 -149 210 39 462 -167 -173 -179 -132 -191 336 -197 -78 -42 561 -227
255 -233 -239 48 -251 -257 -263 -269 570 399 -281 741 -293 -51 -311 912 -317 -330 -312 -347 1020
-353 -359 858 -204 462 -383 -389 759 -401 552 -419 -60 -431 -429 345 -443 -449 -357 -461 66 -467
-479 138 -491 525
### 32a1 primes
3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131
137 139 149 151 157 163 167 173 179 181 191 193 197 199 211 223 227 229 233 239 241 251 257 263 269
271 277 281 283 293 307 311 313 317 331 337 347 349 353 359 367 373 379 383 389 397 401 409 419 421
431 433 439 443 449 457 461 463 467 479 487 491 499
### 32a1 a_p
0 -2 0 0 6 2 0 0 -10 0 -2 10 0 0 14 0 -10 0 0 -6 0 0 10 18 -2 0 0 6 -14 0 0 -22 0 14 0 22 0 0 -26
0 -18 0 -14 -2 0 0 0 0 30 26 0 -30 0 2 0 -26 0 -18 10 0 -34 0 0 26 22 0 18 0 -10 34 0 0 14 0 0 -34
38 2 -6 0 30 0 34 0 0 -14 42 38 0 0 0 0 0 0
### 32a1 b_p
-3 -1 -7 -11 23 -13 -19 -23 71 -31 -33 59 -43 -47 143 -59 39 -67 -71 -37 -79 -83 11 227 -97 -103
-107 -73 83 -127 -131 347 -139 47 -151 327 -163 -167 503 -179 143 -191 3 -193 -199 -211 -223 -227
671 443 -239 659 -251 -253 -263 407 -271 47 -181 -283 863 -307 -311 363 167 -331 -13 -347 -249 803
-359 -367 -177 -379 -383 767 1047 -397 -373 -419 479 -431 723 -439 -443 -253 1307 983 -463 -467
-479 -487 -491 -499
### 49a1 primes
2 3 5 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 101 103 107 109 113 127 131
137 139 149 151 157 163 167 173 179 181 191 193 197 199 211 223 227 229 233 239 241 251 257 263 269
271 277 281 283 293 307 311 313 317 331 337 347 349 353 359 367 373 379 383 389 397 401 409 419 421
431 433 439 443 449 457 461 463 467 479 487 491 499
### 49a1 a_p
1 0 0 4 0 0 0 8 2 0 -6 0 -12 0 -10 0 0 4 16 0 8 0 0 0 0 0 -20 18 2 16 0 -10 0 22 -24 0 -20 0 0 4 0
8 18 -26 0 -12 0 0 0 22 16 0 0 0 32 0 0 -10 -26 0 0 0 0 0 -34 36 30 4 0 0 8 0 22 -12 0 -38 0 -34 0
0 -26 32 0 0 -20 2 -6 0 -40 0 0 -24 44 36
### 49a1 b_p
-1 -3 -5 5 -13 -17 -19 41 -25 -31 -1 -41 101 -47 47 -59 -61 -51 185 -73 -15 -83 -89 -97 -101 -103
293 215 -109 129 -131 -37 -139 335 425 -157 237 -167 -173 -163 -181 -127 131 479 -199 -67 -223 -227
-229 251 17 -241 -251 -257 761 -269 -271 -177 395 -283 -293 -307 -311 -313 839 965 563 -331 -349
-353 -295 -367 111 -235 -383 1055 -397 755 -409 -419 255 593 -433 -439 -43 -445 -421 -461 1137 -467
-479 89 1445 797
```

Endpoint attainment (p <= 500), exact:
- b_p = -p (iff a_p = 0): 11a1 at p in {19, 29, 199}; 14a1 at {5, 11, 23, 71, 101, 263};
  37a1 at {17, 19, 257, 311}; 389a1 at {107}; 27a1 at all 48 good primes p == 2 mod 3
  (including p = 2); 32a1 at all 52 good primes p == 3 mod 4; 49a1 at all 52 good primes
  inert in Q(sqrt(-7)).
- b_p = 3p - 3 (iff p = k^2+k+1 and |a_p| = 2k+1): 37a1 at p = 3 (a_3 = -3);
  389a1 at p = 7 (a_7 = -5); no other curve attains it for p <= 500.

### Exact moment tables (empirical, scaled integers: value = integer / 10^9, exact error < 10^-9)

Theory (exact Fractions):
- non-CM: (m_1..m_6) = (0, 1, 1, 3, 6, 15)
- CM split half: (1, 3, 7, 19, 51, 141); CM overall: (0, 2, 3, 10, 25, 71)

Primary range (good primes p <= 500, n = 93-94 per curve):

    11a1 : m1=-73203795 m2=829425959 m3=669705368 m4=2200441064 m5=4242759366 m6=10928436654
    14a1 : m1=-68716096 m2=737469675 m3=412831979 m4=1409915911 m5=2040028616 m6=4669692118
    37a1 : m1=-92486944 m2=902271941 m3=674376673 m4=2388101120 m5=4335513343 m6=10740941300
    389a1: m1=-6729240  m2=804786272 m3=704408006 m4=2184647262 m5=4344763413 m6=11026754385
    27a1 : m1=-125041417 m2=1684082519 m3=1976133651 m4=7044946876 m5=16198789799 m6=45084403983
    32a1 : m1=-115886197 m2=1789603260 m3=2232727112 m4=7807008871 m5=18244190345 m6=50795133797
    49a1 : m1=-88796543  m2=1775522297 m3=2265800270 m4=7812751566 m5=18367948048 m6=51074683266

Supplementary range (good primes p <= 10000, n = 1227-1228 per curve):

    11a1 : m1=-8547068  m2=953884651  m3=874785384  m4=2653078853  m5=5085705712  m6=12562113387
    14a1 : m1=-18312902 m2=992606698  m3=966658020  m4=2934588963  m5=5846422287  m6=14657601793
    37a1 : m1=-12415485 m2=952401077  m3=942129689  m4=2866588309  m5=5786350894  m6=14626288134
    389a1: m1=-16382449 m2=982126776  m3=954645253  m4=2930335780  m5=5875723926  m6=14786792593
    27a1 : m1=-4617241  m2=1970837361 m3=2901696831 m4=9667161032  m5=23933603956 m6=67628515073
    32a1 : m1=-22014645 m2=1952202428 m3=2846814489 m4=9570305157  m5=23726596932 m6=67271473310
    49a1 : m1=-20491177 m2=1954617136 m3=2850625447 m4=9555538806  m5=23623273299 m6=66805192992

Reading (exact rational comparisons, all checked in the verifier): non-CM curves converge to
(0,1,1,3,6,15); CM curves converge to (0,2,3,10,25,71) — m_2 separation ~0.95 vs ~1.96,
m_3 ~0.93 vs ~2.87, m_4 ~2.8 vs ~9.6. The verifier checks, with exact Fraction arithmetic:
per-curve |m_k^emp - m_k^theory| within generous exact noise tolerances; group separation
m_2^CM - m_2^nonCM > 1/2, m_3 diff > 1, m_4 diff > 3 for all 12 (CM, non-CM) pairs; and the
falsification checks |m_3^emp - 3| < |m_3^emp - 2| and |m_4^emp - 10| < |m_4^emp - 7| for
each CM curve.

---

## Verifier receipt (R4)

`work/sym2_moments_exact.py` — 246 checks, 0 failures, exit code 0, runtime ~10 s.
Run three times with the R4 flag sets; outputs byte-identical:

    python3 -I -B           sym2_moments_exact.py   -> SHA-256 26a285c1bba2ecefdda608cfbb57deaadd9e2cf36f1e7225dd6b5e7f4cd98bb8
    python3 -I -O -B        sym2_moments_exact.py   -> SHA-256 26a285c1bba2ecefdda608cfbb57deaadd9e2cf36f1e7225dd6b5e7f4cd98bb8
    python3 -I -B -W error  sym2_moments_exact.py   -> SHA-256 26a285c1bba2ecefdda608cfbb57deaadd9e2cf36f1e7225dd6b5e7f4cd98bb8

Properties: zero floating point (int + Fraction only; scanned), zero bare asserts (all
checks via an explicit check() collector; behavior identical under -O), deterministic
output (fixed ranges, sorted iteration, stdout only).

---

## Conclusions for the fork-join

1. The Master Key's degree-2 -> degree-3 transfer is exact on the trace side:
   b_p = a_p^2 - p, x_p = U_2(cos theta_p) = 1 + 2cos(2 theta_p), with the sharp asymmetric
   integer Weil interval [-p, 3p-3] (endpoints characterized exactly).
2. The 2nd-moment spectral-defect bound does NOT transfer cleanly as a discriminator of the
   Sym^2 asymmetry: on the box [-1,3] the slices (m_1,m_2)=(0,1) and (0,2) leave m_3
   undetermined over [0, 8/3] and [2, 14/3] respectively, and the symmetric cap is forced to
   c = 3 (constant 9) where the variance warrants c^2 = 1 (non-CM) — an exact 9/4 inflation
   over the GL_2 box at equal variance. Certifying the Sym^2 skewness requires 3rd/4th-moment
   functionals or one-sided caps (c_-, c_+) = (1, 3).
3. Correction to the problem statement (adversarial falsification): the exact CM moments of
   x_p are (0, 2, 3, 10, 25, 71), not (0, 2, 2, 7, ...); derived three independent ways and
   confirmed empirically at n = 1228 primes per curve. The non-CM values (0, 1, 1, 3, 6, 15)
   are confirmed as stated.
4. The square-completion / k^2-scaling torsion-free key DOES transfer to the Hodge-primitive
   complement: -Q|_{H^perp} is positive definite with exact discriminant 4 (non-CM, and
   moreover -Q|_{H^perp} = 2 * standard rank-2 lattice) and 2|t^2 - 4n| (CM orders), and the
   endomorphism rank-gap criterion is exact: A_phi = Gamma_phi - Gamma_{phi_bar} in H^perp
   with Q(A_phi) = -2(4d - t^2) = -2v^2(4n - t^2) > 0 in absolute value iff phi not in Z.

Suggested formalization targets for the final stager (all statements above are exact and
machine-checked here): Theorems 1.1-1.5, 2.1-2.2, 3.1-3.4 as listed verbatim in this memo.

Hygiene: this memo and the verifier contain no filesystem paths, no internal project IDs,
no model/CLI/vendor names, and no co-author trailers. No commits were made (the workdir is
not a git repository); nothing was pushed.
