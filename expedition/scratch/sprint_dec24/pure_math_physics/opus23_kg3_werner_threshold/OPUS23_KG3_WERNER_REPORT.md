# A certified lower bound for the two-qubit Werner visibility v_c = 1/K_G(3)

## Result

| | Exact value | Decimal |
|---|---|---|
| Lower bound on v_c | **13839711/20000000** | 0.69198555 |
| Upper bound on K_G(3) | **20000000/13839711** | 1.44511688141464803708... |
| Margin over v record | 547901/2000000000000 | 0.00000027395050 |
| Margin under K_G(3) record | | 0.00000057210835196291... |

So **v_c >= 0.69198555 and K_G(3) <= 20000000/13839711 < 1.4451168815**.

This improves the best bounds found in the literature search (`PRIOR_ART_KG3.md`): v_c > 0.69198527604950 and K_G(3) < 1.445117453523.
The proof is computer-assisted: the lemmas below plus one run of `verify_kg3_werner.py`, which uses integers and `Fraction` only.

**Two departures from the brief.**

1. **The verifier takes about 332 s with 4 processes, not under 60 s.** The loss from the polynomial filter is about 2.0/m^2, so this mixture needs N of about 2700 or more to beat the record at all. At N = 3401 the certificate needs 951,160,000 node products. I did not find a certificate that beats the record and checks in under 60 s.
2. **The certificate inequality is slightly weaker than the one in the brief.** I prove v_c >= r_m c_1 / (1 + kappa sum|c_n|) with kappa = 1.7823, not v_c >= r_m c_1 - sum|c_n|. The weaker form needs only Krivine's bound, proved below. The difference here is under 1e-7.

The target 0.6919860 named in the brief was not reached. The lower bound K_G(3) > 1.44508879 was not worked on.

## Notation

P_n is the Legendre polynomial and T_k the Chebyshev polynomial. N = 3401 and m = 1702, so N = 2m - 3.
The certificate has 46 pairs of closed curves on the unit sphere S^2 with weights w_p > 0 that sum to exactly 1 (integers over 2^40).
Each curve is x(s) = X(s)/|X(s)|, where X is a trigonometric polynomial with odd frequencies 1,...,639 and coefficients in 2^-44 Z.
kappa = 1.7823. v_c is the largest v such that v a.b (a, b in S^2) is a local correlation; v_c = 1/K_G(3) (Acin, Gisin, Toner).

## Lemma 1 (local model and filter)

Let f_p, g_p be odd measurable functions S^2 -> {-1,1}. Let R be a uniform random rotation and choose p with probability w_p.
Outputs f_p(Ra), g_p(Rb) have correlation C(a.b), with C = sum over odd n of c_n P_n, where

    c_n = (2n+1)/(16 pi^2) sum_p w_p  int int f_p(x) g_p(y) P_n(x.y) dx dy     (area measure on each sphere).

*Proof.* The average over R depends only on a.b. Integrate it against P_n and use int P_n^2 = 2/(2n+1). Even n vanish because f_p and g_p are odd. QED

Let rho(t) = const (P_m(t)/(t - r_m))^2, where r_m is the largest root of P_m, normalised to a probability density on the sphere around b.
Party B first replaces b by b' drawn from rho(b.b'). By Funk-Hecke, c_n is multiplied by lambda_n = E P_n(b.b'), so |lambda_n| <= 1.

* lambda_n = 0 for odd n > N, because rho has degree 2m - 2 = N + 1.
* lambda_1 = r_m, because int (t - r_m) rho dt is proportional to int P_m(t) [P_m(t)/(t - r_m)] dt = 0: the bracket has degree m - 1.

So no truncation assumption is made. The harmonics above N are removed exactly.

## Lemma 2 (Krivine) and the certificate inequality

*For every n and either sign, +-P_n(a.b)/kappa is a local correlation on S^2.*

*Proof.* By the addition theorem P_n(a.b) = <U(a), U(b)> with unit vectors U. Let c = log(1 + sqrt 2), so sinh c = 1.
In the direct sum of odd tensor powers put

    A(u) = sum_k sqrt(c^(2k+1)/(2k+1)!) u^(2k+1),    B(v) = sum_k (-1)^k sqrt(c^(2k+1)/(2k+1)!) v^(2k+1)   (tensor powers).

Both have squared length sinh c = 1, and <A(u), B(v)> = sin(c <u,v>). For a shared standard Gaussian family G,
E sign<G,A(u)> sign<G,B(v)> = (2/pi) arcsin(sin(c<u,v>)) = (2c/pi) <u,v>, since c < pi/2.
This gives P_n with factor 2c/pi, and 2c/pi >= 1/kappa: the program checks sinh(pi/(2 kappa)) <= 1. Mixing with independent coins lowers the factor to 1/kappa, and one party can flip the sign. QED

**Theorem.** If 0 < q <= r_m, c_1 > 0 and S >= sum over odd 3 <= n <= N of |c_n|, then v_c >= q c_1/(1 + kappa S).

*Proof.* Let s = sum |lambda_n c_n| <= S over the same n. Use the filtered model with probability 1/(1 + kappa s), and the Lemma 2 model for -sign(lambda_n c_n) P_n/kappa with probability kappa |lambda_n c_n|/(1 + kappa s).
All weights are nonnegative and sum to 1. The harmonics 3..N cancel and r_m c_1 a.b/(1 + kappa s) remains. A common fair sign makes the marginals uniform. QED

## Lemma 3 (rational bound for the Legendre root)

P_m is positive to the right of r_m. So P_m(q) <= 0 with 0 < q < 1 implies q <= r_m.
Only this lower bound for r_m is needed. With q = X/D the program computes A_k = k! D^k P_k(q) exactly from

    A_k = (2k-1) X A_(k-1) - (k-1)^2 D^2 A_(k-2)

and checks A_m <= 0.

## Lemma 4 (boundary integral)

*Let f = +1 on a region D and -1 elsewhere, g likewise with E, and let the boundaries be oriented piecewise smooth curves. For n >= 1*

    int int f(x) g(y) P_n(x.y) dx dy = 4/(n(n+1))  oint oint P_n(x.y) dx . dy.

*Proof.* Let L = x × grad on the sphere. Stokes gives oint_(bd D) F dx = int_D L F dA (as vectors). Hence the double line integral equals int_D int_E L_x . L_y P_n(x.y).
Rotation invariance gives (L_x + L_y) P_n(x.y) = 0, so L_x . L_y P_n = -L_x^2 P_n = n(n+1) P_n, because L^2 is the spherical Laplacian.
So the line integral is n(n+1) int_D int_E P_n. Finally f = 2 1_D - 1, g = 2 1_E - 1 and int P_n = 0. QED

Therefore c_n = (2n+1)/(4 pi^2 n(n+1)) sum_p w_p oint oint P_n(x.y) dx . dy.

**The curves define odd sign functions.** All frequencies are odd, so x(s + pi) = -x(s).
The program checks at every node that X1 X2' - X2 X1' exceeds |X| |X''| (bounded by coefficient sums) times half the node spacing, so the longitude increases for all s.
It checks that each longitude step is below a right angle and that X1 changes sign once per half period, so the curve winds once.
The curve is then a graph over longitude. Put f = +1 above it and -1 below. The antipodal map exchanges the two sides, so f is odd. Both curves of a pair have the same orientation.

**Normalisation.** For odd n the integrand is unchanged under s -> s + pi and under t -> t + pi. With M1, M2 nodes per half period the trapezoid rule gives

    c_n ~ (2n+1)/(n(n+1)) Lambda(P_n),   Lambda(P) = sum_p w_p/(M1 M2) sum_ij P(x_i.y_j) x'_i . y'_j,

and pi cancels.

## Lemma 5 (trapezoid error)

Let G be analytic and 2 pi-periodic in |Im s| <= eta. Moving the contour gives |G^(l)| <= e^(-|l| eta) sup over the lines Im s = +-eta of |G|.
So the mean over 2M nodes differs from the true mean by at most 2 sup|G|/(e^(2 M eta) - 1).

For complex s write x(s) = X/sqrt(X.X) = a + ib. Then |a|^2 - |b|^2 = 1 and a.b = 0. With |b| = sinh tau, x(s).y for a real unit vector y lies in the closed ellipse with foci +-1 and parameter e^tau.
There |P_n| <= e^(n tau), because P_n is a convex combination of the T_k with k <= n (Lemma 9).

Write X(s) = U + iV. Then sinh 2 tau = 2|U × V|/|X.X|, so tau <= |U × V|/(|U|^2 - |V|^2).
The program computes this ratio at all nodes of the line Im s = eta, giving tau0. Between nodes it uses M. Riesz's lemma: a real trigonometric polynomial of degree d and sup norm A satisfies h(s) >= A cos(d|s - s0|) near a maximum s0 with h(s0) = A.
Apply it to h = e.(U × V) - tau0 (|U|^2 - |V|^2) for a fixed unit vector e, after centring its range. If h <= 0 at nodes of spacing delta and h >= -B, then h <= B tan^2(d delta/4). Here d = 2 × 639. This gives tau <= tau0 + B tan^2(d delta/4)/min(|U|^2 - |V|^2).

Analyticity inside the strip follows from |X.X| >= |U|^2 - |V|^2 > 0, checked with coefficient majorants valid for all |Im s| <= eta.
Also |x'| <= |X'| (1 + cosh 2 tau)/sqrt|X.X|. The rule is applied first in s for real t, then in t at real nodes.

## Lemma 6 (binning)

*Taylor remainder.* If |P| <= e^(N eta) on the ellipse with parameter e^eta, then around a real centre 1 - u in [-1,1] the Taylor polynomial of order Q misses P by at most e^(N eta) (h/R)^Q/(1 - h/R) at distance h < R (Cauchy).
The circle of radius R lies in the ellipse with cosh eta = (|1+z| + |1-z|)/2 at its worst point, so

* eta <= sqrt(2) R/sqrt(u(2-u)) if 2R <= min(u, 2-u), from sqrt(a^2 + 2aRc + R^2) <= a + Rc + R^2(1-c^2)/(2(a+Rc)) and cosh eta >= 1 + eta^2/2;
* eta <= sqrt(2R) always.

For each node pair, u = 1 - x_i.y_j is assigned to a bin centre u_b of width w_b, and d, d e, d e^2, d e^3 are added as exact integers, with d = the weighted x'_i.y'_j in units 2^-60 and e = the offset in bin widths.
There are three bin levels: 2^-20 for the middle range, 2^-24 for 2^-12 <= 1 - |t| < 2^-5, and 2^-28 closer to |t| = 1. The Taylor remainder with Q = 4 is charged with the total |d| of each range.
On the middle level the low 16 of the 32 bits of e are replaced by their midpoint in e^2 and e^3 only (a table lookup). This changes e^2 and e^3 by at most 2^-16, and with |P_n''|/2 <= (N/sin)^2 and |P_n'''|/6 <= (N/sin)^3 it is charged as 2^-16 (x^2 + x^3), x = N w_b/sin(theta).
Bins with t < 0 are folded using P(-t) = -P(t).

*Rounding.* An inner product is wrong by less than 2^-47 in total. This is charged through |P_n'| <= n/sin(theta) (Bernstein) away from the ends and n^2 at the ends. Each integer d is within 2 units, and 4 are charged.

## Lemma 7 (coarse cells)

Consecutive bins are merged into 1025 cells. On a cell the bin functional is applied to the Taylor polynomial of order 24 of T_k around the cell centre.
The remainder is analytic, so its derivatives at a bin centre are bounded by Cauchy on a circle of radius 2 w_b, which stays within the enlarged cell radius h. With offsets at most 1/2 this costs a factor at most sum 4^-q < 3/2.
The program checks that the cells cover every bin exactly once.

## Lemma 8 (recurrence rounding)

The Taylor polynomials follow T_(k+2) = 2 T_2 T_k - T_(k-2) in the ring of polynomials modulo z^24, with fixed point 2^-80. The multiplier 2 T_2 is exact, so each step adds at most one unit per coefficient.
An error made j steps earlier is multiplied by U_j(T_2), and |U_j(T_2)| <= (j+1) e^(N eta) on the cell disc. By Cauchy each of its 24 coefficients has the same bound. Summing gives the (J+1)^2 term in the program, J = (N+1)/2.

## Lemma 9 (Legendre from Chebyshev)

From (1 - 2t cos(theta) + t^2)^(-1/2) = (1 - t e^(i theta))^(-1/2) (1 - t e^(-i theta))^(-1/2):

    P_n = sum_(j=0..n) g_j g_(n-j) T_|n-2j|,   g_j = C(2j,j)/4^j > 0,   and the coefficients sum to P_n(1) = 1.

So P_n is a convex combination, and an error bound valid for every Lambda(T_k) is valid for every Lambda(P_n).

## Conclusion of the computation

Let e be the sum of all error terms. Then c_1 >= (3/2)(Lambda(P_1) - e) and |c_n| <= (2n+1)/(n(n+1)) (|Lambda(P_n)| + e). The program inserts these in the theorem with exact fractions:

```
certificate sha256       5bb4953771dc78a25ec65f3c08b9105ae5bf18a5f32f70bba23de59a5b78adb2
exact division sites     36
pairs, N, m              46 3401 1702
node products            951160000
Legendre root bound q    0.999999002384299
c_1 lower bound          0.691986372784586
sum |c_n| upper bound    0.000000106186946
uniform functional error 0.000000013219352
aliasing part            0.000000000240014635
v_c lower bound          0.691985551485010
claimed v_cert           13839711/20000000
K_G(3) <= 1/v_cert       20000000/13839711 < 1.445116881414649
margin over v record     0.000000273950500
margin under K record    0.000000572108351
VERIFIED
```

## Checks

* **Three runs** (`-I -B`, `-I -O -B`, `-I -B -W error`): three-way parity is NOT established in this version of the report. 1 of 3 runs ended with exit 0 and VERIFIED. `run 1 [-I -B] exit 0 seconds 332`: stdout SHA-256 `5bcd2d15d480311fa112dbfa141c944f7090376aa092547a9930897965ad5b46`, stderr 0 bytes. 2 run(s) had not finished when it was written.
* **Mutations:** 148 of 148 mutants killed, 0 survivors (weights 17/17, structure 3/3, root 11/11, degree 9/9, radii 6/6, cells 20/20, claim 10/10, enclosures 26/26, constants 7/7, purity 8/8, curve validity 11/11, curve coefficients 20/20).
  Curve-coefficient mutants were judged on degrees n <= 21 only (old pair contribution replaced by the new one at every 8th node), not by a full rerun for each mutant. The other mutants go through the verifier's own functions.
* **Division check:** the audit replaces every `/` in the verifier by a checked division. division sites 36 executed 32 calls 84779 all Fraction. The 4 sites not executed are all in `main()`: one `Path` join and three uses of `1 / claim` or `RECORD_K - 1 / claim`, where `claim` is a `Fraction`. The curve routine was run on one curve, the other routines on the full certificate data.
* **Independent floating-point check:** the coefficients c_n, n <= 3401, from the first exact run agree with a separate double-precision program to 2.4e-10 in the worst case and 2.9e-10 in total. The certified error allowance is larger.
* No proof assistant was used and nobody else has reviewed the lemmas or the code.

## Imports

Besides the modules listed in the brief, the verifier uses `ast` (self-check), `math.comb` and `multiprocessing` (4 processes). All are in the standard library.

## Files

`verify_kg3_werner.py`, `kg3_certificate.json.gz`, `audit_kg3_mutations.py`, `kg3_analysis.json.gz` (functional values used only by the mutation audit; they come from an earlier full run that used exact e^2 and e^3, so its bound 0.691985589650 is slightly better than the final verifier's), `verify_stdout.txt`, `audit_stdout.txt`, `PRIOR_ART_KG3.md`, `SHA256SUMS`.

    python3 -I -B verify_kg3_werner.py
    python3 -I -B audit_kg3_mutations.py
    sha256sum -c SHA256SUMS
