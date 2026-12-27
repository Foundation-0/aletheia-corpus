# StructCert-Q models and proofs

All dimensional quantities use SI units. Angles are in radians. The certificates hold rational parameter values, matrices and interval endpoints. A prime denotes a time derivative and a superscript T denotes transpose. Matrix inequalities are strict unless stated otherwise.

## 0. Proof tools

### Positive forms and coordinate limits

For symmetric P, Sylvester's criterion gives P > 0 exactly when all leading principal minors are positive. The checker clears denominators by one positive multiplier and uses Bareiss elimination. At each stage the pivot is the next leading minor of the scaled matrix. The preceding positive pivot divides each update numerator exactly by the determinant identity for bordered minors.

For P > 0 the maximum of x_i² on V = x^T P x <= 1 is (P inverse)_ii by Cauchy-Schwarz in the P inner product. Hence the following bordered matrix is positive definite exactly when the maximum is below L². Here e_i is the coordinate vector and L > 0.

    [ P      e_i ]
    [ e_i^T  L²  ]

The engine uses rational elimination. The separate arithmetic audit expands each minor by signed permutations, combining products that use the same set of columns.

### Continuous steps

A row holds four pairs for a box B over the whole step and four for a box Y at its end, all scaled by 10^exp10. Given a starting box X, step size h > 0 and a smooth field f on this piece, the checker requires

    X + [0,h] f([t,t+h], B) subset B.

This includes X itself. For any starting point in X the integral operator maps continuous B-valued paths into the same closed set. In the sup norm weighted by exp(-a s) at elapsed time s, its Lipschitz constant is at most L/a for a state Lipschitz bound L on B. Choosing a > L gives a unique fixed point. Non-strict inclusion suffices.

Let x_k be the kth derivative divided by k factorial along the flow. Taylor's theorem component by component bounds the endpoint by

    sum_{k=0}^{N-1} h^k x_k(t,X) + h^N x_N([t,t+h],B).

The checker evaluates this expression by Horner's rule, requires inclusion in Y and passes Y to the next step. Endpoints can have different remainder times. Adjacent pieces share a state, with one-sided derivatives on each piece. No Taylor step straddles a forcing change. Whole-step bounds use B, including the time between rows.

### Enclosures and recurrences

The checker uses integer endpoints over S = 10^(exp10+12). It rounds lower endpoints down and upper endpoints up, including for negative products. It takes all four endpoint products before summing a dot product. Division uses the extrema at the denominator endpoints and requires a strictly positive denominator. Guard digits affect tightness only.

For x' = f the recursion is (k+1)x_(k+1) = f_k. Product coefficients are convolutions. Cubes use two successive products. For D = 1 + beta u², the coefficients of Q = u/D solve

    Q_k = (u_k - sum_{j=1}^k D_j Q_(k-j)) / D_0.

On [-1,1] the absolute terms of the sine and cosine series decrease to zero. At n/S the checker keeps exact partial sums with common denominator k! S^k and rounds only the final pair of consecutive sums outwards. Sine increases on this interval. Cosine is even and decreases with absolute angle, so its maximum uses the point nearest zero.

Writing s = sin(theta), c = cos(theta), differentiation gives, for k >= 1,

    k s_k =  sum_{j=1}^k j theta_j c_(k-j)
    k c_k = -sum_{j=1}^k j theta_j s_(k-j).

The engine instead scales coefficients by h^k and uses balls over 2^300. It bounds trigonometric variation from the midpoint by the input radius and adds the magnitude bound of the last series term for the remainder. The checker recomputes every inclusion independently.

## 1. Base isolation and drift

The state is (u, u', d, d'), where u is base displacement and d is relative storey drift. The ratio m is superstructure mass divided by base mass. Base and storey coefficients are normalised by their respective masses. Hs is storey height.

    u'' = -cb u' - kb u/(1 + beta u²) + m (cs d' + p(d)) - a_g(t)
    d'' = -(1+m)(cs d' + p(d)) + cb u' + kb u/(1 + beta u²)
    p(d) = (ks - g/Hs) d - alpha d³

P-Delta denotes the loss of restoring stiffness from gravity acting on a displaced storey. The collapse threshold d_col must satisfy alpha d_col² <= ks_lo - g/Hs, so the specified threshold is no greater than the zero-resistance drift.

### Theorem 1. Survival for all time

Within |u| <= u_max and |d| <= d_cert, the nonlinear restoring terms are linear in displacement with effective stiffnesses in the intervals

    kb_eff in [kb_lo/(1 + beta u_max²), kb_hi]
    ks_eff in [ks_lo - g/Hs - alpha d_cert², ks_hi - g/Hs].

Write x' = A x + b a_g with b = (0,-1,0,0)^T. A is affine in these stiffnesses and the dampings cb and cs. For P > 0 and tau > 0 the checker tests the following form at all 16 corners. Convex combinations give the same strict inequality throughout the box.

    [ -(A^T P + P A + tau P)   -abar P b  ]
    [ -abar b^T P                tau       ] > 0

Evaluating at (x, a_g/abar) gives V' <= tau ((a_g/abar)² - V) almost everywhere, strictly unless both arguments vanish. Integrating for |a_g| <= abar gives V(t) <= 1 + (V(0)-1) exp(-tau t) as long as the state remains in the displacement box.

The bordered tests place the closed unit ellipsoid strictly inside that box. Continuity rules out a first exit from the box when V(0) <= 1. Bounded state and locally uniform Lipschitz bounds permit continuation for all time. The argument allows measurable variation of kb, cb, ks and cs within their stated ranges.

### Theorem 2. Linear modal blindness

The second building starts at rest. On each lobe [a,b] of amplitude A the acceleration is F(t-a)(b-t), with F = 4A/(b-a)², and it vanishes elsewhere. The nonzero Taylor orders are at most two. Their coefficients are the value, F(a+b-2t) and -F. Endpoints and the midpoint when present enclose the quadratic for either sign of A. Endpoints suffice for its slope.

Both linear models omit beta and alpha. The first also omits g/Hs. The tangent model retains it. Solving the full linear equations includes all modes and their coupling. The comparison concerns time histories, with no response-spectrum combination rule.

For each linear tube the largest absolute drift bound D over its whole-step boxes must be at most the stated linear limit. The tube must extend through the pulse. For its final box let r_i bound |x_i|. A separate P > 0 satisfies

    sum_{i,j} |P_ij| r_i r_j <= 1
    A^T P + P A < 0
    (P inverse)_dd < D².

The unforced solution stays in this ellipsoid, so D also bounds every later drift. The nonlinear endpoint lies strictly beyond the witness level in absolute value. That level is at least twice d_col. Continuity implies an earlier threshold crossing. The equations continue mathematically beyond that crossing.

## 2. Vertical drop and tilt

The rigid block starts at rest with theta = y = 0. The fall stops at y = H. L is the distance to the mass centre and e is signed eccentricity. J, K and C are per unit mass. The delayed support has fraction q and arm b. Resistance r(t) is measurable in [r_lo,r_hi].

    J theta'' = g L sin(theta) - K (1 - y/H) theta - C theta'
                + g e cos(theta) + s(t) q g b
    y'' = g (1 - r(t) cos(theta) - q |s(t)|)

### Theorem 3. Two comparison bounds

Set F(z,y) = g L sin(z) - K (1-y/H) z. The checker proves g L cos(cap) > K at cap = 0.11 and g L sin(1) > K. Thus F increases in z for |z| <= cap and y >= 0. For z >= 0 it also increases in y. The comparison uses F with bounded external torque. It does not require monotonicity of e cos(theta) or of the full signed system.

For two ordered angles in this range, the difference in F at a common y is a bounded nonnegative multiple of the angular difference. The difference system for angle and rate then has nonnegative off-diagonal entries 1 and that multiple divided by J. Nonnegative added forcing preserves order. One proof adds a constant to the diagonal by exponential rescaling and iterates the resulting nonnegative integral equation.

The comparisons below start from zero. Their positive forcing and F(0,y) = 0 keep their angles nonnegative up to the relevant stopping boundary. For z in (0,1], concavity gives sin(z) >= z sin(1), so F(z,y) > 0 at y >= 0. With aligned positive eccentricity and push, multiplying the rate equation by exp(Ct/J) proves positive rate after the start until impact or 1 rad.

**Safe box.** Let tau = 0.175 s, E = 0.275 m and a = 0.1 rad. Allow |e| <= E and any measurable |s| <= 1 through tau, zero afterwards. While |theta| <= a, write

    c(a) = 1 - a²/2 <= cos(theta)
    fast(a) = g (1 - r_lo c(a))
    slow = g (1 - r_hi).

Then 0 <= y <= Y = fast(a) t²/2 because slow - g q > 0. The upper comparison uses F(Z,Y) with added torque g E plus q g b through tau. For either signed angle z = theta or -theta, oddness of F and the forcing bound give an upper differential inequality with F(z,y). Compare at the actual y first. Since Z >= 0, F(Z,Y) >= F(Z,y).

Both signed angles therefore stay below Z up to any first contact with a or impact. The whole upper tube stays strictly below a, excluding first contact. For T = tau + v its endpoint time satisfies

    (slow - g q) tau (tau + 2v) + slow v² >= 2H.

This integrates the slowest acceleration in each phase, so impact occurs by T. The roof point travels at most 2L |sin(theta)| <= 2L |theta| sideways. The strict tilt margin and 2L a <= clearance prove no contact for this point. The phrase "zero lateral kick" refers only to this clearance test.

**Aligned unsafe box.** Let s = 1 through a duration D in [tau,Dmax] = [0.186,0.198] s and zero afterwards. Let e be in [E,0.310] m with E = 0.292 m. Until impact or first reaching cap, the actual angle is nonnegative and its eccentricity torque is at least g E c(cap). The lower system uses this constant, the positive support torque only through tau, and a fall coordinate Y with

    Y'' = slow - g q Dmax/tau    through tau
    Y'' = slow                   afterwards.

The checker requires the first acceleration to be positive. For every t, (Dmax/tau) min(t,tau) >= min(t,D). Thus the integrated resistance allowance in Y is at least the actual support contribution. Integrating the speed inequality gives Y <= y. Since the lower angle is nonnegative, comparison at the actual y now places the lower angle below theta.

The lower tube stays inside cap and its final angle exceeds the toppling threshold with positive rate. The actual fall, while the angle remains below cap, satisfies for T >= tau

    2 y(T) <= fast(cap) T² - g q tau (2T - tau).

The right side at the tube endpoint is strictly below 2H. The corresponding integrated upper bound increases from zero, so impact cannot occur earlier while the comparison applies. If cap is reached first, the required tilt has already been attained before impact. Otherwise the endpoint proves it directly. The rate argument above covers subsequent motion up to impact or 1 rad.

## 3. Bridge deck

At constant wind speed U the bare deck has heave h and twist alpha.

    h''     = -kh h - (ch + l1 U) h' - l2 U² alpha
    alpha'' = -(ka - m2 U²) alpha - (ca - m1 U) alpha'
              + c3 (alpha')³ + m3 U h'

The tuned mass damper adds mu D to alpha'' and a coordinate z with z'' = -D, where D = kt (z-alpha) + ct (z'-alpha'). The state order is (h,h',alpha,alpha',z,z'), omitting the last pair for the bare deck.

### Theorem 4. Decay from a common initial box

Write W = U² and sigma = c3 (alpha')². In each speed cell [a,b] the state matrix A is affine in U, W and sigma. The checker tests all eight corners of [a,b] x [a²,b²] x [0,c3 R²] for a single P > 0 per cell, with R = 1/25 rad/s and lambda = 1/2000 per second.

    A^T P + P A + 2 lambda P < 0
    (P inverse)_(alpha',alpha') < R²

Convexity extends the first inequality throughout this larger box. Convexity of V and symmetry under x -> -x reduce initial-box containment to half the vertices. The second test keeps |alpha'| strictly below R on V <= 1. Integration gives V(t) <= V(0) exp(-2 lambda t) and excludes a first exit.

The speed cells have positive width, meet exactly and cover zero through each ceiling. The initial absolute limits in state order are (0.001,0.001,0.005,0.005,0.001,0.001). Each speed uses its own cell for all time.

### Theorem 5. Rate escape at 40 m/s

For the bare system, a symmetric form S has V0 = x0^T S x0 > 0 at x0 = (0,0,0,1/200) inside the initial box. The checker verifies at both endpoints of the sigma interval

    A^T S + S A - nu S > 0,    nu = 1201/1000000.

Affinity gives the inequality throughout the interval. While |alpha'| <= R, x^T S x >= V0 exp(nu t). S need not be positive definite. To exclude indefinite growth of the other coordinates with bounded rate, suppose the rate stays within R through time T. Put B = |alpha(0)| + RT, a = ch + l1 U and E = (h')² + kh h². Then

    |alpha| <= B
    E' = -2a (h')² - 2 l2 U² alpha h' <= (l2 U² B)²/a
    E <= M = E(0) + T (l2 U² B)²/a.

These bounds also permit continuation on every finite interval with bounded rate. Thus x^T S x is at most the sum of absolute entries of S times max(M, M/kh, B², R²). At T = 32768 s the checker proves that V0 times the degree-80 partial sum of exp(nu T) already exceeds this ceiling. Every omitted term is positive. This proves finite-time escape from the rate interval.

Scaling x0 by any factor in (0,1] still gives a positive start. The exponential eventually exceeds the polynomial bound, proving instability from arbitrarily small starts. The numerical deadline applies to x0 only. A separate tube at 70 m/s from x0 proves |alpha'| > 1/20 rad/s at 269/8 s.

### Theorem 6. First loss of local exponential stability

Define U_crit as the infimum of nonnegative speeds where the bare equilibrium lacks local exponential stability. For this smooth system the linearisation determines that property. If its eigenvalues have negative real parts, integrating the squared norm of the linear flow over positive time gives a positive quadratic form with derivative -||x||². The cubic term adds only order ||x||⁴ near zero.

Conversely, differentiating the flow at zero in each initial direction passes any local exponential estimate to the linear flow. An imaginary eigenvalue therefore excludes exponential stability. By Theorem 4 the search can start at 38 m/s.

For the linearisation put a = ch + l1 U, b = kh, d = ca - m1 U, e = ka - m2 U². Taking the determinant of the two coupled second-order equations gives the characteristic polynomial in z

    (z² + a z + b)(z² + d z + e) + l2 m3 U³ z
      = z⁴ + p z³ + q z² + r z + b e
    p = a + d,    q = b + e + a d,    r = a e + b d + l2 m3 U³.

Between 38 and 40 inclusive, d >= 0 and e, p, r, b are strictly positive. Zero cannot be a root. Substituting z = i w forces w² = r/p, and the real part then vanishes exactly when

    Delta(U) = (p q - r) r - p² b e = 0.

This polynomial has degree at most six. The checker recovers the coefficients c_j of Delta(38+x) by exact Newton interpolation at x = 0 through 6. Forward differences multiply the binomial polynomials in x. The seven values determine the entire polynomial. The checker proves a uniform negative derivative on 0 <= x <= 2 by testing

    c_1 + sum_{j=2}^6 j max(0,c_j) 2^(j-1) < 0.

Opposite strict endpoint signs isolate a unique root. Exact bisection and sign checks put it strictly between 39.231934 and 39.231935 m/s. Roots of a monic polynomial vary continuously as a multiset, so a root cannot leave the open left half-plane earlier. This identifies U_crit without asserting decay from the full initial box above 38 m/s.

The damped ceiling of 47.5 m/s exceeds the bare box ceiling by 25% and the 40 m/s witness speed by 18.75%. Dividing by the strict upper bound for U_crit gives a gain above 21.074833% over the bare critical speed.

## 4. Input and trust boundary

The checker accepts bounded ASCII JSON up to 8,000,000 bytes. It rejects duplicate decoded keys at any depth, booleans, null, non-finite numbers, decimals and exponents. Integer literals have at most 104 digits. Rational fields use reduced ASCII strings with at most 80 digits per part, a positive denominator and no redundant signs, whitespace or leading zeroes.

The digest covers sorted compact JSON of the statement. The CLI compares the digest with both the supplied value and the published pin. After replay it also compares every canonical statement field with the benchmark data in the checker. A different valid problem cannot inherit the published result. Witnesses remain subject to the proof checks.

The tests can omit hashing while retaining direct identity and all mathematical checks. A digest-only mutation retains the self-digest check. The checker, its benchmark data, Python's standard library and the arguments here form the trust base. The manifest checks file integrity against a trusted copy of the manifest.

## 5. Scope and limitations

* The low-order equations and parameters are illustrative and uncalibrated. The acceleration bound covers signals of unlimited duration. It gives a sufficient condition and makes no claim of optimality.

* Time variation within stiffness and damping ranges does not model a hysteretic memory state. Drift threshold crossing establishes a property of the chosen equations. Physical behaviour after material failure is outside their scope.

* The planar block has no horizontal translation, fragmentation, debris or air blast. The aligned unsafe range needs the specified full push. Imperfections between the certified regions remain unclassified.

* The deck assumes constant speed and quasi-steady forces. It omits turbulence, unsteady flutter derivatives and additional spatial modes. Rate escape does not establish a limit cycle or structural failure.

* These proofs cannot replace site-specific analysis, professional engineering review, applicable codes or permits.
