# VERDICT: AUDIT_COMPLETE
N1: PARTIAL, asymptotic rates supported with scope corrections | N2: CONFIRMED under the specified twist action | N3: CONFIRMED for the tested identities, with qualifications and extensions

**Independent numerical and exact-algebraic audit of Foundation-0/continuum #102 and #104.** Read-only inputs were the excavation report and the supplied heads at 23d10fdedf290dfa219c106ba48f50eebbea3189 and 91db554abb6b3e499e2761423319954106349c2e. Claim references below refer to those snapshots. The experiment uses no peer imports, executable dependencies, copied implementations, or peer outputs as initial conditions. The equations, model parameters and twist interval are shared mathematical inputs. No GPU, Lean, package installs, source changes, commits or pushes. This is a local audit, with no literature or priority assessment.

The most consequential correction is an exact neutral two-horizon counterexample to an unrestricted sentence in #104 §2.5. The most consequential positive result is the quadratic tensor variation on the second vacuum. The rotation factors and mixed-index sign survive. No evidence of exponential mass inflation appeared for the repaired logarithm with the specified power tails. Values of Mᵥ still depend on v at finite time.

## Claim ledger

CONFIRMED means that the stated algebra checks exactly or that the specified numerical trend survives the tests described. PARTIAL marks an extrapolation, limited coverage or a necessary qualification. DISCREPANCY marks a mismatch under an identified reading. FALSIFIED includes an explicit counterexample. No numerical test establishes global existence, differentiability to every order, nonlinear stability or cosmic censorship.

|Source and claim|Verdict|Evidence and scope|
|---|---|---|
|#102 REPAIRED_WALL_PROOF steps 0–4, common limiting Mᵥ|CONFIRMED|Power tails, two backgrounds and three interior rays each. Limit agrees to 0.047% at v = 9600.|
|Strictly affine M at finite v|FALSIFIED|Mᵥ varies. The theorem itself asserts a limit.|
|#102 smooth extension and #104 §2.2 exponential suppression|PARTIAL|Rates confirmed, very small log-frame curvature, finite limiting-radius evidence. Smooth extension to all orders relies on the written proof.|
|#102 corollary and #104 §2.3, P − N ladder|CONFIRMED|N = 2,3,4,5. Includes growth, decay and a slowly settling zero exponent.|
|#104 §2.5, soft exponents for 0 < σ < 1|CONFIRMED|Both exponents approach the predicted values. Literal asymptotic constants remain conditional on the dynamical limits.|
|Soft σ = 1 as a pure-power extension|DISCREPANCY|Logarithmic factors appear. #104's soft formula explicitly stops below 1.|
|#104 §2.5, a soft wall needs charge for an inner horizon|FALSIFIED|At σ = 1/2 an exact neutral counterexample exists. The monotone-T restriction matters.|
|#104 §2.4 bounded windows|CONFIRMED|Rates on both sides of both thresholds, including a change of sign between rays at γ/κ = 0.5003. Outside hypothesis B.|
|#104 §2.5 and #102 PARTICLES §3, charged derivative, strict threshold and example|CONFIRMED|Exact maximum, three numerical parameter sets straddling threshold, two example roots.|
|#102 ROTATION 3.1 and 3.3|CONFIRMED|Integral comparison and large-H contradiction, plus exact static and double-null coefficient checks.|
|#102 3.2, Sturm–Liouville equation and three quoted growth factors|CONFIRMED|Flux elimination, positive-coefficient comparison, transfer matrices and two adaptive solvers.|
|#102 3.4, sign, relabelling and growth|CONFIRMED|Local twist action, invariant matter and regular metric ratio. Off-diagonal equation included.|
|#104 §3, spherical eigenvalue and static repaired domain|CONFIRMED|Direct curvature components, including vanishing mixing. Pair-sum convention.|
|#104 §3, Kerr ring and cuts|PARTIAL|Exact cubic and simple zero given the quoted Kerr eigenvalues. Additional rings can occur in the other sector. No new computation of the full Kerr tensor.|
|#104 §4.1, flat weighted spectrum|CONFIRMED|Independent homogeneous Hessian in double-sum convention, denominators nonzero.|
|#104 §4.2, f′, f″ positive guarantee no tachyon everywhere|FALSIFIED|The scalar branch in §4.3 itself supplies the counterexample.|
|#104 §4.2, massless Palatini collapse|CONFIRMED|Exact on a smooth connected real positive branch with symmetric Ricci and torsion-free connection.|
|#104 massive Palatini conjecture|CONFIRMED|Still isotropic in matrix indices, generally a field-dependent conformal metric and modified potential. Branch caveat below.|
|#104 §4.3, second vacuum, both scalar masses, hilltop|CONFIRMED|Independent lapse variation, root checked by two high-precision methods.|
|#104 §4.3, spin-2 HAND claim|CONFIRMED|First-principles quadratic variation and curvature-shift check.|
|#104 §5, Lorentzian unboundedness|CONFIRMED|The displayed rotation alone is bounded. A second explicit path goes to minus infinity.|
|#104 §6.1, join identity, chain rule, Pinsker, 0.45 mean|CONFIRMED|Exact deterministic identity, probability-profile version for kernels, sharp constant. Mean is ensemble dependent.|
|Stochastic support-only refinement|FALSIFIED|Two different transition probabilities with identical support suffice.|

## N1. Characteristic evolution

**Method.** Put u = x³ on 0 ≤ x ≤ 1, x uniform with 20, 40 or 80 intervals. This gives the requested dx but differs from a grid in log u. The three reported rays a, b, c have x = 1/4, 1/2, 1 and u = 1/64, 1/8, 1. Define H = 2M/r³ − Q²/r⁴, F = r²ψ − 1, w = dψ/dH. Differentiation at fixed M gives g = 2(1+F)/r + w(Q²/r³ − 3Hr), and F_M = 2w/r. Combining the two outgoing constraints cancels K in ∂ᵤ ln(F/a) = −gp/F. The resulting transport system uses the state (r,M,ℓ = ln F,bₚ = ln p). In these equations a is the lapse factor, distinct from ray label a.

    I(x) = ∫₀ˣ 3s² g p/F ds,    ln a = ℓ − ℓ₀ + I
    rᵥ = −exp(ℓ₀−I)/2,          Mᵥ = L a
    (bₚ)ᵥ = −g/(2a),            ℓᵥ = (bₚ)ᵥ + 2w L exp(I−ℓ₀)/r
    ln R_VV = ln 8 + ln L + 2 ln a + ln w − 2 ln r

Each ray uses its own V normalization dV = dv/(2a). The equations transport ln F independently and leave the metric formula available for a residual check. The charged calculation assumes the indicated Maxwell substitution, outside the neutral proof. No thin shell was used. Quadratic interpolation integrates successive pairs of x intervals including the half-panel values. Classical RK4 uses Δv = 2dx through 120 and 8dx later, or 2dx throughout exponential runs. SciPy DOP853 uses independent adaptive stepping with relative and absolute tolerances 2e−12 and 1e−14. The two share the new spatial RHS. A second NumPy RHS uses a sliding ten-node interpolant, five-point Gauss integration on each interval and DOP853 on eight sensitive cases.

At v₀ = 12 set r = r₋ + 0.014 − 0.004u, p = 0.004 and M(0) = m − ∫₁₂^∞ L. Solve Mᵤ = KF/(2p) on this slice. Thus every initial r exceeds r₋ by at least 0.010. The smallest sampled initial F was 0.0066576. The static inner root is bracketed below m for charged cases and below 1.35m otherwise, with κ = g₋/2 > 0. The field definitions and independent initial data explain why finite-time amplitudes need not reproduce the source's last ray. The soft source actually uses β = 0.1 and Q² = 0.9. The value 0.5 is for the neutral cases.

|Series|m|β neutral|β soft|Q² soft|P|K|v end|
|---|---:|---:|---:|---:|---:|---:|---:|
|A|1|0.5|0.1|0.9|4|0.012|9600|
|B|1.2|0.6|0.125|1.22|3.25|0.024|9600|
|exp|1|0.5|—|—|—|0.012|600|

Neutral Q = 0. Power runs use L = v^(−P). Exponential runs use L = 0.05 exp(−γv). Total 31 cases × 3 grids × 2 time solvers = 186 integrations, plus eight alternate spatial solves. The raw histories are in horizon.json and refine.json.

### Resolution and error interpretation

Appendix A contains every final grid triple, both solvers, all three rays, signed target errors, observed orders and Richardson estimates. Appendix B follows every power-tail observable through five time windows. Fits use the slope through the two endpoints in log space, avoiding accidental reweighting of unequal time intervals. Power-law exponents use Δln v. Exponential rates use κΔv. Final windows are 7680–9600 and 480–600 respectively. Log-wall μ uses endpoint Mᵥ/μ₀. The quantity named mu in raw horizon.json is the log-wall normalization only.

For values C, D, E on increasingly fine grids, p_obs = log₂[(C−D)/(D−E)] for positive ratios and both differences above 2e−13 max(1,|E|). X₄ = E + (E−D)/15 is a **formal** fourth-order Richardson estimate. Do not rely on it when p is missing or far from 4. The ± spread in the tables is the maximum distance from fine DOP853 to both medium-grid results, fine RK4 and the alternate result where available. It is an empirical discretization check. It excludes finite-time bias and provides no rigorous continuum enclosure.

|Observable group|Largest ± spread|Largest absolute target error at final time|
|---|---:|---:|
|Log Mᵥ/μ₀|1.04e−8|4.663e−4|
|Log ln w rate / κ|1.01e−8|5.215e−4|
|Log ln R rate / κ|1.01e−8|1.042e−3|
|Algebraic M exponent|5.84e−10|0.02159|
|Algebraic R exponent|3.62e−7|0.03797|
|Soft M exponent, σ < 1|3.23e−10 or less|0.03679|
|Soft R exponent, σ < 1|2.12e−8 or less|0.04307|
|Soft endpoint M, R|same upper bounds|0.14750, 0.08629|
|Exponential R rate except γ = κ|6.09e−9 or less|6.49e−10|

Resolved median RK4 orders for log, algebraic, soft and exponential groups are 4.008, 3.990, 3.987 and 4.005. DOP853 spatial medians are 3.990, 3.780, 3.874 and 3.987. Only 110 of 225 DOP853 orders and 134 of 225 RK4 orders pass the sign and difference test. Some pass with negative p, e.g. As1_4 ray b R at −6.34. Small differences in a fitted slope can be dominated by cancellation and adaptive errors. Coarse ray a also switches panel parity on refinement. A single fourth-order claim for all outputs would be unjustified.

**Constraint failures and controls.** The direct metric residual is |F_geom−exp ℓ|/(1+exp ℓ). For the x constraints, seven-node derivative stencils measure relative error in Mₓ = 3x² KF/(2p) and absolute error in rₓ = −3x²p at the three sampled rays. A separate whole-grid diagnostic uses a second-order gradient, normalized by the maximum expected Mₓ. It fails badly at the shrinking layer next to x = 0, where the first ray retains finite mass. The method does not resolve the full transverse mass profile uniformly. Even the last-ray derivative is sensitive to differences between full and half panels and to subtraction of large nearly equal masses.

|DOP853 grid|Max metric residual over snapshots|Whole-grid M diagnostic|Max final sampled M relative|Max final sampled r absolute|
|---|---:|---:|---:|---:|
|20|8.26e−12|6565|98.76|2.88e−5|
|40|4.92e−12|6579|16.31|4.74e−6|
|80|2.98e−11|6579|2.392|6.93e−7|
|80 alternate, log and n = 2,3,4 only|6.63e−13|6580|5.85e−7|4.87e−12|

The alternate quadrature independently resolves the sampled derivative issue in the worst cases while preserving the reported rates. The whole-grid failure persists. Interpret the grid evidence as fixed-ray evidence only. The actual raw maximum for the fine Bn4 endpoint is 2.39148, falling to 5.84e−7 with the alternate stencil. At γ/κ = 2.5 the tiny final Mᵥ underflows to zero in binary64. Log curvature and ln a remain usable. Negative log couplings are retained even when exponentiation in negligible source terms underflows.

### Repaired logarithm

For w = exp(−βH), ψ = (1−w)/β. The horizon relation gives μ₀ = κr₋(r₋²/β−1)/(2W₋) = κr₋³/(2β). With finite limiting r, this implies (ln W)ᵥ → −κ(r₋/r∞)³ if the radial contribution vanishes. The predicted Mᵥ/μ₀ correction is 1 − P/(κv) at leading order for these pure power tails.

|Series|r₋|κ|μ₀|μ at 240|600|2400|9600|μ divided by corrected factor at 240|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|A|0.738679354|0.893816495|0.360260168|0.98126390|0.99252728|0.99813447|0.99953378|0.99990883|
|B|0.798577575|0.918280330|0.389713425|0.98518340|0.99409033|0.99852465|0.99963129|0.99992913|

These are ray b values. A final Mᵥ is 0.3600922074, 0.3600922074, 0.3600922076 on a,b,c. M/bare v tends toward a constant, while a nonzero 1/v slope correction suggests a subleading log v in M. The finite-time slope rules out strict affinity. At 240, log₁₀ R_VV on A is −68.436, −69.354, −70.533. The measured positive decay rates of ln W on 202–240 are 0.87558, 0.87561, 0.87765. The peer's 0.885 belongs to its different ray data. A late-time r on c is 0.738096 > √0.5. For B it is 0.797859 > √0.6. For this wall every fixed tested power loses to the exponential. There is no finite P cutoff analogous to N for a pure algebraic w.

### Algebraic and soft walls

For ψ = H/(1+(βH)ⁿ)^(1/n), w = (1+(βH)ⁿ)^(−1−1/n) and N = n+1. Conditional on finite nonzero radius, M ∝ v and a ∝ vᴾ, one gets R_VV ∝ v^(P−N). The corollary's one-sided lower bound for P > N alone cannot prove the other side of the threshold. The explicit two-sided power law matters, particularly at equality. A logarithmic multiplier in w can change boundedness at equality without changing the limiting log slope.

|n|A target|A fitted a, b, c|B target|B fitted a, b, c|
|---|---:|---|---:|---|
|1|2|1.96204, 1.96411, 1.96648|1.25|1.22583, 1.22729, 1.22906|
|2|1|0.98468, 0.98536, 0.98608|0.25|0.23617, 0.23688, 0.23765|
|3|0|−0.01785, −0.01709, −0.01630|−0.75|−0.76651, −0.76570, −0.76483|
|4|−1|−1.02150, −1.02060, −1.01967|−1.75|−1.77007, −1.76909, −1.76805|

At equality An3 ray b the curvature changes from 1.4178 at v = 2400 to 1.3579 at 9600. Its secant slope drifts from −0.223 at 600 toward zero. These data support a finite plateau. They cannot establish a C² extension.

For w = (1+βH)^(−σ) the **local** saturation exponent is σβH/(1+βH). With 0 < σ < 1, integration gives ψ = [(1+βH)^(1−σ)−1]/[β(1−σ)]. If L exp(I)/F₀ and r approach positive finite constants, Mᵥ ∝ M^(1−σ), hence M scales as v^(1/σ). Substitution in 8Mᵥ² w/(Lr²) gives exponent P+2/σ−3. These are conditional balances. The simulation measures both sides without prescribing the powers of M or R.

|σ|M target|A M fit a, b, c|A R target|A R fit a, b, c|B M fit b|B R target → fit b|
|---|---:|---|---:|---|---:|---|
|1/4|4|4.03314, 4.03122, 4.02754|9|9.04306, 9.04066, 9.03607|4.02055|8.25 → 8.27668|
|1/3|3|3.02730, 3.02577, 3.02289|7|7.02904, 7.02751, 7.02463|3.01679|6.25 → 6.26782|
|1/2|2|2.02388, 2.02272, 2.02060|5|5.01442, 5.01384, 5.01277|2.01468|4.25 → 4.25883|
|2/3|1.5|1.53679, 1.53578, 1.53398|4|4.01477, 4.01476, 4.01474|1.52567|3.25 → 3.26143|
|1|1 with logs|1.14750, 1.14648, 1.14473|3 with logs|3.08413, 3.08493, 3.08629|1.12965|2.25 → 2.33489|

The original finite-time tolerance of 0.25 is not a robust asymptotic test across rays. At v = 600, As1_4 ray b gives 4.38887 and 9.51281. The bias shrinks by 9600. As1 has R slopes 3.02570, 3.06196, 3.07790, 3.08395, 3.08493, still drifting upward over the five windows.

**Endpoint.** σ = 1 in this family gives ψ = ln(1+βH)/β. Thus F grows as ln M. With the same finite coefficient assumptions, Mᵥ ∼ C ln M, M ∼ C v ln v and R_VV scales as v^(P−1) ln v. A separate frozen-coefficient ODE in limits.py holds r and L exp(I)/F₀ at their final values. On As1a the instantaneous M and R slopes at ln v = 20, 80, 320 are (1.05067, 3.04550), (1.01232, 3.01201), (1.00310, 3.00308). At 320, M/(C v ln v) = 1.01122. Two tolerance runs differ by less than 9e−8 across all six rays and recorded quantities. This auxiliary calculation checks the reduced balance only. The full characteristic integration ends at 9600.

**Counterexample.** For Q = 0, m = 1, β = 1/10 and σ = 1/2, F = 20r²(√(1+1/(5r³))−1)−1. The horizon equation squares without a sign ambiguity to 40r²−80r+1 = 0, giving r = 1 ± √390/20, numerically 0.0125791170934 and 1.987420882907. F is positive at 1 and approaches −1 at both ends. Both roots are simple. #102 Theorem 3.1 only excludes this when T is nondecreasing. Here T′ changes sign. The claim in #104 that charge is necessary needs that restriction.

### Exponential tails and charge

Let z = γ/κ and c = (r₋/r∞)³, estimated from r at v = 600. On the first ray, F₀′ + κF₀ ≈ 2W₋L/r₋. For z < 1 the forced term dominates, giving μ → 1−z and normalized log rates W → −(1−z)c and R → z−(1−z)c. For z > 1 the homogeneous term dominates. With finite limiting F on a fixed ray, a scales as exp(κv), Mᵥ is integrable and R has normalized rate 2−z. These arguments require the assumed ray limits and fall outside hypothesis B. In Appendix A the z = 1 target denotes the leading rate only. Resonance gives a v factor in the first-ray particular solution. Its competition with the initial homogeneous coefficient can be very slow. The numerical data cannot settle a subleading mass law there.

|z|Measured R rate a|b|c|Interpretation|
|---:|---:|---:|---:|---|
|0.2|−0.60000054|−0.60003372|−0.60188986|Decay|
|0.35|−0.30000044|−0.30002747|−0.30154246|Decay|
|0.5|−0.00000034|−0.00002113|−0.00118661|Weak decay|
|0.5003|0.00059966|0.00057888|−0.00058590|Opposite signs|
|0.501|0.00199966|0.00197891|0.00081576|Growth|
|0.65|0.29999976|0.29998521|0.29916937|Growth|
|0.8|0.59999987|0.59999155|0.59952535|Growth|
|1|0.99999995|0.99999962|0.99999657|Growth, resonant|
|1.5|0.5|0.5|0.5|Growth despite bounded mass trend|
|2|≈0|≈0|≈0|Plateau consistent with data|
|2.5|−0.5|−0.5|−0.5|Decay|

At z = 0.5003 the three estimates for c are 1.00000067, 1.00004226 and 1.00237322. Thus the first window ends near 0.50000017, 0.50001057 and 0.50059260. The sign change across rays is much larger than grid spread. This is a ray-dependent threshold. A vanishing leading rate at either boundary alone cannot rule out slower growth. Excluding resonance, the largest absolute errors against the predicted μ and W rates are 4.89e−10 and 5.30e−10.

For fixed local mass m and H > 0, T = r/w implies d ln T/d ln r = 1 + σ(H) rH′/H = 1 − σ(H)[3−Q²/(2mr−Q²)]. This is a partial radial derivative. A varying m(r) brings an additional term. For the repaired logarithm, maximize d(r) = (6mr−4Q²)/r⁴. Since d′ = (16Q²−18mr)/r⁵, the unique maximum for nonzero Q is at 8Q²/(9m). Its exact value is (2187/1024)m⁴/Q⁶. Thus positivity everywhere requires the **strict** inequality Q⁶ > (2187/1024)βm⁴. Equality has a zero. Numerical minimization of 1−βd for (m,β) = (1,.2), (1.5,.4), (.8,.12) gives −0.01010101, zero to rounding and +0.00990099 for threshold ratios 0.99, 1 and 1.01. For (1,.2,Q=.9), r± in ascending order are 0.758359965, 1.284797267, the minimum is 0.196244856, and the fixed-r₋ local mass threshold is 1.075513135. This checks a coefficient, with no general claim of coupled Maxwell stability.

## N2. Rotation

### Theorems 3.1–3.3

Write h′ > 0 and T = r h′. In static spherical gauge ∇ₐ∇ᵦr = (f′/2)gₐᵦ, □r = f′. The extra scalar coefficient in the twist tensor is −f′/r−2ψ = rψ′. Consequently the tensor is T′gᵃᵇ. The neutral field equation yields −ψ′ = 6M/(r³T). If T is nondecreasing on [r,∞), integrate with 1/T(ρ) ≤ 1/T(r), strict on a tail because T ∼ ρ. Then ψ < 3M/(r²T) = −rψ′/2, so f′ > 0. This is an interval hypothesis. The value T′(r) at a single point is insufficient.

For 3.3, T′ = h′−3hh″/h′. Eventual nonnegativity bounds d ln h′/d ln H by 1/3, so w ≥ C H^(−1/3), impossible for finite ∫w dH. This proves negativity arbitrarily far out in H without proving it is eventually negative at every point for a general wall. For the log case T′/h′ = 1−3y, y = βH. The static minimum satisfies 2(exp y−1)=3y, with y = 0.7626885608503. The thresholds M/√β are 0.9783779346 for the double root and 1.1043102568 for y = 1/3 at the outer root. The printed 0.763 rounds the first y threshold. Taken literally, the strict inequality y₋ > 0.763 fails sufficiently close to extremality.

For the double-null metric use gᵘᵛ = −a/p and the null Hessian entries −Kw/r, −Lw/r with mixed entry fixed by the trace. Substitution into the twist tensor gives 𝒢ᵘᵛ/gᵘᵛ = (1−3y)/w and 𝒢ᵘᵘ𝒢ᵛᵛ/(𝒢ᵘᵛ)² = 4β²a²LK/[p²r⁴(3y−1)²]. On positive K rays this scales as v^(P−2) under the stated limits. The final measured powers from these fields are about 1.99 and 1.24 for A and B, versus 2 and 1. The determinant becomes positive with like-signed diagonals. The result concerns the stipulated effective tensor.

For 3.2 introduce an independent flux Q in the reduced density

    Q(∂ₜAᵣ−∂ᵣAₜ) − Q²/(2h′r⁴) − λr²T′(−Aₜ²/f + f Aᵣ²)/2.

Varying Q recovers Q = h′r⁴Fₜᵣ. Static vector variation yields Aₜ = −f Q′/(λr²T′), Aᵣ = 0 in the nondegenerate sector. Substitution gives (P Q′)′ = λ S Q with P = f/(r²T′), S = 1/(h′r⁴) and λ = (ℓ−1)(ℓ+2). On a closed subinterval where f,T′ < 0 both P,S are positive. With τ = ∫ᵣ^r₁ dρ/P, Q_ττ = λPSQ. Iterating the positive integral equation from (1,0) bounds Q below by cosh(τ√(λ min PS)). This explains the exponential growth in ℓ for a fixed inward interval. It is conditional on the twist action, with no assertion of existence of a specific fully covariant spherical log theory.

### Growth experiment

At M = 1, β = 0.5 use the exact source-script radii 1.413 → 0.753. The endpoint is about 1.94% above r₋. Do not substitute a literal 1.02r₋ if reproducing these decimals. Inward transfer of (Q,−P Q′) exponentiates a constant two-by-two generator at each midpoint. Radau integrates this first-order system directly. DOP853 integrates ln Q and j = −P Q′/Q, with inward j derivative λS−j²/P. The first approach is second order and the latter two use independent adaptive step selection. All table entries are log₁₀ growth.

|ℓ|256|512|1024|2048|4096|p|Richardson|± fine estimate|
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|5|5.215522796|5.216588954|5.216858571|5.216926174|5.216943087|1.9989|5.216948725|5.64e−6|
|10|9.965661792|9.967625956|9.968129079|9.968255664|9.968287361|1.9977|9.968297927|1.06e−5|
|20|19.295169942|19.298763548|19.299719701|19.299962956|19.300024045|1.9935|19.300044408|2.04e−5|

Estimate = |fine−previous|/3. For the adaptive runs atol = 0.001 rtol. At rtol 1e−12 the largest Radau versus DOP853 difference is 3.23e−12. Extrapolated transfer versus tight Radau differs by up to 2.48e−8.

|ℓ|Radau 1e−7|1e−10|1e−12|DOP853 1e−7|1e−10|1e−12|Quoted|
|---:|---:|---:|---:|---:|---:|---:|---:|
|5|5.216948726129|5.216948726186|5.216948726186|5.216948737928|5.216948726317|5.216948726190|5.2|
|10|9.968297931900|9.968297931580|9.968297931580|9.968297936598|9.968297931583|9.968297931580|10.0|
|20|19.300044433439|19.300044432474|19.300044432474|19.300044433893|19.300044432476|19.300044432474|19.3|

In the GR ℓ = 20 control, the largest sampled |Q| including the initial point is 1. The independent computation differentiates T analytically. It does not test the peer's entire Horndeski implementation or derive a new action.

### Theorem 3.4 and C11

Let d = √(A/B) > 0 on either open patch, so B = A/d². For the metric diag(−A,1/B), F^{rt} = −(B/A)F_rt. The electric kinetic term is positive, Zr⁴(∂ₜAᵣ−∂ᵣAₜ)²/(2d). The static t equation at Aᵣ = 0 is

    (Zr⁴ Aₜ′/d)′ = −λ d r² 𝒢^{tt} Aₜ = λ d r² 𝒢^t_t Aₜ/A.

The **mixed** component is −A𝒢^{tt}. Pulling back t_old = t + vφ produces δgₜφ = −vA, hence Aₜ = −v(A/r²)/(1−x²), x = cos θ. For S = 1/(1−x²), [(1−x²)²S′]′ = 2 = −λ(1−x²)S. This is the local λ = −2 solution away from the axis. The r equation forces 𝒢^{rt} = 0 where A ≠ 0 for this relabelling, addressing a possible cross term. Substitution yields exactly

    (√(B/A) Z r⁴ (A/r²)′)′ = −2 √(A/B) 𝒢^t_t.

For the log static model the undifferentiated bracket is 6M−4Q²/r−2T with the charge term removed for a neutral field. In Schwarzschild its derivative is −2. At two simple zeros enclosing A < 0 the bracket changes from negative to positive for finite regular positive Z/d. An interior positive derivative forces 𝒢^t_t < 0. Locally 𝒢^t_t/A > 0, giving the same comparison argument for regular λ > 0. No sign reversal is needed. The argument assumes a local angular equation extending to the singular relabelling away from the axis, invariant other fields, and the stated ℓ-independent quadratic form. It says nothing general about extra twist modes, higher derivatives, or the existence of a stationary rotating solution.

## N3. Operators

### Second vacuum and first-principles mass calculation

Use signature (−,+,+,+) with Ric = λg, λ = 3H². For the Ricci block let X = βλ. For the scalar-only block X = βR = 12βH². They are different models. With Λ = 0 the same dimensionless equation holds, −2 ln(1−X) − X/(1−X) = 0. Its derivative is (1−2X)/(1−X)². The maximum is 2 ln 2 − 1 at 1/2. The trivial root is 0. An independent 90-decimal root solve and 1 + 1/[2 LambertW₋₁(−1/(2√e))] agree to better than 1e−80 in the calculation. This is high-precision numerical agreement, with uniqueness on (1/2,1) from monotonicity.

    βλ* = 0.71533186295916153831977432323028086901349732941495
    W*  = 0.28466813704083846168022567676971913098650267058505

**Lapse variation.** For a diagonal spatial metric with directional rates hᵢ = d ln aᵢ/dt and lapse N, the mixed Ricci eigenvalues are

    R⁰₀ = [Σ(hᵢ′+hᵢ²)−(N′/N)Σhᵢ]/N²
    Rⁱᵢ = [hᵢ′+hᵢ(Σhⱼ−N′/N)]/N².

The nonzero temporal connections used here are Γ⁰₀₀ = N′/N, Γ⁰ᵢᵢ = aᵢ²hᵢ/N² and Γⁱ₀ᵢ = hᵢ with symmetry of lower indices. With common h, vary N before imposing N = 1. For L = −N Σ ln(1−βRⁱᵢ)/β over all four eigenvalues, or the single trace for scalar gravity, evaluate L_N − (∂ₜ+3h)L_{N′}. At h = H + δ the coefficients of (δ,δ′,δ″) are proportional to (1−2X,3Hβ,β) and (1−2X,9Hβ,3β) respectively. Thus βm² is 1−2X for Ricci and (1−2X)/3 for scalar. At the second roots these are −0.4306637259183231 and −0.1435545753061077. Both are unstable. For χ = −ln(1−X), the scalar potential derivative has factor 1+2χ−exp χ. Its derivative there is 2−exp χ < 0. Positivity of f′ and f″ alone does not ensure positive mass on this background.

**Tensor variation.** Insert a trace-free shear into the metric itself, aᵢ = exp(Ht + εu), exp(Ht − εu), exp(Ht), with N = 1. The volume stays exp(3Ht). Write D = ∂ₜ²+3H∂ₜ. The temporal eigenvalue becomes λ + 2ε²u′² and the spatial eigenvalues λ ± εDu, λ. Expanding the Ricci log action through ε², dividing by β and suppressing the common volume, gives

    L₂ = 2u′²/W + β(Du)²/W²,      W = 1−βλ.

The temporal second variation is essential. D is self-adjoint with this volume under compactly supported variations. The resulting Euler operator is (2β/W²) D(D−2W/β). The mass convention is D + m² at zero spatial momentum. Therefore

    m₂² = −2(1−βλ)/β
    βm₂² at the second vacuum = −0.56933627408167692336045135353943826197300534117009.

For a covariant check, expand the mixed Ricci matrix as λI + E. The equivalent quadratic density on shell, divided by β, is (R−2λ)/W + β Tr(E²)/(2W²) up to cubic terms. The vacuum relation fixes the constant. On de Sitter transverse traceless modes δE = −(□−2λ/3)h/2, by commuting the two covariant derivatives of the divergence in δRic. The resulting operator has factors (□−2λ/3) and (□−2λ/3+2W/β). This distinguishes the background curvature shift from the mass. The machine calculation covers the homogeneous polarization and lapse sector. The covariant interpretation uses maximal symmetry and does not compute a nonlinear endpoint.

For the flat weighted check, double-sum Riemann acts by twice the sectional values. In homogeneous log-scale perturbations the linear spatial rates have amplitudes (1,−1,0) or (1,1,1). After the volume term is integrated by parts, the quadratic coefficients for first and second time derivatives squared are (2A, β(w₁+4w₂)) and (−6A, 6β(3w₀+w₁+w₂)), A = Σwᵢ. This gives m₂² = −2A/[β(w₁+4w₂)] and m₀² = A/[β(3w₀+w₁+w₂)] for nondegenerate denominators. The scalar-only case has no extra tensor pole.

### Palatini, including m ≠ 0

Take the supplied matter definition, resolved into real components φᵢ. Keep symmetric Ricci, torsion-free independent Γ and the positive real branch. Put a = 1 + αm²Σφᵢ² and G = ag + αΣdφᵢ⊗dφᵢ − βRic(Γ), Y = Gg⁻¹. Varying the **covariant** metric at fixed Γ and fields in √−g[−ln det Y−2βΛ] gives

    a G⁻¹ = [1 − (ln det Y)/2 − βΛ] g⁻¹.

This follows from δG = a δg and the determinant derivative. The connection variation, contracted to remove the trace term, gives ∇Γ(√−g G⁻¹) = 0. In four dimensions the metric q = G/√det Y satisfies √−q q⁻¹ = √−g G⁻¹. The matrix algebra is general. operators.py also checks a nondiagonal rational Lorentz example in all ten symmetric directions.

For a > 0 the metric equation forces Y = W I and

    a = W(1−2 ln W−βΛ),        q = g/W.

When m = 0, a = 1, W is constant on a connected smooth branch. Thus Γ = LC(g), Ric(g) = (α/β)Σdφᵢ⊗dφᵢ + (1−W)g/β and □g φᵢ = 0. This is the claimed massless GR reduction, allowing multiple discrete choices of cosmological constant.

When m ≠ 0, isotropy survives. In general W depends on the density. The equations in q variables are

    Ric(q) = (α/β)Σdφᵢ⊗dφᵢ + V q,      V = (a−W)W/β
    □q φᵢ − 4m²W φᵢ = 0.

Indeed √−g = W²√−q, G⁻¹ = q⁻¹/W² and Tr(G⁻¹g) = 4/W. The factor 4 follows from the supplied trace convention. On a regular branch dV/da = 2W/β, so (β/α)∂V/∂φᵢ = 4m²Wφᵢ. The reduced description is Einstein gravity with a modified scalar potential in q, with density-dependent metric coupling in g. The fold da/dW = −1−2 ln W−βΛ = 0 occurs at W = exp[−(1+βΛ)/2]. The maximum allowed a on this positive branch is twice that W. For Λ = 0, α > 0 this imposes αm²Σφᵢ² ≤ 2/√e−1. One cannot assume a global single-valued inverse across the fold. This derivation does not cover a nonsymmetric Ricci theory with unconstrained torsion.

### Curvature block and Lorentzian domain

Christoffel contractions on the general local diagonal base −U(t,x)²dt²+B(t,x)²dx² with radius R(t,x) give R^{θφ}_{θφ} = (1+Rₜ²/U²−Rₓ²/B²)/R² and zero mixing with the other five pairs. Static sectional eigenvalues are −f″/2, −f′/(2r) fourfold, (1−f)/r². In pair-sum convention the repaired gaps are exp(−y) times 1+9y²/2, 1+3y/2 and 1 respectively. All are positive for finite y ≥ 0. The largest gap is 2.57950744242052 at y = 1+√7/3. Schwarzschild first hits the wall at r³ = 2βM. A double-sum action rescales the eigenvalues by two. Keep that convention explicit when transferring a domain statement.

For Kerr take the supplied spectrum as input and set z = r−ia cos θ. Factoring z³−ρ³ with ρ³ = 2βM leaves only z = ρ at r > 0. The local derivative 3/ρ is nonzero, giving winding of magnitude one for an oriented linking loop. For the other pair 1+βM/z³, put d = (βM)^(1/3). The two positive-real-part roots are d(1±i√3)/2. Additional zeros thus occur at r = d/2 if |a| ≥ √3 d/2, on the axis at equality. For the first factor the principal cut includes the equatorial segment 0 < r ≤ ρ. For the other factor it includes |a cos θ| = √3 r with 2r ≤ d. Conjugate log sums extend continuously through the nonzero portion of a cut via ln of the modulus squared. They diverge at the zeros. This does not define the principal matrix log on the cut itself.

For §5, Y a plane rotation is self-adjoint in diag(−1,1), has det 1 and gives 2 cos t−2. This path stays in [−4,0]. To prove actual unboundedness below, take the block [[−W,1],[−1,−W]] for W > 0 and identity spectators. Its eigenvalues −W±i avoid the cut, it is Lorentz-self-adjoint, and the functional is −2W−2−ln(1+W²) → −∞.

### Join refinement, kernels and sharpness

Use uniform lifting within cells, natural logarithms and the full ℓ¹ distance. Let C = πΦ and Π be block averaging. Each input state i has an output-block probability vector Cᵢ. Inside each original block group equal vectors. Let J average on the resulting cells. In deterministic dynamics this is exactly P ∨ Φ⁻¹P. The matrix C is constant on each such cell, so CJ = C and ΠJ = Π. With Φ_macro induced by the lift, the residual is

    Rμ = C(μ−Πμ) = C(Jμ−Πμ).

Subtracting the two KL sums and grouping by refined cells proves D(μ‖Πμ) = D(μ‖Jμ) + D(Jμ‖Πμ), with zero-mass cells omitted. By Pinsker followed by data processing, an even tighter observable bound is

    ‖Rμ‖₁² / 2 ≤ D(Cμ ‖ CΠμ) ≤ D(Jμ ‖ Πμ) ≤ D(μ ‖ Πμ).

For kernels, grouping states by possible destinations alone fails. With blocks {0,1},{2}, let states 0 and 1 send probabilities (3/4,1/4) and (1/4,3/4) respectively to 0 and 2, and 2 absorb. From δ₀ the true defect has norm 1. A support-only refinement gives zero divergence. Equal probability profiles distinguish these two states. The exact identity here is one step. Predicting an iterated coarse Markov closure requires accounting for intermediate projections.

**Experiments.** Seed 104102, 300 trials per ensemble, 2,100 total. k is uniform from 2 to 6, base width 3 to 8. Random labels ensure each block occurs. Structured cells are consecutive, with a k by k grid for transposition. The laws use random positive integer weights, with 10% point masses and 10% sparse support. A random kernel has 12 equiprobable destination draws per row, allowing repetitions. The structured kernel holds with probability 3/4 and advances one state otherwise. Fractions verify the projection and residual identities exactly. Floating KL sums check the inequalities, and the largest absolute chain-rule residual is 3.34e−16 or less. All full denominators are positive. A zero refined divergence is omitted from the sharpness ratio.

|Ensemble|Mean refined/full|10th percentile|Median|90th percentile|Largest defect / √(2D_ref)|
|---|---:|---:|---:|---:|---:|
|Random partition and permutation|0.441734|0.10053|0.43015|0.75718|0.975356|
|Random partition and map|0.435035|0.12260|0.42598|0.75783|0.955270|
|Cyclic shift|0.270209|0.07627|0.20792|0.58791|0.942971|
|Block-lumpable|0|0|0|0|undefined|
|Grid transpose|1|1|1|1|0.999107|
|Random partition and kernel|0.890450|0.59887|1|1|0.410866|
|Structured kernel|0.260057|0.06672|0.19307|0.55255|0.231381|

The mean 0.45 is plausible for one sampling law. Both extremes occur identically over structured ensembles. In coarse.json each trial stores the ratio, sharpness, absolute chain residual and observable, refined, full divergences in that order.

**Sharpness proof.** In blocks {0,1},{2,3}, swap 1 and 2. Let μ = (1/2+δ,1/2−δ,0,0). Then Jμ = μ, the output-block defect has norm 2δ and D_ref = (1/2+δ)ln(1+2δ)+(1/2−δ)ln(1−2δ) = 2δ² + 4δ⁴/3 + O(δ⁶). The ratio tends to 1 from below, with gap δ²/3 + O(δ⁴). At δ = 1e−4 it is 0.99999999666666663. At δ = 1e−25 the 100-decimal calculation gives a gap 3.3333333333333333e−51. The ratio field rounds to 1 at 48 displayed digits in that last receipt. The separate gap field preserves the difference.

## Suggested changes for #103 Commit #5

1. State the common asymptotic mass slope and its leading finite-time correction. Keep r∞ and its ray dependence explicit in the logarithmic decay rate. Separate the algebraic P = N boundary from smoothness claims.
2. Restrict the charge-necessity sentence to the monotone-T regime. Include the neutral quadratic counterexample and distinguish exponential coupling from the soft σ = 1 endpoint. Keep exponential-tail tests outside hypothesis B.
3. Write the mixed-index equation with −A𝒢^{tt}, keep the r equation and the local λ = −2 argument. Give the precise growth interval and explicitly label the Riemann pair convention. Use the implicit extremality root in strict inequalities.
4. Promote the second-vacuum spin-2 calculation with its mass convention. Add the sign of the scalar mass on the high branch, the massive Palatini potential and its fold. Qualify the positive-f″ claim. Distinguish a bounded negative rotation example from an unbounded Lorentz path.
5. State the profile-based Markov refinement, observable KL bound and binary sharpness family. Report the sampling law with any mean ratio.

These are recommendations only. The scoped audit does not test the peer's full covariant action engine, particle dipole calculations, a quantum extension, a multi-step closure theorem or empirical ML transfer.

## Verification receipts

All seven Python verifiers passed three modes each using [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 with CUDA_VISIBLE_DEVICES empty, PYTHONDONTWRITEBYTECODE=1, single-thread BLAS and OMP. Modes were `-I -B`, `-I -O -B`, `-I -B -W error`. All 21 completed runs had empty stderr, identical stdout within each triple and identical JSON digests within each triple. The numerical C kernel is compiled locally by horizon.py in a temporary subdirectory with gcc, warnings treated as errors. It is covered by each horizon run. There are zero Python Assert nodes and no __pycache__ directories. No peer implementation is needed to reproduce the experiments.

Run `bash gates.sh horizon refine twist operators coarse limits tables` in this directory. gates.sh is the shell driver. The plain, opt and strict streams and per-mode JSON checksums are in receipts/. R4.json records hashes, flags, source scans and environment. The report includes the generated grid.md verbatim below. SHA256SUMS covers the report, grid, all source files, JSON and gate receipts. Verification with `sha256sum -c SHA256SUMS` passed for every entry. The changing pre-existing session log and the checksum verification transcript are excluded. Superseded development outputs in preliminary/ are outside the verification set.

|Verifier|R4|SHA-256 of stdout in all three modes|
|---|---|---|
|horizon|3/3|5a8c1056bea3bc1dda02e40c29d92bb65b32b77f58472376ad1e0fb59f7806a0|
|refine|3/3|046a0dd4d9eed300e9eae17f38f3341e42853b40c61ba228b80b08114397107f|
|twist|3/3|378bbe47ea4eb7e8f94d7fff47b7da22dd71577893a369f342ba900a16b70c3e|
|operators|3/3|dd28df27e36d40970716f0be94b8307ca7016b5de212d9a14aea804481182197|
|coarse|3/3|5fa46f5766d06301883113674aeabf42fcb7cf0479d0dd8cc6ab400139533175|
|limits|3/3|d7ae431a3ae658912e8161b1176974ecf6154d59bfd7d7bac42e20928e40adac|
|tables|3/3|a0a3a22c84f4f550845a0ff59a4fa1aa626470664fe76e17805afc353a0c434b|

## Appendix A. Complete grid ledger

The quantity μ denotes Mᵥ divided by the power-tail limit. W and R for log and exponential cases are secant rates of ln w and ln R_VV in units of κ. Other M and R entries are logarithmic exponents. All rates use the last interval. Columns 20, 40 and 80 give values at dx = 0.05, 0.025 and 0.0125. The first triple uses RK4, the second DOP853. Orders below the difference floor or with a reversal are marked ·. X₄ is the formal fourth-order extrapolation of DOP853 in space. Higher uses the alternate quadrature. Δ is the fine DOP853 value minus target. Spread is the empirical error estimate defined in N1.

|Case|Ray|Qty|RK20|RK40|RK80|p RK|D20|D40|D80|p D|X₄|Higher|Spread|Target|Δ|
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|Alog|a|mu|0.999533686174|0.999533780637|0.999533779893|·|0.999533687695|0.999533780669|0.999533779732|·|0.99953377967|0.999533779647|9.36818511654e-10|1|-0.00046622026778|
|Alog|a|W|-0.999480397829|-0.99948049506|-0.999480494334|·|-0.999480400041|-0.999480495207|-0.999480494341|·|-0.999480494283|-0.999480494282|8.65854055121e-10|-1.00000067205|0.000520177711077|
|Alog|a|R|-0.998960152461|-0.998960249692|-0.998960248966|·|-0.998960154672|-0.998960249842|-0.998960248949|·|-0.998960248889|-0.998960248885|8.93402352098e-10|-1.00000067205|0.00104042310297|
|Alog|b|mu|0.999533825678|0.999533782686|0.99953378002|4.01|0.999533830849|0.999533782965|0.999533779876|3.95|0.99953377967|0.999533779648|3.08892278422e-09|1|-0.000466220123962|
|Alog|b|W|-0.999522110117|-0.999522066771|-0.999522064082|4.01|-0.999522115963|-0.999522067163|-0.999522064105|4.00|-0.999522063901|-0.9995220639|3.05754188634e-09|-1.00004226331|0.000520199202087|
|Alog|b|R|-0.999001864748|-0.999001821402|-0.999001818714|4.01|-0.999001870594|-0.999001821798|-0.999001818713|3.98|-0.999001818507|-0.999001818504|3.08509073843e-09|-1.00004226331|0.00104044459399|
|Alog|c|mu|0.999533899631|0.999533787308|0.999533780309|4.00|0.999533907475|0.999533787764|0.999533780176|3.98|0.99953377967|0.999533779648|7.58804852286e-09|1|-0.000466219823848|
|Alog|c|W|-1.00185191131|-1.00185180303|-1.00185179629|4.01|-1.00185191971|-1.00185180359|-1.00185179632|4.00|-1.00185179583|-1.00185179583|7.2725347966e-09|-1.00237320772|0.000521411405476|
|Alog|c|R|-1.00133166594|-1.00133155766|-1.00133155092|4.01|-1.00133167434|-1.00133155823|-1.00133155093|3.99|-1.00133155044|-1.00133155044|7.30008431482e-09|-1.00237320772|0.00104165679738|
|An1|a|M|1.0215854164|1.02158543116|1.02158543103|·|1.0215854164|1.02158543117|1.02158543104|·|1.02158543103|·|1.3117817943e-10|1|0.0215854310356|
|An1|a|R|1.96203934868|1.96203931918|1.96203931945|·|1.96203934877|1.96203931924|1.96203931643|3.39|1.96203931624|·|3.02526736995e-09|2|-0.0379606835705|
|An1|b|M|1.02055029369|1.02055029267|1.0205502926|3.90|1.02055029369|1.02055029267|1.02055029261|4.02|1.02055029261|·|6.23070484096e-11|1|0.0205502926105|
|An1|b|R|1.96410658052|1.96410658256|1.96410658269|3.89|1.96410658061|1.96410658262|1.96410657967|·|1.96410657947|·|3.02533087471e-09|2|-0.0358934203328|
|An1|c|M|1.01935877477|1.01935877466|1.01935877465|3.23|1.01935877477|1.01935877467|1.01935877466|4.23|1.01935877466|·|9.02722341323e-12|1|0.0193587746627|
|An1|c|R|1.96648451918|1.96648451939|1.96648451941|3.20|1.96648451927|1.96648451945|1.96648451639|·|1.96648451618|·|3.06239544834e-09|2|-0.0335154836121|
|An2|a|M|1.00539316233|1.00539315956|1.00539315955|7.81|1.00539316182|1.00539315955|1.00539315955|11.29|1.00539315955|1.00539315955|1.60476076871e-11|1|0.00539315954849|
|An2|a|R|0.984678415164|0.98467842338|0.984678423412|8.04|0.984678523254|0.984678165246|0.984678521651|·|0.984678545411|0.984678487267|3.56405202129e-07|1|-0.0153214783492|
|An2|b|M|1.00516582568|1.00516582565|1.00516582564|2.91|1.0051658254|1.00516582565|1.00516582564|·|1.00516582564|1.00516582564|7.90545406915e-12|1|0.00516582563823|
|An2|b|R|0.985360424982|0.985360425007|0.985360425017|1.34|0.985360532401|0.985360166828|0.985360523253|·|0.985360547015|0.98536048887|3.56424769365e-07|1|-0.0146394767467|
|An2|c|M|1.00492480745|1.00492480782|1.00492480784|4.13|1.00492480735|1.00492480783|1.00492480784|6.00|1.00492480784|1.00492480784|1.92030835677e-11|1|0.00492480783959|
|An2|c|R|0.986083479504|0.986083478298|0.986083478229|4.12|0.986083586359|0.986083220083|0.986083576463|·|0.986083600222|0.986083542077|3.56380014832e-07|1|-0.0139164235371|
|An3|a|M|1.00464070282|1.00464068769|1.00464068775|·|1.00464070176|1.00464068761|1.00464068776|·|1.00464068777|1.00464068777|1.43161704713e-10|1|0.00464068775608|
|An3|a|R|-0.0178487190994|-0.0178486587174|-0.017848658948|·|-0.0178485749831|-0.0178484775846|-0.0178488200354|·|-0.0178488428655|-0.0178488528004|3.42450833354e-07|0|-0.0178488200354|
|An3|b|M|1.00445199292|1.00445199355|1.00445199359|4.11|1.00445199224|1.0044519935|1.00445199359|3.71|1.0044519936|1.0044519936|9.58029211517e-11|1|0.00445199359418|
|An3|b|R|-0.0170938794864|-0.0170938821573|-0.0170938822941|4.29|-0.0170937369165|-0.0170937011264|-0.0170940433878|·|-0.0170940662053|-0.0170940761404|3.42261402886e-07|0|-0.0170940433878|
|An3|c|M|1.00425467837|1.00425468101|1.00425468118|3.99|1.0042546781|1.00425468099|1.00425468119|3.85|1.0042546812|1.0042546812|2.00375493975e-10|1|0.00425468118832|
|An3|c|R|-0.0163046213118|-0.0163046320108|-0.0163046326629|4.04|-0.0163044803396|-0.0163044510848|-0.0163047937645|·|-0.0163048166098|-0.016304826545|3.42679684719e-07|0|-0.0163047937645|
|An4|a|M|1.00443535884|1.00443531164|1.00443531196|·|1.00443535748|1.00443531155|1.00443531197|·|1.00443531199|1.00443531199|4.19825063602e-10|1|0.00443531196533|
|An4|a|R|-1.02149895604|-1.02149872016|-1.02149872179|·|-1.02149894075|-1.02149869484|-1.02149891256|·|-1.02149892707|-1.02149886953|2.17714739126e-07|-1|-0.021498912557|
|An4|b|M|1.00425617132|1.00425617444|1.00425617463|4.02|1.00425617043|1.00425617438|1.00425617463|3.94|1.00425617465|1.00425617465|2.57813992377e-10|1|0.00425617463373|
|An4|b|R|-1.02060301843|-1.02060303416|-1.02060303513|4.02|-1.02060300552|-1.02060300899|-1.0206032259|-5.96|-1.02060324036|-1.02060318282|2.16904668227e-07|-1|-0.0206032258989|
|An4|c|M|1.00406864939|1.00406865815|1.0040686587|3.97|1.00406864913|1.00406865813|1.00406865871|3.95|1.00406865875|1.00406865875|5.83986192737e-10|1|0.0040686587105|
|An4|c|R|-1.01966540877|-1.0196654527|-1.0196654555|3.97|-1.01966539898|-1.01966542775|-1.01966564628|-2.93|-1.01966566085|-1.01966560331|2.18535668006e-07|-1|-0.0196656462828|
|As1_4|a|M|4.033139037|4.03313907197|4.03313907166|·|4.0331390369|4.03313907196|4.03313907165|·|4.03313907163|·|3.22005533349e-10|4|0.0331390716496|
|As1_4|a|R|9.04306246155|9.0430625053|9.04306250485|·|9.04306246247|9.04306250698|9.04306249955|·|9.04306249906|·|7.42552153099e-09|9|0.0430624995524|
|As1_4|b|M|4.03121649015|4.03121648951|4.03121648949|4.75|4.03121649013|4.03121648951|4.03121648947|4.18|4.03121648947|·|3.82902598517e-11|4|0.0312164894749|
|As1_4|b|R|9.04065927798|9.04065927722|9.04065927713|3.08|9.040659279|9.04065927891|9.04065927183|-6.34|9.04065927136|·|7.07811942391e-09|9|0.0406592718309|
|As1_4|c|M|4.02754107927|4.02754107914|4.02754107915|·|4.02754107926|4.02754107914|4.02754107914|4.92|4.02754107914|·|1.43813849718e-11|4|0.0275410791363|
|As1_4|c|R|9.03606501438|9.03606501425|9.0360650142|1.34|9.03606501541|9.03606501594|9.0360650089|·|9.03606500843|·|7.04003610963e-09|9|0.0360650089025|
|As1_3|a|M|3.02729954929|3.02729957725|3.02729957701|·|3.02729954923|3.02729957725|3.027299577|·|3.02729957698|·|2.58646437601e-10|3|0.0272995769958|
|As1_3|a|R|7.02903991855|7.02903994655|7.02903994626|·|7.0290399187|7.02903994472|7.02903995032|2.22|7.02903995069|·|5.6023852224e-09|7|0.0290399503199|
|As1_3|b|M|3.02577026099|3.02577026046|3.02577026044|4.70|3.02577026098|3.02577026046|3.02577026042|3.95|3.02577026042|·|3.50999229681e-11|3|0.0257702604245|
|As1_3|b|R|7.02751062906|7.02751062857|7.0275106285|2.76|7.02751062926|7.02751062673|7.02751063256|·|7.02751063295|·|5.82286219242e-09|7|0.0275106325574|
|As1_3|c|M|3.02288535604|3.02288535596|3.02288535597|·|3.02288535603|3.02288535596|3.02288535595|3.52|3.02288535595|·|1.52597934289e-11|3|0.0228853559521|
|As1_3|c|R|7.02462572187|7.02462572183|7.02462572179|0.00|7.02462572208|7.02462572|7.02462572585|·|7.02462572624|·|5.84938586456e-09|7|0.0246257258466|
|As1_2|a|M|2.02388017147|2.02388019283|2.02388019264|·|2.02388017144|2.02388019282|2.02388019263|·|2.02388019262|·|1.92595717152e-10|2|0.0238801926329|
|As1_2|a|R|5.01441560652|5.01441561724|5.01441561712|·|5.01441560745|5.01441561387|5.01441560918|·|5.01441560887|·|8.05647903945e-09|5|0.0144156091824|
|As1_2|b|M|2.02272453518|2.02272453473|2.02272453471|4.63|2.02272453517|2.02272453473|2.02272453471|4.11|2.0227245347|·|2.55515608671e-11|2|0.0227245347058|
|As1_2|b|R|5.01383720973|5.01383720955|5.01383720951|2.21|5.01383721069|5.01383720618|5.01383720158|-0.03|5.01383720127|·|7.9725417379e-09|5|0.0138372015752|
|As1_2|c|M|2.02060055464|2.02060055462|2.02060055463|·|2.02060055464|2.02060055462|2.02060055462|·|2.02060055462|·|7.53219708827e-12|2|0.0206005546204|
|As1_2|c|R|5.01277415849|5.01277415852|5.01277415849|·|5.01277415945|5.01277415516|5.01277415056|-0.10|5.01277415025|·|7.95945531706e-09|5|0.0127741505603|
|As2_3|a|M|1.53678784336|1.53678786213|1.53678786197|·|1.53678784335|1.53678786213|1.53678786196|·|1.53678786195|·|1.70554903534e-10|1.5|0.0367878619575|
|As2_3|a|R|4.01477335331|4.01477335359|4.01477335357|·|4.0147733534|4.01477334982|4.01477335514|·|4.01477335549|·|5.32010169252e-09|4|0.0147733551383|
|As2_3|b|M|1.53578322549|1.53578322506|1.53578322505|4.54|1.53578322549|1.53578322506|1.53578322504|3.97|1.53578322503|·|2.70816702397e-11|1.5|0.0357832250368|
|As2_3|b|R|4.01476097479|4.01476097481|4.0147609748|·|4.01476097487|4.01476097105|4.01476097637|·|4.01476097672|·|5.32210808757e-09|4|0.0147609763672|
|As2_3|c|M|1.5339826936|1.53398269362|1.53398269363|1.22|1.53398269361|1.53398269362|1.53398269362|·|1.53398269362|·|8.22963919234e-12|1.5|0.0339826936236|
|As2_3|c|R|4.01473881273|4.01473881276|4.01473881275|·|4.01473881281|4.01473880899|4.01473881431|·|4.01473881467|·|5.32249000429e-09|4|0.0147388143139|
|As1|a|M|1.14749994636|1.14749996592|1.14749996575|·|1.14749994635|1.14749996592|1.14749996575|·|1.14749996574|·|1.77044601202e-10|1|0.147499965747|
|As1|a|R|3.08412970427|3.08412968911|3.08412968925|·|3.08412970296|3.08412969016|3.08412969091|·|3.08412969096|·|1.80027415198e-09|3|0.0841296909058|
|As1|b|M|1.14647634868|1.14647634815|1.14647634813|4.36|1.14647634868|1.14647634815|1.14647634812|4.03|1.14647634812|·|3.27267102307e-11|1|0.146476348119|
|As1|b|R|3.08492671187|3.08492671232|3.08492671235|3.68|3.08492671056|3.08492671337|3.08492671401|2.14|3.08492671405|·|1.68857106075e-09|3|0.0849267140078|
|As1|c|M|1.1447265272|1.14472652728|1.14472652729|2.85|1.1447265272|1.14472652728|1.14472652729|3.98|1.14472652729|·|7.03259672719e-12|1|0.144726527286|
|As1|c|R|3.08628894409|3.08628894406|3.08628894407|·|3.08628894278|3.08628894511|3.08628894572|1.94|3.08628894576|·|1.65876601343e-09|3|0.0862889457221|
|Blog|a|mu|0.999631166396|0.999631289622|0.999631288718|·|0.999631169172|0.99963128978|0.99963128855|·|0.999631288468|0.999631288476|1.2303128516e-09|1|-0.000368711450418|
|Blog|a|W|-0.999589300342|-0.999589429744|-0.999589428805|·|-0.999589303611|-0.999589429956|-0.999589428807|·|-0.99958942873|-0.999589428731|1.14954190611e-09|-1.00000081216|0.000411383358026|
|Blog|a|R|-0.999177864957|-0.999177994359|-0.99917799342|·|-0.999177868227|-0.999177994573|-0.999177993398|·|-0.99917799332|-0.999177993322|1.17486853579e-09|-1.00000081216|0.000822818766825|
|Blog|b|mu|0.999631340885|0.999631291874|0.999631288857|4.02|0.999631351792|0.999631292572|0.999631288725|3.94|0.999631288468|0.999631288477|3.84773990447e-09|1|-0.000368711275249|
|Blog|b|W|-0.999639358184|-0.999639306731|-0.999639303562|4.02|-0.999639369578|-0.999639307483|-0.999639303599|4.00|-0.99963930334|-0.999639303341|3.88379495231e-09|-1.00005070731|0.000411403708982|
|Blog|b|R|-0.999227922799|-0.999227871346|-0.999227868177|4.02|-0.999227934194|-0.999227872099|-0.99922786819|3.99|-0.99922786793|-0.999227867932|3.9091211379e-09|-1.00005070731|0.000822839117781|
|Blog|c|mu|0.999631445554|0.999631298449|0.999631289269|4.00|0.999631462157|0.999631299506|0.999631289158|3.97|0.999631288468|0.999631288476|1.0347888435e-08|1|-0.000368710842038|
|Blog|c|W|-1.00229055666|-1.00229041249|-1.00229040349|4.00|-1.00229057372|-1.0022904136|-1.00229040355|3.99|-1.00229040288|-1.00229040288|1.00442629769e-08|-1.0027028979|0.000412494351328|
|Blog|c|R|-1.00187912127|-1.0018789771|-1.00187896811|4.00|-1.00187913834|-1.00187897821|-1.00187896814|3.99|-1.00187896747|-1.00187896747|1.00695896066e-08|-1.0027028979|0.000823929760126|
|Bn1|a|M|1.01364368089|1.01364369323|1.01364369312|·|1.01364368088|1.01364369323|1.01364369312|·|1.01364369311|·|1.11274767178e-10|1|0.0136436931203|
|Bn1|a|R|1.22583474412|1.22583471942|1.22583471965|·|1.22583474268|1.2258347182|1.22583471992|·|1.22583472003|·|1.72087499806e-09|1.25|-0.0241652800828|
|Bn1|b|M|1.0129159862|1.01291598543|1.01291598538|4.01|1.0129159862|1.01291598543|1.01291598538|4.00|1.01291598538|·|4.83271200835e-11|1|0.012915985381|
|Bn1|b|R|1.22728870858|1.22728871013|1.22728871022|4.02|1.22728870713|1.2272887089|1.22728871049|0.15|1.2272887106|·|1.5962358102e-09|1.25|-0.0227112895052|
|Bn1|c|M|1.01202672687|1.01202672699|1.012026727|4.00|1.01202672687|1.01202672699|1.012026727|4.06|1.012026727|·|7.5606187977e-12|1|0.0120267270008|
|Bn1|c|R|1.2290642691|1.22906426885|1.22906426884|3.92|1.22906426765|1.22906426763|1.22906426911|·|1.22906426921|·|1.48483536577e-09|1.25|-0.0209357308897|
|Bn2|a|M|1.00485326518|1.00485326445|1.00485326443|5.00|1.00485326476|1.00485326443|1.00485326445|·|1.00485326445|1.00485326445|1.58364432679e-11|1|0.0048532644475|
|Bn2|a|R|0.236166006523|0.236166008652|0.236166008721|4.95|0.236166009025|0.236165899978|0.236165727889|-0.66|0.236165716417|0.236165725908|2.80831323529e-07|0.25|-0.0138342721106|
|Bn2|b|M|1.00461589827|1.00461589813|1.00461589812|3.92|1.00461589804|1.00461589812|1.00461589814|2.38|1.00461589814|1.00461589814|1.66291425074e-11|1|0.00461589813696|
|Bn2|b|R|0.236878107119|0.236878107481|0.23687810751|3.69|0.236878109037|0.236877998769|0.236877826676|-0.64|0.236877815203|0.236877824694|2.80833640037e-07|0.25|-0.0131221733241|
|Bn2|c|M|1.00435773724|1.00435773745|1.00435773746|3.99|1.00435773718|1.00435773745|1.00435773748|3.31|1.00435773748|1.00435773748|2.98703284329e-11|1|0.00435773747551|
|Bn2|c|R|0.237652589994|0.237652589331|0.237652589294|4.14|0.237652591427|0.237652480587|0.237652308458|-0.64|0.237652296983|0.237652306475|2.80873172415e-07|0.25|-0.0123476915418|
|Bn3|a|M|1.00428391327|1.00428390132|1.00428390137|·|1.00428391243|1.00428390126|1.00428390136|·|1.00428390137|1.00428390137|9.84263781589e-11|1|0.00428390136082|
|Bn3|a|R|-0.766512360106|-0.766512312387|-0.7665123126|·|-0.766512401331|-0.766512290555|-0.766512269382|2.39|-0.766512267971|-0.766512271691|4.32180525811e-08|-0.75|-0.0165122693821|
|Bn3|b|M|1.00408066017|1.0040806607|1.00408066073|4.05|1.00408065965|1.00408066066|1.00408066072|4.02|1.00408066073|1.00408066073|6.25157703382e-11|1|0.00408066072232|
|Bn3|b|R|-0.765699347717|-0.765699349894|-0.765699350041|3.89|-0.765699390195|-0.765699328144|-0.765699306828|1.54|-0.765699305407|-0.765699309127|4.32126672223e-08|-0.75|-0.0156993068281|
|Bn3|c|M|1.00386371543|1.00386371769|1.00386371783|3.98|1.00386371526|1.00386371768|1.00386371783|3.99|1.00386371784|1.00386371784|1.52587054103e-10|1|0.00386371783125|
|Bn3|c|R|-0.764831568756|-0.764831577869|-0.764831578465|3.93|-0.76483161264|-0.764831556213|-0.764831535257|1.43|-0.76483153386|-0.76483153758|4.32082372104e-08|-0.75|-0.014831535257|
|Bn4|a|M|1.00413308838|1.00413304466|1.00413304498|·|1.0041330873|1.00413304459|1.00413304499|·|1.00413304501|1.00413304501|3.99255517536e-10|1|0.00413304498703|
|Bn4|a|R|-1.7700669644|-1.77006674592|-1.7700667475|·|-1.77006695548|-1.77006664154|-1.77006700277|·|-1.77006702685|-1.77006700078|3.61223204903e-07|-1.75|-0.0200670027652|
|Bn4|b|M|1.00393775278|1.00393775576|1.00393775595|3.98|1.00393775208|1.00393775571|1.00393775596|3.88|1.00393775597|1.00393775597|2.46618947486e-10|1|0.003937755957|
|Bn4|b|R|-1.76909028638|-1.7690903014|-1.76909030235|3.99|-1.76909027941|-1.76909019715|-1.76909055762|·|-1.76909058165|-1.76909055558|3.60460165494e-07|-1.75|-0.0190905576151|
|Bn4|c|M|1.00372864939|1.00372865708|1.00372865758|3.96|1.0037286493|1.00372865707|1.00372865759|3.91|1.00372865762|1.00372865762|5.15674836166e-10|1|0.00372865758656|
|Bn4|c|R|-1.76804476945|-1.76804480801|-1.76804481047|3.97|-1.76804476549|-1.76804470395|-1.76804506576|·|-1.76804508988|-1.76804506382|3.61805594595e-07|-1.75|-0.0180450657593|
|Bs1_4|a|M|4.02210336975|4.02210339704|4.02210339678|·|4.02210336962|4.02210339703|4.02210339677|·|4.02210339676|·|2.62396326889e-10|4|0.0221033967745|
|Bs1_4|a|R|8.27861707852|8.2786171126|8.27861711227|·|8.27861708068|8.2786171069|8.27861712775|0.33|8.27861712914|·|2.08480503971e-08|8.25|0.0286171277476|
|Bs1_4|b|M|4.02055087081|4.02055087129|4.02055087132|4.02|4.02055087081|4.02055087129|4.02055087131|4.42|4.02055087132|·|2.45083953132e-11|4|0.0205508713142|
|Bs1_4|b|R|8.27667645485|8.27667645541|8.27667645545|3.96|8.27667645718|8.27667644973|8.27667647092|·|8.27667647234|·|2.11954507279e-08|8.25|0.0266764709225|
|Bs1_4|c|M|4.01620621538|4.01620621527|4.01620621526|3.83|4.01620621539|4.01620621527|4.01620621525|3.00|4.01620621525|·|1.49924517245e-11|4|0.0162062152526|
|Bs1_4|c|R|8.27124563558|8.2712456354|8.27124563539|3.55|8.27124563791|8.27124562972|8.27124565086|·|8.27124565227|·|2.11485797763e-08|8.25|0.0212456508648|
|Bs1_3|a|M|3.01800221938|3.01800224105|3.01800224085|·|3.0180022193|3.01800224105|3.01800224085|·|3.01800224083|·|2.03029149048e-10|3|0.0180022408468|
|Bs1_3|a|R|6.26903631843|6.26903634007|6.26903633987|·|6.26903631519|6.2690363345|6.26903634178|1.41|6.26903634226|·|7.28149807117e-09|6.25|0.019036341779|
|Bs1_3|b|M|3.01678811124|3.01678811161|3.01678811163|4.01|3.01678811125|3.01678811161|3.01678811163|4.15|3.01678811163|·|2.17217355214e-11|3|0.0167881116271|
|Bs1_3|b|R|6.26782220979|6.26782221013|6.26782221015|4.07|6.26782220664|6.26782220456|6.26782221206|·|6.26782221256|·|7.50130624283e-09|6.25|0.0178222120575|
|Bs1_3|c|M|3.01344367144|3.01344367132|3.01344367131|3.95|3.01344367145|3.01344367132|3.01344367131|3.64|3.01344367131|·|1.00150998605e-11|3|0.0134436713114|
|Bs1_3|c|R|6.26447776862|6.26447776847|6.26447776846|3.87|6.26447776547|6.26447776291|6.26447777038|·|6.26447777088|·|7.47076978058e-09|6.25|0.0144777703775|
|Bs1_2|a|M|2.01556057203|2.01556058828|2.01556058813|·|2.015560572|2.01556058828|2.01556058813|·|2.01556058812|·|1.48507428577e-10|2|0.0155605881345|
|Bs1_2|a|R|4.25926797542|4.25926798353|4.25926798345|·|4.25926797554|4.25926798325|4.25926797662|·|4.25926797618|·|6.90559875949e-09|4.25|0.00926797662418|
|Bs1_2|b|M|2.01467770287|2.01467770311|2.01467770313|4.00|2.01467770288|2.01467770311|2.01467770313|3.87|2.01467770313|·|1.68172142878e-11|2|0.0146777031288|
|Bs1_2|b|R|4.25882622925|4.25882622935|4.25882622936|4.03|4.25882622939|4.25882622907|4.25882622253|-4.37|4.25882622209|·|6.82917633554e-09|4.25|0.00882622252878|
|Bs1_2|c|M|2.01232145363|2.01232145351|2.0123214535|4.04|2.01232145364|2.01232145351|2.0123214535|4.28|2.0123214535|·|7.09698966261e-12|2|0.0123214534998|
|Bs1_2|c|R|4.25764727567|4.25764727559|4.25764727558|4.16|4.25764727581|4.25764727531|4.25764726875|-3.71|4.25764726831|·|6.83408085678e-09|4.25|0.0076472687518|
|Bs2_3|a|M|1.52639828684|1.52639830075|1.52639830062|·|1.52639828684|1.52639830075|1.52639830062|·|1.52639830061|·|1.27179822229e-10|1.5|0.0263983006223|
|Bs2_3|a|R|3.26143743961|3.26143743976|3.26143743976|·|3.26143743975|3.26143743724|3.26143744413|·|3.26143744459|·|6.89391255193e-09|3.25|0.011437444135|
|Bs2_3|b|M|1.52566612885|1.52566612904|1.52566612905|4.01|1.52566612888|1.52566612904|1.52566612905|4.16|1.52566612905|·|1.15270015755e-11|1.5|0.0256661290539|
|Bs2_3|b|R|3.26143005437|3.26143005437|3.26143005437|·|3.26143005451|3.26143005186|3.26143005875|·|3.26143005921|·|6.89553658617e-09|3.25|0.0114300587527|
|Bs2_3|c|M|1.52377258411|1.52377258398|1.52377258397|4.10|1.52377258413|1.52377258398|1.52377258397|3.92|1.52377258397|·|9.99045290939e-12|1.5|0.0237725839708|
|Bs2_3|c|R|3.26141098655|3.26141098654|3.26141098654|3.10|3.26141098668|3.26141098402|3.26141099092|·|3.26141099138|·|6.89521773012e-09|3.25|0.0114109909179|
|Bs1|a|M|1.13030547444|1.13030548771|1.13030548759|·|1.13030547445|1.13030548771|1.13030548759|·|1.13030548758|·|1.20012666471e-10|1|0.130305487587|
|Bs1|a|R|2.33437077615|2.33437076567|2.33437076577|·|2.33437077393|2.33437076645|2.33437076586|3.66|2.33437076582|·|5.9093130389e-10|2.25|0.084370765859|
|Bs1|b|M|1.12964922279|1.12964922291|1.12964922291|3.97|1.12964922281|1.12964922291|1.12964922291|3.93|1.12964922291|·|7.13273884401e-12|1|0.129649222913|
|Bs1|b|R|2.33489029972|2.33489029965|2.33489029964|3.88|2.3348902975|2.33489030043|2.33489029974|·|2.33489029969|·|6.90390855596e-10|2.25|0.0848902997356|
|Bs1|c|M|1.12805224098|1.1280522408|1.12805224079|4.13|1.12805224099|1.1280522408|1.12805224079|4.14|1.12805224079|·|1.05231379166e-11|1|0.128052240793|
|Bs1|c|R|2.33615449024|2.33615449039|2.33615449039|4.30|2.33615448801|2.33615449116|2.33615449049|·|2.33615449044|·|6.76858125104e-10|2.25|0.0861544904877|
|exp0.2|a|mu|0.799999905744|0.800000000726|0.800000000045|·|0.799999908233|0.800000000784|0.800000000074|·|0.800000000027|·|7.1017913772e-10|0.8|7.41765537882e-11|
|exp0.2|a|W|-0.800000443492|-0.800000537523|-0.800000536823|·|-0.800000445636|-0.80000053753|-0.800000536891|·|-0.800000536848|·|6.39516328782e-10|-0.800000536777|-1.14296683229e-10|
|exp0.2|a|R|-0.600000443492|-0.600000537523|-0.600000536823|·|-0.600000445666|-0.600000537284|-0.60000053701|·|-0.600000536991|·|5.13764808474e-10|-0.600000536777|-2.32945773782e-10|
|exp0.2|b|mu|0.800000046673|0.800000002906|0.800000000181|4.01|0.800000050931|0.800000003082|0.800000000218|4.06|0.800000000027|·|2.86393064819e-09|0.8|2.17672213587e-10|
|exp0.2|b|W|-0.800033764397|-0.800033720814|-0.800033718099|4.00|-0.800033768307|-0.800033720938|-0.800033718175|4.10|-0.80003371799|·|2.76313083525e-09|-0.800033717917|-2.57802112991e-10|
|exp0.2|b|R|-0.600033764397|-0.600033720814|-0.600033718099|4.00|-0.600033768338|-0.600033720691|-0.600033718293|4.31|-0.600033718133|·|2.52092247077e-09|-0.600033717917|-3.76450981499e-10|
|exp0.2|c|mu|0.800000117936|0.800000007356|0.800000000459|4.00|0.800000120248|0.800000007413|0.800000000489|4.03|0.800000000027|·|6.92426749271e-09|0.8|4.88587947878e-10|
|exp0.2|c|W|-0.801889970672|-0.801889869945|-0.801889863671|4.00|-0.801889972575|-0.801889869947|-0.801889863739|4.05|-0.801889863325|·|6.20795614914e-09|-0.801889863209|-5.29955634931e-10|
|exp0.2|c|R|-0.601889970672|-0.601889869945|-0.601889863671|4.00|-0.601889972605|-0.601889869701|-0.601889863858|4.14|-0.601889863468|·|6.08661521184e-09|-0.601889863209|-6.48604725484e-10|
|exp0.35|a|mu|0.649999937842|0.650000000462|0.650000000029|·|0.649999939467|0.650000000541|0.650000000135|·|0.650000000108|·|4.05968592077e-10|0.65|1.34718680656e-10|
|exp0.35|a|W|-0.650000372999|-0.650000437286|-0.650000436859|·|-0.650000375226|-0.650000437577|-0.650000436747|·|-0.650000436692|·|8.29818325165e-10|-0.650000436832|8.47468761833e-11|
|exp0.35|a|R|-0.300000372999|-0.300000437286|-0.300000436859|·|-0.300000375283|-0.30000043788|-0.300000436505|·|-0.300000436414|·|1.3749739125e-09|-0.300000436832|3.26706883769e-10|
|exp0.35|b|mu|0.650000027926|0.650000001731|0.650000000108|4.01|0.650000033162|0.650000002043|0.650000000229|4.10|0.650000000108|·|1.81473036598e-09|0.65|2.28733476604e-10|
|exp0.35|b|W|-0.650027498787|-0.6500274723|-0.650027470659|4.01|-0.650027504616|-0.650027472824|-0.650027470561|3.81|-0.65002747041|·|2.26319085694e-09|-0.650027470552|-9.2692520326e-12|
|exp0.35|b|R|-0.300027498787|-0.3000274723|-0.300027470659|4.01|-0.300027504673|-0.300027473128|-0.300027470319|3.49|-0.300027470132|·|2.80834633326e-09|-0.300027470552|2.3269064453e-10|
|exp0.35|c|mu|0.650000074578|0.650000004648|0.650000000291|4.00|0.650000083193|0.650000005177|0.650000000425|4.04|0.650000000108|·|4.75218797646e-09|0.65|4.24706825264e-10|
|exp0.35|c|W|-0.651542530306|-0.65154246306|-0.651542458872|4.00|-0.651542539451|-0.651542463797|-0.651542458788|3.92|-0.651542458454|·|5.00986607754e-09|-0.651542458582|-2.05729322467e-10|
|exp0.35|c|R|-0.301542530306|-0.30154246306|-0.301542458872|4.00|-0.301542539508|-0.301542464101|-0.301542458546|3.76|-0.301542458175|·|5.55502160937e-09|-0.301542458582|3.62305740964e-11|
|exp0.5|a|mu|0.499999952115|0.500000000328|0.50000000002|·|0.499999954001|0.500000000589|0.499999999878|·|0.499999999831|·|7.10684788796e-10|0.5|-1.21542165221e-10|
|exp0.5|a|W|-0.50000028674|-0.500000336345|-0.500000336046|·|-0.500000288999|-0.500000336607|-0.500000336164|·|-0.500000336134|·|4.42916925358e-10|-0.500000336028|-1.36293754061e-10|
|exp0.5|a|R|-2.86739659249e-07|-3.3634526343e-07|-3.36046324533e-07|·|-2.89227674622e-07|-3.3685750775e-07|-3.36381294972e-07|·|-3.36349547453e-07|·|4.7621277836e-10|-3.36027730641e-07|-3.53564330926e-10|
|exp0.5|b|mu|0.500000020388|0.500000001262|0.500000000078|4.01|0.500000025593|0.500000001737|0.49999999995|3.74|0.499999999831|·|1.78692971531e-09|0.5|-4.96637175829e-11|
|exp0.5|b|W|-0.50002115236|-0.500021133059|-0.500021131864|4.01|-0.500021157932|-0.500021133534|-0.500021131995|3.99|-0.500021131892|·|1.53910673095e-09|-0.500021131787|-2.08149497638e-10|
|exp0.5|b|R|-2.11523600269e-05|-2.11330586614e-05|-2.11318636798e-05|4.01|-2.11581605099e-05|-2.11337844991e-05|-2.11322120945e-05|3.95|-2.11321072675e-05|·|1.57240465303e-09|-2.1131786676e-05|-4.25418537627e-10|
|exp0.5|c|mu|0.500000055121|0.500000003435|0.500000000214|4.00|0.500000063925|0.500000004138|0.5000000001|3.89|0.499999999831|·|4.03755961997e-09|0.5|1.00431329919e-10|
|exp0.5|c|W|-0.501186664746|-0.501186615093|-0.501186612001|4.01|-0.501186673869|-0.501186615794|-0.501186612146|3.99|-0.501186611903|·|3.64766683525e-09|-0.501186611787|-3.59095531088e-10|
|exp0.5|c|R|-0.00118666474597|-0.00118661509317|-0.00118661200074|4.01|-0.00118667409784|-0.0011866160446|-0.00118661236364|3.98|-0.00118661211824|·|3.6809642437e-09|-0.00118661178727|-5.76365596743e-10|
|exp0.5003|a|mu|0.499699952143|0.499700000328|0.499700000021|·|0.499699953951|0.499700000403|0.499699999805|·|0.499699999765|·|5.98372518201e-10|0.4997|-1.94942395559e-10|
|exp0.5003|a|W|-0.499700286567|-0.499700336143|-0.499700335845|·|-0.499700288705|-0.499700336396|-0.499700335775|·|-0.499700335733|·|6.21298679171e-10|-0.499700335826|5.12495046401e-11|
|exp0.5003|a|R|0.000599713433106|0.000599663856587|0.0005996641549|·|0.00059971130691|0.00059966337104|0.000599664382923|·|0.000599664450382|·|1.0118833242e-09|0.000599664173885|2.09038060624e-10|
|exp0.5003|b|mu|0.499700020374|0.499700001261|0.499700000079|4.02|0.499700025501|0.499700001551|0.499699999877|3.84|0.499699999765|·|1.67397162798e-09|0.4997|-1.23106969063e-10|
|exp0.5003|b|W|-0.499721139667|-0.499721120379|-0.499721119185|4.01|-0.499721145117|-0.499721120845|-0.499721119128|3.82|-0.499721119014|·|1.71680747396e-09|-0.499721119108|-2.05869210568e-11|
|exp0.5003|b|R|0.000578860332959|0.00057887962118|0.000578880814964|4.01|0.000578854895431|0.000578878922152|0.000578881029545|3.51|0.000578881170037|·|2.10739259864e-09|0.000578880892343|1.37201621592e-10|
|exp0.5003|c|mu|0.499700055086|0.499700003432|0.499700000215|4.00|0.49970006381|0.49970000395|0.499700000027|3.93|0.499699999765|·|3.92322274667e-09|0.4997|2.69548272591e-11|
|exp0.5003|c|W|-0.500885952762|-0.500885903141|-0.500885900052|4.01|-0.500885961762|-0.500885903833|-0.500885900009|3.92|-0.500885899754|·|3.82448039904e-09|-0.500885899838|-1.71052283449e-10|
|exp0.5003|c|R|-0.00058595276183|-0.000585903141272|-0.000585900051523|4.01|-0.000585961749479|-0.000585904066022|-0.000585899850957|3.77|-0.000585899569953|·|4.21506502108e-09|-0.000585899837693|-1.32637748441e-11|
|exp0.501|a|mu|0.498999952208|0.499000000328|0.499000000021|·|0.498999954021|0.499000000435|0.499000000063|·|0.499000000038|·|3.72061992326e-10|0.499|6.28994079044e-11|
|exp0.501|a|W|-0.499000286164|-0.499000335672|-0.499000335376|·|-0.499000288278|-0.4990003358|-0.499000335392|·|-0.499000335365|·|4.07650690981e-10|-0.499000335356|-3.66202068669e-11|
|exp0.501|a|R|0.00199971383642|0.00199966432766|0.00199966462426|·|0.00199971177882|0.00199966421753|0.00199966458966|·|0.00199966461447|·|3.72125249885e-10|0.00199966464432|-5.46681367709e-11|
|exp0.501|b|mu|0.499000020342|0.49900000126|0.499000000079|4.01|0.499000025471|0.499000001581|0.499000000135|4.05|0.499000000038|·|1.44615436293e-09|0.499|1.34634137172e-10|
|exp0.501|b|W|-0.49902111005|-0.499021090792|-0.499021089601|4.01|-0.499021115473|-0.499021091133|-0.499021089632|4.02|-0.499021089532|·|1.50160339718e-09|-0.499021089523|-1.0836964659e-10|
|exp0.501|b|R|0.00197888994968|0.00197890920779|0.00197891039938|4.01|0.00197888458385|0.00197890888423|0.00197891035031|4.05|0.00197891044805|·|1.46607800509e-09|0.00197891047672|-1.26418077829e-10|
|exp0.501|c|mu|0.499000055002|0.499000003427|0.499000000215|4.00|0.499000063726|0.499000003977|0.499000000284|4.02|0.499000000038|·|3.69222630248e-09|0.499|2.84485768276e-10|
|exp0.501|c|W|-0.500184291465|-0.50018424192|-0.500184238835|4.01|-0.500184300436|-0.500184242486|-0.50018423888|4.01|-0.50018423864|·|3.60582208536e-09|-0.500184238621|-2.58818411147e-10|
|exp0.501|c|R|0.00081570853471|0.000815758080122|0.00081576116473|4.01|0.000815699621172|0.000815757531346|0.000815761101644|4.02|0.000815761339663|·|3.57029714831e-09|0.00081576137851|-2.76866330968e-10|
|exp0.65|a|mu|0.349999966144|0.350000000208|0.350000000012|·|0.349999967741|0.350000000312|0.350000000028|·|0.350000000009|·|2.84143208962e-10|0.35|2.79615219867e-11|
|exp0.65|a|W|-0.350000200376|-0.350000235419|-0.35000023523|·|-0.350000202151|-0.350000235438|-0.350000235226|·|-0.350000235212|·|2.11572148689e-10|-0.350000235219|-6.9903527411e-12|
|exp0.65|a|R|0.299999799624|0.299999764581|0.29999976477|·|0.299999797987|0.29999976476|0.299999764798|·|0.299999764801|·|2.17753759468e-10|0.299999764781|1.77216019637e-11|
|exp0.65|b|mu|0.350000013793|0.350000000853|0.350000000052|4.01|0.350000017854|0.350000001116|0.350000000078|4.01|0.350000000009|·|1.03753444725e-09|0.35|7.82566234037e-11|
|exp0.65|b|W|-0.350014806174|-0.350014793116|-0.350014792308|4.01|-0.350014810408|-0.350014793293|-0.350014792314|4.13|-0.350014792249|·|9.78891134817e-10|-0.350014792257|-5.72875635818e-11|
|exp0.65|b|R|0.299985193826|0.299985206884|0.299985207692|4.01|0.29998518973|0.299985206906|0.299985207711|4.41|0.299985207765|·|8.26813617572e-10|0.299985207743|-3.2575608877e-11|
|exp0.65|c|mu|0.35000003786|0.350000002358|0.350000000146|4.00|0.350000044682|0.350000002796|0.350000000183|4.00|0.350000000009|·|2.61271682067e-09|0.35|1.8340268193e-10|
|exp0.65|c|W|-0.350830666682|-0.350830632607|-0.350830630485|4.00|-0.350830673645|-0.350830632957|-0.350830630502|4.05|-0.350830630339|·|2.45455705761e-09|-0.350830630339|-1.62816871097e-10|
|exp0.65|c|R|0.299169333318|0.299169367393|0.299169369515|4.00|0.299169326494|0.299169367241|0.299169369522|4.16|0.299169369674|·|2.28095403676e-09|0.299169369661|-1.38104916392e-10|
|exp0.8|a|mu|0.199999980231|0.200000000093|0.200000000007|·|0.199999981541|0.20000000018|0.199999999989|·|0.199999999977|·|1.90971155556e-10|0.2|-1.07678310712e-11|
|exp0.8|a|W|-0.200000114078|-0.2000001345|-0.200000134417|·|-0.200000115579|-0.200000134686|-0.200000134498|·|-0.200000134486|·|1.87544951791e-10|-0.200000134411|-8.70973293488e-11|
|exp0.8|a|R|0.599999885922|0.5999998655|0.599999865583|·|0.59999988437|0.599999865128|0.59999986535|·|0.599999865364|·|2.33207120282e-10|0.599999865589|-2.39202990748e-10|
|exp0.8|b|mu|0.200000007438|0.20000000046|0.200000000029|4.02|0.200000010177|0.200000000639|0.200000000018|3.94|0.199999999977|·|6.21469098405e-10|0.2|1.79835590863e-11|
|exp0.8|b|W|-0.200008460227|-0.200008453182|-0.200008452747|4.02|-0.200008463156|-0.20000845346|-0.200008452834|3.95|-0.200008452793|·|6.26002721882e-10|-0.200008452718|-1.15853687754e-10|
|exp0.8|b|R|0.599991539773|0.599991546818|0.599991547253|4.02|0.599991536794|0.599991546353|0.599991547014|3.86|0.599991547058|·|6.60118404383e-10|0.599991547282|-2.67958544242e-10|
|exp0.8|c|mu|0.200000021153|0.200000001318|0.200000000083|4.01|0.200000025507|0.2000000016|0.200000000078|3.97|0.199999999977|·|1.52159604361e-09|0.2|7.80329412198e-11|
|exp0.8|c|W|-0.200474666326|-0.200474647308|-0.200474646125|4.01|-0.200474670853|-0.200474647687|-0.200474646218|3.98|-0.20047464612|·|1.46942541468e-09|-0.200474646042|-1.76315573253e-10|
|exp0.8|c|R|0.599525333674|0.599525352692|0.599525353875|4.01|0.599525329097|0.599525352126|0.59952535363|3.94|0.59952535373|·|1.50354051431e-09|0.599525353958|-3.28421068119e-10|
|exp1|a|mu|1.55129466775e-08|1.55128647798e-08|1.55128679411e-08|·|1.551298216e-08|1.55128670564e-08|1.55128680857e-08|·|1.55128681543e-08|·|3.30592336366e-15|0|1.55128680857e-08|
|exp1|a|W|-1.55129707616e-08|-1.55128881319e-08|-1.55128911089e-08|·|-1.5513005458e-08|-1.55128903884e-08|-1.55128914153e-08|·|-1.55128914837e-08|·|3.28332442537e-15|0|-1.55128914153e-08|
|exp1|a|R|0.999999951529|0.99999995334|0.999999953454|4.00|0.999999953464|0.999999953461|0.999999953461|·|0.999999953461|·|1.20987775354e-10|1|-4.65387595128e-08|
|exp1|b|mu|1.26160287519e-07|1.26160499833e-07|1.26160513279e-07|·|1.2616045593e-07|1.26160510562e-07|1.26160513957e-07|·|1.26160514183e-07|·|1.41238033657e-14|0|1.26160513957e-07|
|exp1|b|W|-1.26166479734e-07|-1.26166685872e-07|-1.26166698976e-07|·|-1.26166641698e-07|-1.2616669621e-07|-1.26166699597e-07|·|-1.26166699823e-07|·|1.37253726199e-14|0|-1.26166699597e-07|
|exp1|b|R|0.999999619571|0.999999621386|0.999999621499|4.00|0.999999621505|0.999999621507|0.999999621507|·|0.999999621507|·|1.2103917868e-10|1|-3.78493146269e-07|
|exp1|c|mu|1.14257590784e-06|1.14257623273e-06|1.14257625302e-06|·|1.14257665433e-06|1.14257627963e-06|1.14257625593e-06|·|1.14257625435e-06|·|2.36976853461e-14|0|1.14257625593e-06|
|exp1|c|W|-1.14535780278e-06|-1.14535807753e-06|-1.14535809468e-06|·|-1.14535849228e-06|-1.14535812088e-06|-1.14535809739e-06|·|-1.14535809582e-06|·|2.34883979044e-14|0|-1.14535809739e-06|
|exp1|c|R|0.999996565412|0.99999656723|0.999996567344|4.00|0.999996567345|0.999996567351|0.999996567351|3.96|0.999996567351|·|1.21233134642e-10|1|-3.43264865665e-06|
|exp1.5|a|mu|5.45540773247e-125|5.45537893522e-125|5.45538004764e-125|·|5.45542021033e-125|5.45537973637e-125|5.45538009828e-125|·|5.4553801224e-125|·|1.16305526366e-131|0|5.45538009828e-125|
|exp1.5|a|W|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp1.5|a|R|0.499999998065|0.499999999878|0.499999999993|3.98|0.5|0.5|0.5|·|0.5|·|1.21564314171e-10|0.5|-1.05415676188e-13|
|exp1.5|b|mu|4.43691177944e-124|4.43691924397e-124|4.43691971733e-124|·|4.43691770212e-124|4.43691962171e-124|4.43691974099e-124|·|4.43691974894e-124|·|4.97022036107e-131|0|4.43691974099e-124|
|exp1.5|b|W|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp1.5|b|R|0.499999998065|0.499999999878|0.499999999993|3.98|0.5|0.5|0.5|·|0.5|·|1.21565368882e-10|0.5|-1.04360964315e-13|
|exp1.5|c|mu|4.02045345925e-123|4.0204545965e-123|4.02045466809e-123|·|4.02045608635e-123|4.02045476195e-123|4.02045467819e-123|·|4.0204546726e-123|·|8.37636151254e-131|0|4.02045467819e-123|
|exp1.5|c|W|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp1.5|c|R|0.499999998065|0.499999999878|0.499999999993|3.98|0.5|0.5|0.5|·|0.5|·|1.21565424394e-10|0.5|-1.02196029417e-13|
|exp2|a|mu|1.9184733425e-241|1.91846321553e-241|1.91846360673e-241|·|1.91847773052e-241|1.91846349727e-241|1.91846362454e-241|·|1.91846363303e-241|·|4.09010287292e-248|0|1.91846362454e-241|
|exp2|a|W|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp2|a|R|-1.93477105109e-09|-1.21666074932e-10|-6.78466490374e-12|3.98|-1.03873951034e-13|-1.01754074482e-13|-9.53944448269e-14|·|-9.49704695165e-14|·|1.21570680487e-10|0|-9.53944448269e-14|
|exp2|b|mu|1.56030445297e-240|1.56030707798e-240|1.56030724445e-240|·|1.56030653577e-240|1.56030721082e-240|1.56030725277e-240|·|1.56030725557e-240|·|1.74788031505e-247|0|1.56030725277e-240|
|exp2|b|W|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp2|b|R|-1.93477105109e-09|-1.2166713487e-10|-6.78466490374e-12|3.98|-1.01754074482e-13|-1.01754074482e-13|-9.53944448269e-14|·|-9.49704695165e-14|·|1.21571740426e-10|0|-9.53944448269e-14|
|exp2|c|mu|1.41385084649e-239|1.41385124642e-239|1.41385127159e-239|·|1.41385177034e-239|1.4138513046e-239|1.41385127514e-239|·|1.41385127318e-239|·|2.94536380327e-247|0|1.41385127514e-239|
|exp2|c|W|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp2|c|R|-1.93477211103e-09|-1.21666074932e-10|-6.78572484202e-12|3.98|-1.02814012758e-13|-9.96341979303e-14|-9.53944448269e-14|·|-9.511179462e-14|·|1.21570680487e-10|0|-9.53944448269e-14|
|exp2.5|a|mu|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp2.5|a|W|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp2.5|a|R|-0.500000001935|-0.500000000122|-0.500000000007|3.98|-0.5|-0.5|-0.5|·|-0.5|·|1.21564314171e-10|-0.5|-1.04694031222e-13|
|exp2.5|b|mu|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp2.5|b|W|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp2.5|b|R|-0.500000001935|-0.500000000122|-0.500000000007|3.98|-0.5|-0.5|-0.5|·|-0.5|·|1.21567755862e-10|-0.5|-1.0236256287e-13|
|exp2.5|c|mu|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp2.5|c|W|0|0|0|·|0|0|0|·|0|·|0|0|0|
|exp2.5|c|R|-0.500000001935|-0.500000000122|-0.500000000007|3.98|-0.5|-0.5|-0.5|·|-0.5|·|1.21565202349e-10|-0.5|-1.03361763593e-13|

## Appendix B. Finite-time drift

Fine-grid DOP853 with the same units as Appendix A. Columns give the upper endpoint of each secant, starting at 0.8 times that endpoint. μ uses the endpoint directly.

|Case|Ray|Qty|600|1200|2400|4800|9600|Target|
|---|---|---|---:|---:|---:|---:|---:|---:|
|Alog|a|mu|0.992527280209|0.996267177019|0.998134465032|0.999067452087|0.999533779732|1|
|Alog|a|W|-0.991661307975|-0.995835419977|-0.997919142954|-0.998960180455|-0.999480494341|-1.00000067205|
|Alog|a|R|-0.983304342346|-0.991665796867|-0.995836525215|-0.997919417435|-0.998960248949|-1.00000067205|
|Alog|b|mu|0.992527280351|0.996267177162|0.998134465175|0.99906745223|0.999533779876|1|
|Alog|b|W|-0.991702552543|-0.995876838138|-0.99796064778|-0.999001728579|-0.999522064105|-1.00004226331|
|Alog|b|R|-0.983345586914|-0.991707215028|-0.99587803004|-0.997960965558|-0.999001818713|-1.00004226331|
|Alog|c|mu|0.992527280649|0.996267177461|0.998134465475|0.99906745253|0.999533780176|1|
|Alog|c|W|-0.994014058658|-0.998198073887|-1.00028674057|-1.00133024797|-1.00185179632|-1.00237320772|
|Alog|c|R|-0.985657093029|-0.994028450777|-0.998204122832|-1.00028948495|-1.00133155093|-1.00237320772|
|An1|a|M|1.31340272816|1.15112862459|1.07738849686|1.04065732239|1.02158543104|1|
|An1|a|R|1.47611045798|1.74345730995|1.8668981745|1.92924482261|1.96203931643|2|
|An1|b|M|1.28599232321|1.14059146492|1.07277754031|1.03850802097|1.02055029261|1|
|An1|b|R|1.52924724334|1.7642532975|1.876063542|1.93353071881|1.96410657967|2|
|An1|c|M|1.255761186|1.12867365206|1.06750731943|1.03603964059|1.01935877466|1|
|An1|c|R|1.58785445498|1.78776109538|1.88653245579|1.93844953831|1.96648451639|2|
|An2|a|M|1.07205546777|1.03721849236|1.01947477879|1.01024206944|1.00539315955|1|
|An2|a|R|0.797750445191|0.895250654102|0.945016314245|0.970991088885|0.984678521651|1|
|An2|b|M|1.06790604764|1.0352797453|1.01853913355|1.00978289613|1.00516582564|1|
|An2|b|R|0.810198020087|0.901066820763|0.947823241293|0.972368607773|0.985360523253|1|
|An2|c|M|1.06353992705|1.03323127764|1.01754858801|1.00929631389|1.00492480784|1|
|An2|c|R|0.823295649442|0.907212141657|0.950794867907|0.973828353186|0.986083576463|1|
|An3|a|M|1.0620012844|1.03209046359|1.0167924557|1.00882392676|1.00464068776|1|
|An3|a|R|-0.236485890365|-0.122627432949|-0.0643088287252|-0.033867006835|-0.0178488200354|0|
|An3|b|M|1.05861802212|1.03049512376|1.01601885051|1.00844331285|1.00445199359|1|
|An3|b|R|-0.222952848973|-0.11624607405|-0.0612144079982|-0.0323445512069|-0.0170940433878|0|
|An3|c|M|1.05510196895|1.02883156861|1.01521086431|1.00804547004|1.00425468119|1|
|An3|c|R|-0.208888644271|-0.109591853891|-0.0579824631993|-0.0307531799718|-0.0163047937645|0|
|An4|a|M|1.05921106412|1.03067168505|1.01605354573|1.00843508698|1.00443531197|1|
|An4|a|R|-1.2851259927|-1.14791624767|-1.07755221171|-1.04081901635|-1.02149891256|-1|
|An4|b|M|1.05601513504|1.0291607885|1.01531991007|1.00807388452|1.00425617463|1|
|An4|b|R|-1.26914634745|-1.1403617649|-1.0738840334|-1.03901300402|-1.0206032259|-1|
|An4|c|M|1.05268920072|1.02758340598|1.01455281881|1.00769592769|1.00406865871|1|
|An4|c|R|-1.25251667599|-1.13247485234|-1.07004857712|-1.03712321987|-1.01966564628|-1|
|As1_4|a|M|4.42610609492|4.22118781418|4.11689132157|4.06219326818|4.03313907165|4|
|As1_4|a|R|9.55935802916|9.28970961805|9.15269331422|9.08102297655|9.04306249955|9|
|As1_4|b|M|4.3888652719|4.20429577568|4.10886907024|4.05829097873|4.03121648947|4|
|As1_4|b|R|9.51280669803|9.26859455526|9.14266549925|9.07614511469|9.04065927183|9|
|As1_4|c|M|4.31930120699|4.17233406382|4.09359875356|4.05084150411|4.02754107914|4|
|As1_4|c|R|9.42585107475|9.22864238828|9.1235776019|9.06683327133|9.0360650089|9|
|As1_3|a|M|3.35931645505|3.18471068504|3.09701435843|3.05139745965|3.027299577|3|
|As1_3|a|R|7.38799184903|7.1988155062|7.10401365949|7.05488440432|7.02903995032|7|
|As1_3|b|M|3.32902343211|3.17113374807|3.09060428387|3.04828864275|3.02577026042|3|
|As1_3|b|R|7.35769124797|7.1852378135|7.09760350099|7.05177557756|7.02751063256|7|
|As1_3|c|M|3.2732678863|3.14579945388|3.07856702674|3.04243289518|3.02288535595|3|
|As1_3|c|R|7.30192215347|7.1599021303|7.0855660876|7.04591981153|7.02462572585|7|
|As1_2|a|M|2.31345904634|2.16043852113|2.08431778348|2.04479547895|2.02388019263|2|
|As1_2|a|R|5.19979071117|5.10080251425|5.05222842131|5.02737716973|5.01441560918|5|
|As1_2|b|M|2.28925721878|2.14989060903|2.07941189262|2.04243561212|2.02272453471|2|
|As1_2|b|R|5.18746284851|5.09548296776|5.04976531051|5.02619484508|5.01383720158|5|
|As1_2|c|M|2.24600623599|2.13074076839|2.07044100918|2.03810561735|2.02060055462|2|
|As1_2|c|R|5.16543852974|5.08582598803|5.0452613722|5.02402547419|5.01277415056|5|
|As2_3|a|M|1.83855721727|1.68330912154|1.60416438429|1.56112520862|1.53678786196|1.5|
|As2_3|a|R|4.10762329688|4.0605568036|4.03633977415|4.02279705134|4.01477335514|4|
|As2_3|b|M|1.81592069783|1.6737560426|1.59980798895|1.55905621632|1.53578322504|1.5|
|As2_3|b|R|4.10628057172|4.06018920348|4.03622700308|4.02276030803|4.01476097637|4|
|As2_3|c|M|1.77663834462|1.65687185152|1.59204499777|1.55535504382|1.53398269362|1.5|
|As2_3|c|R|4.10397463969|4.05954272175|4.03602657631|4.02269468162|4.01473881431|4|
|As1|a|M|1.50150725978|1.32214985757|1.23092226984|1.1792061028|1.14749996575|1|
|As1|a|R|3.00870583|3.05467037062|3.07452711964|3.08232826954|3.08412969091|3|
|As1|b|M|1.47488919054|1.31163239172|1.22630254501|1.17706342165|1.14647634812|1|
|As1|b|R|3.02569908752|3.06195515963|3.07789692446|3.08395011971|3.08492671401|3|
|As1|c|M|1.43137546576|1.29398845419|1.21846532301|1.17340961274|1.14472652729|1|
|As1|c|R|3.05355312486|3.07418333217|3.08361396096|3.08671544199|3.08628894572|3|
|Blog|a|mu|0.994090325281|0.997047924226|0.998524645463|0.999262492663|0.99963128855|1|
|Blog|a|W|-0.993405891091|-0.996706781382|-0.998354645619|-0.999177940045|-0.999589428807|-1.00000081216|
|Blog|a|R|-0.986797540456|-0.993409407631|-0.996707645222|-0.998354859748|-0.999177993398|-1.00000081216|
|Blog|b|mu|0.994090325455|0.997047924401|0.998524645638|0.999262492838|0.999631288725|1|
|Blog|b|W|-0.993455458248|-0.996756512431|-0.998404458809|-0.999227794306|-0.999639303599|-1.00005070731|
|Blog|b|R|-0.986847107613|-0.99345913868|-0.996757458412|-0.998404714009|-0.99922786819|-1.00005070731|
|Blog|c|mu|0.994090325886|0.997047924833|0.99852464607|0.999262493271|0.999631289158|1|
|Blog|c|W|-0.99609015616|-0.999399966471|-1.00105228375|-1.00187780289|-1.00229040355|-1.0027028979|
|Blog|c|R|-0.989481805534|-0.996102592721|-0.999405283352|-1.00105472259|-1.00187896814|-1.0027028979|
|Bn1|a|M|1.18261560942|1.09250666113|1.04836757576|1.0256284928|1.01364369312|1|
|Bn1|a|R|0.94177315164|1.09152997631|1.16608811299|1.20504392387|1.22583471992|1.25|
|Bn1|b|M|1.16678547761|1.0857432672|1.04525333888|1.02413832982|1.01291598538|1|
|Bn1|b|R|0.972852556846|1.10494334164|1.17229161132|1.20801839262|1.22728871049|1.25|
|Bn1|c|M|1.14797872694|1.07757862776|1.04146682222|1.02232033655|1.012026727|1|
|Bn1|c|R|1.00976099586|1.12112552895|1.17982920274|1.21164475607|1.22906426911|1.25|
|Bn2|a|M|1.06552042841|1.03378521516|1.01763096962|1.00924461059|1.00485326445|1|
|Bn2|a|R|0.0652157715101|0.154487626027|0.200018040425|0.22371906754|0.236165727889|0.25|
|Bn2|b|M|1.06124102855|1.03177324406|1.01665675032|1.00876564378|1.00461589814|1|
|Bn2|b|R|0.0780532142143|0.160523455965|0.202940688573|0.225155966784|0.236877826676|0.25|
|Bn2|c|M|1.05662349053|1.02959284873|1.01559878613|1.00824497765|1.00435773748|1|
|Bn2|c|R|0.091905004634|0.16706454908|0.206114569852|0.226717963731|0.237652308458|0.25|
|Bn3|a|M|1.05784208964|1.02987056214|1.01558822424|1.00816799796|1.00428390136|1|
|Bn3|a|R|-0.971317320142|-0.864477850333|-0.809855885003|-0.781424582952|-0.766512269382|-0.75|
|Bn3|b|M|1.05422730614|1.02815915043|1.01475651875|1.00775830994|1.00408066072|1|
|Bn3|b|R|-0.956858196231|-0.857632204027|-0.806529063074|-0.779785830905|-0.765699306828|-0.75|
|Bn3|c|M|1.0503944976|1.02633788581|1.01386987662|1.00732118644|1.00386371783|1|
|Bn3|c|R|-0.941526969206|-0.850347145379|-0.802982494402|-0.77803733687|-0.764831535257|-0.75|
|Bn4|a|M|1.05576334586|1.02881638457|1.01504121363|1.00788127306|1.00413304499|1|
|Bn4|a|R|-2.01916946829|-1.88927751765|-1.82280862117|-1.78820872679|-1.77006700277|-1.75|
|Bn4|b|M|1.05230283008|1.02717486072|1.0142426814|1.00748772153|1.00393775596|1|
|Bn4|b|R|-2.00186688958|-1.88106989842|-1.81881596005|-1.78624096915|-1.76909055762|-1.75|
|Bn4|c|M|1.04862130414|1.02542237575|1.01338873563|1.00706651279|1.00372865759|1|
|Bn4|c|R|-1.98345925815|-1.87230747314|-1.81454623112|-1.78413492545|-1.76804506576|-1.75|
|Bs1_4|a|M|4.2849068592|4.14881127952|4.07860042303|4.04167531361|4.02210339677|4|
|Bs1_4|a|R|8.62215025095|8.44396492464|8.35221209945|8.30407154281|8.27861712775|8.25|
|Bs1_4|b|M|4.25666536088|4.1355842841|4.07221201855|4.03853952744|4.02055087131|4|
|Bs1_4|b|R|8.58684829467|8.42743117605|8.34422659362|8.30015181008|8.27667647092|8.25|
|Bs1_4|c|M|4.17947306259|4.09896205374|4.05441468685|4.02977724559|4.01620621525|4|
|Bs1_4|c|R|8.49035771318|8.38165337851|8.3219799288|8.28919895784|8.27124565086|8.25|
|Bs1_3|a|M|3.23627347756|3.12255896456|3.06442624061|3.03403856354|3.01800224085|3|
|Bs1_3|a|R|6.50317029145|6.38090960651|6.31857887078|6.28610942855|6.26903634178|6.25|
|Bs1_3|b|M|3.21389630071|3.11215142832|3.0594169919|3.03158406226|3.01678811163|3|
|Bs1_3|b|R|6.48079035968|6.37050177364|6.31356958779|6.28365492316|6.26782221206|6.25|
|Bs1_3|c|M|3.15374402182|3.08379726392|3.04568244436|3.02483325365|3.01344367131|3|
|Bs1_3|c|R|6.42063089855|6.34214681539|6.29983494746|6.27690410338|6.26447777038|6.25|
|Bs1_2|a|M|2.20051225283|2.10428678114|2.05507998328|2.0292594429|2.01556058813|2|
|Bs1_2|a|R|4.37551261615|4.31438170259|4.28356400966|4.26761758744|4.25926797662|4.25|
|Bs1_2|b|M|2.18368998546|2.09658983517|2.05140875735|2.02746959756|2.01467770313|2|
|Bs1_2|b|R|4.36699628673|4.31051039268|4.28172309767|4.26672139164|4.25882622253|4.25|
|Bs1_2|c|M|2.13996268916|2.07628959793|2.0416594407|2.02270064752|2.0123214535|2|
|Bs1_2|c|R|4.34486370012|4.3003005923|4.27683444679|4.26433353791|4.25764726875|4.25|
|Bs2_3|a|M|1.71794325179|1.62266746563|1.57160456621|1.54296764147|1.52639830062|1.5|
|Bs2_3|a|R|3.3217308892|3.29266092869|3.27665351955|3.26724164994|3.26143744413|3.25|
|Bs2_3|b|M|1.70333174181|1.61610694426|1.56851469833|1.54147428438|1.52566612905|1.5|
|Bs2_3|b|R|3.32105865675|3.29245976463|3.27658886917|3.26722004135|3.26143005875|3.25|
|Bs2_3|c|M|1.66660454036|1.59935419878|1.56056595205|1.5376188831|1.52377258397|1.5|
|Bs2_3|c|R|3.31938531469|3.29194873771|3.27642307524|3.26716437495|3.26141099092|3.25|
|Bs1|a|M|1.33792434479|1.24058639888|1.18572409395|1.15221608876|1.13030548759|1|
|Bs1|a|R|2.30491123315|2.32561308129|2.33374736038|2.33562776221|2.33437076586|2.25|
|Bs1|b|M|1.32387600602|1.23444938404|1.1828867528|1.15086328028|1.12964922291|1|
|Bs1|b|R|2.31447425645|2.33003506627|2.33587515989|2.33667339855|2.33489029974|2.25|
|Bs1|c|M|1.29081041355|1.21973324932|1.17602418292|1.14757783206|1.12805224079|1|
|Bs1|c|R|2.3370179972|2.34064376899|2.34102223856|2.33921283979|2.33615449049|2.25|
