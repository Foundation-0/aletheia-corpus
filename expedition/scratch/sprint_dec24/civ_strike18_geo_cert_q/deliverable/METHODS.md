# What the certificates prove

The calculation follows water, heat and stress in a constructed geothermal doublet. The injector and producer share a reservoir. The fault has hydraulic storage and shares the fracture temperature. All four proofs start at hydrostatic pressure and 190 °C. One year means 365 days.

## State and controls

Write R, P and F for reservoir, production and fault pressure above hydrostatic pressure, in MPa. X, Y and B are fracture, outlet and rock temperatures in °C. The injector has zero storage. Its pressure I follows from the flow. Storage coefficients multiply pressure to give changes in tonnes of water.

Time is in days. The injected mass rate u is 432/5 times the stated rate in kg/s. Drawdown d is in [0,4] MPa and injection temperature J in [60,70] °C. Water carries c = 7/6000 MWh per tonne per kelvin. Temperatures in enthalpy measurements are relative to A = 20 °C. Write H = 190 °C and D = H − B.

Fluidity L(T) = 1 + T/25 + T²/9000 has derivative 1/25 + T/4500 > 0 on the temperature domain. Viscosity in mPa s is (179/100)/L(T). Over [a,b] the viscosity ratio to hot water lies in [L(H)/L(b), L(H)/L(a)]. The model uses mean temperatures on two flow paths. Conductances for the fault and formation use hot water throughout.

```
gi = k (2808/25) L((J+X)/2)      I = R + u/gi
gr = k (3456/25) L((X+Y)/2)      q = gr (R−P)
gw = (1728/5) L(Y)               v = gw (P+d)
g = l = (216/125) L(H)           lf = (216/625) L(H)
3000 R' = u − q − l R − g (R−F)
1000 P' = q − v
1500 F' = g (R−F) − lf F
```

The multiplier k scales permeability. Positive leakage carries heat away at X. Negative leakage admits native brine at H. With [z]+ = max(z,0), define b = l[−R]+ + lf[−F]+, o = l[R]+ + lf[F]+, Mf = 3000 R + 1500 F and Mp = 1000 P. Changes in the stored mass change heat capacity.

```
Cf = 2000 + c Mf       Cp = 2000 + c Mp       Cr = 40000
h = 72/5               r = (6/5) x
Cf X' = c u (J−X) + h (B−X) + c b (H−X)
Cp Y' = c q (X−Y) + h (B−Y)
Cr B' = h (X+Y−2B) + r D
```

The recharge factor is x. Friction μ and the unloading coefficient κ in MPa/K affect stress without changing the pre-slip dynamics. For cooling D, shear rises by D/100 MPa and normal compression falls by κD. Coulomb failure stress is 96/5 + D/100 − 1 − μ(35 − F − κD), in MPa.

The operating plans in certificate 3 require stress at most −1/20 MPa. The cliffs use strict negativity to locate the zero threshold. For every certified safe run I ≤ 12 MPa and Y ≥ 145 °C. A positive lower bound on stress at one node proves breach. Continuing the equations past breach describes a hypothetical locked fault.

## Continuous time

A tube stores six lower and six upper coordinates at each grid node, in units of 1/2²⁵. Time ticks are 1/1024 day. Every control change has its own node. R and P may widen outwards before a step. The actual state stays continuous. The checker uses both one-sided pressure and power bounds at switches.

On each step the two faces of each coordinate vary linearly. At an upper face the capacity times its slope must dominate the entire right side. At a lower face the inequality reverses. The checker verifies positive capacities and both endpoints of the capacity intervals. It also checks R ≥ P and P ≥ −d over each step before using q,v ≥ 0.

First enclose each temperature, conductance, mass, q and brine rate over the whole step. Positive conductances multiply neighbour differences. On an upper face, move the other coordinates to their upper faces and maximise each coefficient times its signed difference. On a lower face use the minimum. This works even when a difference changes sign.

With coefficients fixed the expressions are affine in time. The maximum of affine functions is convex and the minimum is concave. Testing both ends therefore proves each inequality throughout the step. Local Lipschitz continuity on the positive capacity domain gives comparison with these barriers, including equality by an arbitrarily small outward perturbation.

Induction starts at the exact initial state. The full width of each accepted tube bounds the uncertainty from discretisation and arithmetic together. The generator proposes tubes by iteration. Its stopping rule has no role in acceptance. The verifier clears denominators using 9000 (2·2²⁵)² · 25 · 10240 for conductances and checks exact integer products.

Injection loss uses u divided by the largest and smallest gi, rounded down and up respectively on the state grid. Stress is affine along each segment for fixed μ,κ. The fault and rock faces never jump. Thus the peak upper stress bounds every instant. The first node with positive lower stress is a latest possible day of breach.

## Energy and power

Set a = X−A, z = Y−A, t = B−A and j = J−A. Thermal delivery per day is Q = c(vz − uj). Net electricity per day is N = ηQ − w(u[I]+ + vd), with η = 3/25 and w = 1/2736. The latter uses density 19/20 tonnes per cubic metre and pump efficiency 4/5. Divide by 24 for MW.

For an instantaneous lower bound, use the least v and least z in v(ηcz − wd). Its coefficient must be positive. Subtract the largest injection cost. The two drawdown plans must each clear 4/5 MW at every step. The fixed baseline may draw power at startup.

For the integral, let M = Mf + Mp and Ls = lR + lf F. Adding water balances gives v = u − Ls − M'. Integrate the resulting heat rate by parts.

```
∫Q/c = ∫u(Y−J) − ∫Ls z − [M z] + ∫M Y'
```

Use the integral of each affine Y face and the four products of leakage and temperature endpoints. On each step split M at its interval midpoint m. Integrate mY' by endpoint differences, combining adjacent coefficients before taking bounds. The remaining absolute error is at most duration times half the mass width times an upper bound on |Y'|.

That speed bound divides c qmax max|X−Y| + h max|B−Y| by 2000 − 4c·1000 and rounds up. The end product uses all four corners. The initial mass change is zero. Injection work uses the signed lower pressure and the trapezoid of the positive upper pressure, valid by convexity. Drawdown work uses the integrated water balance over each constant phase.

An independent heat ledger uses E = Cf a + Cp z + Cr t. Differentiation gives E' = −Q + rD + c b(H−A) − c o a. The checker bounds each term and requires overlap with the mass calculation. It uses the mass calculation for delivery, pairs lower heat with upper work and upper heat with lower work, then checks exact outward integer MWh claims.

## Witnesses and coverage

The screen in certificate 1 freezes viscosity at H and omits both thermal stress terms. The thermal equations still run so the frozen case can also test thermal stress alone. The final stress difference splits into μ times the fault pressure change and (1/100 + μκ)D in the coupled case. This allocation includes the cooling response to viscosity in the thermal term.

The three brackets vary one input with all others fixed at μ = 3/5, rate 31 kg/s, k = x = 1 and κ = 3/40. Positive effective compression proves monotonicity in μ. For rate and permeability the evidence separates two endpoints. It does not establish a single global transition.

The full box has k and x in [4/5,6/5], μ in [29/50,31/50] and κ in [9/125,39/500]. Eight permeability intervals, four recharge intervals and four friction intervals give 128 closed cells. Their interiors are disjoint. Contiguous faces and both outer endpoints are mandatory. The three-dimensional volume is 4/625 and including κ gives 3/78125.

The checker matches the ordered Cartesian product and sums volumes. Each k,x pair shares one tube per plan over all friction and unloading values. Stress is separately affine in μ and κ, so the four corners of each such rectangle suffice. Each gain subtracts the baseline upper energy from the plan lower energy in that cell before rounding. Relative gain divides by the positive baseline upper energy.

The baseline injects 83/4 kg/s at 60 °C with no drawdown. The active plan draws down 4 MPa and injects 49, 47, 46, 41 and 34 kg/s in five 730-day stages at 60 °C. The balanced plan starts drawdown with one day of zero injection, then uses 41, 39, 37, 35 and 33 kg/s with the same later switch days. Its last two temperatures are 65 and 70 °C.

The balanced plan checks R ≤ 0 at all nodes and outward jumps. The controls are fixed in advance. No sensor feedback is needed for these lower bounds. At the adverse corner the faster 22 kg/s baseline breaches. The active taper beats both 39 kg/s with drawdown and the warmer version of the same taper there.

## Upper bounds for arbitrary operation

Admissible controls may vary measurably with time or past state. They must yield an absolutely continuous solution of the balances with u,q,v ≥ 0, the stated d and J ranges and the pressure, temperature and slip limits. The upper proof allows stress equal to zero. It uses no rate grid, monotone drawdown rule or prescribed switch times.

Flow signs and the fracture ceiling give −4 ≤ P ≤ R ≤ 12. The fault balance points inward at −4. Heat capacities are then positive. At the faces of [60,190]³ all thermal derivatives point inward or vanish. Set m = 1 + 35μ − 96/5 and s = 1/100 + μκ. The required slack m − μF − sD ≥ 0 gives F ≤ m/μ and D ≤ Dmax = (m + 4μ)/s.

The elementary budget adds 2000·130, 2000·45, Cr Dmax, 3650 r Dmax, 3650 c(l+lf)4(H−A) and c(3000+1000+1500)4(H−A) MWh of heat. These cover both cooled fluid zones, rock, recharge, brine and possible loss of stored water. Dropping outward leakage and pump cost only enlarges this ceiling. Convert the exact sum before rounding.

For the tighter bound, multiply the pressure balances by R, P and F. With W = (3000R² + 1000P² + 1500F²)/2 the resulting identity is

```
uI + vd = W' + u²/gi + q²/gr + v²/gw + g(R−F)² + lR² + lf F².
```

W starts at zero and ends nonnegative. The three flow squares therefore give an integrated lower bound on pumping before multiplication by w. This replacement need not hold at each instant. Increasing gi to its value at J = 70 °C further reduces this cost.

Let V be the dot product of a continuous piecewise affine vector y with the eight stores below. Their order matches the multiplier table. The extra square terms sharpen the bound. For example, (Cf a²/2)' = a(Cf a)' − c a² Mf'/2.

```
(Cf a, Cp z, Cr t, 3000R, 1000P, 1500F, Cf a²/2, Cp z²/2)
G = ηQ − w(u²/gi + q²/gr + v²/gw) + V' + ν(m − μF − sD)
∫N ≤ V(0) + sup(−V(end)) + ∫sup G
```

The checker takes signed integers over 2³² for y and nonnegative values on that grid for ν. Each interval has its own two ν endpoints. For fixed state and controls G is affine in time between knots. Bounding both endpoint maxima and integrating their chord is valid even across derivative jumps. Terminal quadratics use both endpoints and any interior stationary point.

For fixed X,Y substitute P = v/gw − d and R = P + q/gr. Allow either direction of reservoir leakage. Each resulting branch separates into three concave flow quadratics and affine terms in d, J, F and D, with an extra breakpoint at F = 0. Maximising A₁ f − w f²/g over f ≥ 0 gives g[A₁]+²/(4w). All other extremes occur at the stated endpoints or breakpoint.

The verifier derives these terms from the stores. It also recovers the flow quadratics by evaluating the original balance expressions at 0 and ±1 at a test temperature pair per endpoint. That comparison detects algebra errors. The global proof uses interval bounds over the entire X,Y domain.

For the uniform bound, replace μ by its maximum and κ by its minimum. Safe states have positive effective compression because shear exceeds cohesion. These replacements preserve nonnegative slack. Nonnegative rock weights permit the largest recharge. Injector conductance takes the largest k. Reservoir conductance may take either k endpoint.

In particular, the maximised reservoir term is [Ag+B]+²/(4wg) for coefficients independent of g. It is convex for g > 0, since it is the supremum over f ≥ 0 of affine functions g(Af − wf²) + Bf. The checker includes both endpoints separately in every leakage branch. This proves a common ceiling without assuming that energy increases with k.

For X in [60,190] and Y in [145,190], the checker bisects rectangles. It propagates intervals for value, first derivative and half the second derivative in each axis using 42 fractional bits. Products use all signed extrema. Lower endpoints round down and upper endpoints round up. Reciprocals require positive lower endpoints. The generator uses 44 fractional bits.

If a branch has second derivative at least −K on an axis, adding K times the squared coordinate divided by two makes it convex there. Its maximum exceeds the larger endpoint by at most K times the squared width divided by eight. The positive part squared is continuously differentiable with bounded one-sided curvature. The same bound holds for maxima of these branches.

Apply the two axis bounds in succession and add their errors to the largest corner value. A child can reuse a parent curvature bound with its own widths. Every rectangle must close under the submitted bound. The verifier rejects an endpoint bound more than 1/10 MWh per day above its best evaluated corner. No optimality of the proposed weights is required.

The adverse corner belongs to the box, so its ceiling limits what any plan can guarantee in the worst case. The uniform ceiling limits each individual realisation. Certificate 4 checks both ratios against certificate 3 and separately verifies the same schedules at three points. A tuned plan at one point carries no guarantee elsewhere.

## Reproduction and fault tests

All rational strings must be reduced. JSON numbers must be integers. The checker rejects alternate serialisations, changed plant constants and missing fields. It derives all claims before acceptance. The hints came from an earlier numerical search. Only their integer proposals enter this release. Neither the search nor its accuracy is an assumption of the proof.

The test suite changes 242 bodies, corrupts 24 envelopes, alters six generator calculations and injects nine verifier faults. It tests wrong pins and recalculated hashes separately. A damaged envelope must fail decoding or authentication. A re-signed body must reach a failed proof obligation. Unrelated exceptions do not count.

Eight verifier faults must break a known valid proof. A ninth removes a stress check. Both readers receive the same forged fixture with a temporary matching pin. Only the damaged reader may accept it. Tests run in memory and leave the release pins intact. The release runner compares three modes and checks every file other than the checksum list itself.
