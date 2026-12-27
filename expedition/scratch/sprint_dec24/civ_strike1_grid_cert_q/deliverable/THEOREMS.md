# Exact certificates for saturated inverter transients

## Meaning of the claims

Time is in seconds, unwrapped angles in electrical radians and speeds in rad/s
relative to nominal. Divide speed by \(2\pi\) for frequency deviation in Hz.
Electrical quantities are per unit on a common base. The experiments use
continuous virtual swing dynamics, fixed internal voltage magnitudes, static
network algebra and instantaneous switching without state resets. Each proof
starts from a certified pre-fault synchronous state. The network proofs also
cover the entire small initial box in each file.

Safety means remaining inside the stated angle and speed corridor at all times
and converging after clearing to the specified synchronous equilibrium in the
chosen coordinates. Define CCT as the supremum of durations T for which every
clearing time in [0,T] is safe. A single failed clearing time bounds this
quantity above, even if later windows of safety exist. Strict interior capture
and strict transient margins extend safety at the right endpoint to some open
neighborhood by continuous dependence. Hence the lower bounds below are strict.

| Model | Certified clearing times | Failure witness | Post-fault conclusion |
|---|---|---|---|
| Droop | [0,111/1000] | 14/125 | Return, or a full slip by 189/125 for the witness |
| Angle reserve and extra damping | [0,93/500] | 187/1000 | Return, or a full slip by 1567/1000 for the witness |
| Four buses | [0,3/50] | none sought | Contraction rate at least 4 per second |
| Nine buses | [0,3/50] | none sought | Contraction rate at least 4 per second |

## Validated flow theorem

Suppose a box B and signed time-independent vector field f satisfy
\(X+[0,h]f(B)\subseteq B\). For each initial state in X, the Picard integral
operator maps continuous B-valued paths on [0,h] into themselves. These fields
are locally Lipschitz, including at continuous piecewise linear joins and hard
current limits. A Lipschitz constant L exists on B. The nth iterate has
Lipschitz constant bounded by \((hL)^n/n!\) in the uniform norm, eventually
strictly below one. Its unique fixed point is also fixed by the original
operator, since the operators commute. This proves existence, uniqueness and
enclosure without requiring a one-step contraction of the physical field.

Each step contains its duration, method, B and next box Y. Box coordinates
are integer endpoints divided by \(2^{60}\). The checker starts at the supplied
initial box and requires the following enclosure to lie inside Y.

* On a range step use \(X+h f(B)\). This is the integral mean bound, valid
  through any kink. No differentiability beyond continuity is needed for it.
* On a series step prove one analytic branch valid on B, including any endpoint
  where the formula agrees. Use that branch throughout. For normalized time
  \(u=t/h\), let \(a_k(x)\) be the kth power coefficient of the solution
  from x. Compute \(a_{k+1}=h[f(a)]_k/(k+1)\). For phase p, differentiating
  \(z=\exp(ip)\) yields \(k z_k=i\sum_{j=1}^k j p_j z_{k-j}\).
  The endpoint lies in \(\sum_{k=0}^9 a_k(X)+a_{10}(B)\) by coordinatewise
  Taylor remainder. Each tenth derivative is evaluated at some intermediate
  state in B. No series coefficient computed by the generator is trusted.

The checker rounds interval endpoints outwards on a \(2^{-108}\) grid.
At a phase midpoint with magnitude at most 8 it evaluates through degree 72.
The error is at most \(8^{73}/73!<2^{-108}\). For midpoint uncertainty r,
add the derivative upper magnitude times r plus \(r^2/2\), then intersect
with [-1,1]. Larger phases fail closed. The synthesizer uses separate
72-bit fractional midpoint-radius arithmetic and angle doubling.
Induction through the recorded boxes proves the full trajectory enclosures.

## Single inverter and the controller comparison

Let d be inverter angle and w its speed. The equations are
\[
 \dot d=w,\qquad M\dot w=P-\sigma(w)-\psi(d)-p_e(d),
 \qquad M=1/100,\quad P=4/5.
\]
For a unit-voltage lossless tie of strength B=2, the unconstrained current
magnitude is \(2B|\sin(d/2)|\). Radial clipping at \(I=6/5\) gives
\[
 p_e(d)=\operatorname{clip}(2B\sin(d/2),-I,I)\cos(d/2).
\]
The fault is a complete transfer interruption, \(p_e=0\), followed by
restoration of the same tie. This specifies the active-power fault model.
It assumes current-limited operation during the interruption and does not
resolve the short-circuit electromagnetic transient. The active-power
command always lies between \(-6/5\) and \(6/5\). The transfer formula
bounds both tie current and electrical power under the unit-voltage convention.

The baseline has \(\psi=0\) and \(\sigma=\operatorname{clip}(w/25,-2/5,2)\).
The improved law uses
\[
 \psi(d)=\operatorname{clip}\big((2/5)(d-13/20),0,8/25\big),
 \qquad \sigma(w)=\operatorname{clip}\big(
 w/25+\operatorname{sign}(w)(|w|-2)_+/100,-2/5,42/25\big).
\]
The extra speed gain begins at 2 rad/s. The angle reserve begins just past
the positive current kink. It uses an unwrapped angle relative to the reference.
The upper damping clip leaves 8/25 for the angle term. Monotonicity and
endpoint budgets prove the command ceiling for arbitrary input values.

Both laws agree near the equilibrium \(d_*=\arcsin(2/5),w=0\). A sign
change in the initial interval on the increasing branch verifies this root.
The command and tie are unclipped there. The characteristic polynomial is
\(\lambda^2+4\lambda+40\sqrt{21}\), giving
\[
  \lambda=-2\ \pm i\sqrt{40\sqrt{21}-4}.
\]
The damping ratio is \(2/\sqrt{40\sqrt{21}}\), about 0.148. This local
result coexists with a verified slip following the 112 ms baseline fault.

### Strict Lyapunov theorem

Use \(g=p_e+\psi-P\), \(s=|\sin(d/2)|\) and the potential
\[
 W(d)=
 \begin{cases}
 2Bs^2 & 2Bs\le I\\
 2Is-I^2/(2B) & 2Bs\ge I
 \end{cases}
 -Pd+\int_0^d\psi(v)\,dv .
\]
The pieces meet with \(W'=g\). For the redesign the added integral vanishes
up to 13/20, equals \((d-13/20)^2/5\) through 29/20 and then equals
\((8/25)(d-21/20)\). Define
\[
 V=W+Mw^2/2+\epsilon w g,\qquad \epsilon=1/100000 .
\]
Restrict to \(-1\le d\le r,\ |w|\le12,\ V\le C\), with
\((r,C)=(167/100,83/1000)\) or \((231/100,1953/5000)\), respectively.
The safety corridor uses \(|d|<5/2,\ |w|<12\).

On the negative branch g is negative. On the initial positive branch
\(2\sin d\) increases through P before clipping. On the clipped branch
\(I\cos(d/2)\) decreases. Its value at the right face exceeds P for droop.
For the redesign it exceeds P through 29/20 and exceeds \(P-8/25\)
thereafter through r. Thus W has exactly one minimum in the box.
The checker bounds the face values below by \(W-9\epsilon^2/(2M)\)
by completing the square, since \(|g|\le3\). On the speed faces use
\(W(d_*)+72M-36\epsilon\). All four bounds exceed C.

The sector \(1/30\le\sigma(w)/w\le1/20\) holds for nonzero speeds in the box,
as checked at knots and endpoints. Also \(|g'|\le12/5\) on either side of
every join. Differentiating and using \(2|g\sigma|\le g^2+\sigma^2\) yields
\[
 D^+ V\le
 -\big[1/30-\epsilon(12/5+(1/20)^2/(2M))\big]w^2
 -\epsilon g^2/(2M).
\]
Both one-sided derivatives satisfy this bound. The bracket is positive.
Consequently V decreases strictly on the level boundary and away from
the unique equilibrium. Compactness and this strict bound give convergence.
These are certified inner regions of attraction.

For every baseline point the increase in V is bounded above by
\((8/25)(167/100-21/20+12\epsilon)\), less than the increase in C.
The baseline region is therefore inside the improved region. The improved
region contains an open neighborhood of (2,0) outside the baseline box.
This proves strict area growth of the certified regions.

### Why the whole clearing interval is covered

On fault, acceleration at w=0 is strictly positive since \(P>\sup\psi\).
The fault trajectory from the equilibrium has w positive after time zero.
The latest safe run maintains positive post-fault speed up to its checked
endpoint \((d_e,w_e)\), with \(d_*<d_{\rm clear}<d_e<r\).
Its energy bound includes the full terminal box and is strictly below C.

Consider an earlier positive clearing time. While speed is positive, use
d as the independent variable. At equal d and w the post-fault derivative
\(dw/dd\) is smaller than the fault derivative by \(p_e/(Mw)>0\).
Thus the earlier run lies below the fault speed graph up to the later
switch angle and then below the later post-fault speed graph by uniqueness.
It inherits the transient corridor bounds. If it reaches \(d_e\), then
\(0\le w\le w_e\) there and V increases with w. If it turns earlier, its
energy is \(W(d_{\rm turn})\le W(d_e)\). A positive-speed path confined
below \(d_e\) cannot stall asymptotically at a larger angle than \(d_*\),
since g then has a strictly positive lower bound after clearing.
Both cases give capture. Clearing at zero leaves the equilibrium unchanged.

For each failed case the checker proves forward post-fault motion and a
final lower angle above 67/10, with speed above 10. The barrier exceeds
the initial upper angle by more than \(2(355/113)>2\pi\).
The sine test at 355/113 verifies the pi bound. Continuity forces a full
forward slip and prior exit from the safety corridor. The times in the
table are upper bounds from fault inception, not estimates of first passage.
No perpetual rotation claim is needed.

The actual redesigned CCT divided by baseline CCT exceeds
\((93/500)/(14/125)=93/56\). The guaranteed gain exceeds \(925/14\) percent.
Comparing just the two safe endpoints gives \(62/37\), a different statistic.

## Multi-inverter networks

Both systems have three GFM internal sources and no synchronous machines.
All use \(M=3/250,\ D=6/25\), setpoints (179/250,163/100,17/20) and
droop with command clipped to [-4,4]. The four-bus mesh grounds bus 2 then
opens branch 2 to 3. The WSCC-style nine-bus variant grounds bus 7 then
opens branch 5 to 7. Each grounded bus models a balanced zero-voltage fault.
The modified reactances, constant admittance loads and voltage magnitudes
are specified in the raw grids. The nine-bus case is an inverter adaptation.

Stamp each series admittance \(1/(r+ix)\), shunt charging at each end and
load shunts. Connect each internal source through its reactance. Fix faulted
voltage to zero, retaining incident diagonal terms at other buses. Solve
the remaining passive current balance for three independent internal unit
excitations. The resulting internal currents are the columns of Y.
The generator uses complex Schur elimination, the checker real block solves.
The current ceiling 8 on the common base is inactive by the verified row
bounds \(\sum_j (|\Re Y_{ij}|+|\Im Y_{ij}|)E_j<8\) in each topology.
The separate ceiling 4 limits the controller command.

Use relative angles \(d_i=\delta_i-\delta_0\) for i=1,2 and all three speeds.
Here \(d_0=0,\ \dot d_i=w_i-w_0\). In each swing equation the export is
\[
 p_i=\sum_j E_i E_j [\Re Y_{ij}\cos(d_i-d_j)+\Im Y_{ij}\sin(d_i-d_j)] .
\]
The uniform phase mode has been removed. At a synchronous equilibrium the
three speeds agree and can be nonzero. For the pre-fault box X the checker
forms an exact inverse R of a midpoint Jacobian. With c the box midpoint it
checks \(c-Rf(c)+(I-RJ(X))(X-c)\subseteq X\) and an infinity norm below
one for \(I-RJ(X)\). The contraction mapping theorem gives the initial root.

### Post-fault metric and damping

The stored invertible matrix W and rational centre c define
\(V=\|W(x-c)\|_2^2\). The outer level is 30. A smaller positive level
\(\rho<30\) gives the terminal target at the end of the explicit post-fault
tube. Project a linear functional a from level L with radius
\(\sqrt L\,\|a W^{-1}\|_2\). The checker verifies inner coordinate radii
and rounds outer projections upward, including angle differences.
The outer box ensures every pairwise angle difference is below 3/2 in
magnitude, every absolute speed below 8 and all droop branches linear.

For each directed link bound the derivative contribution
\((g\sin d-b\cos d)/M_i\), with g and b including voltage products.
Use the midpoint derivative and a quadratic remainder bounded using
\(|g|+|b|\), intersected with the global amplitude bound
\(\sqrt{g^2+b^2}\) before mass scaling. The Jacobian depends affinely on
six such scalar values. At every one of the 64 vertices, exact positive
Schur pivots prove, for \(A=WJW^{-1}\),
\[
 -(A+A^T)-2\lambda I\succ0,\qquad \lambda=4.
\]
Convexity extends the bound to the entire ellipsoid. The checker requires
\(\|W f(c)\|^2<\lambda^2\rho\). Integration along the segment from c gives
\[
 \dot V\le -2\lambda V+2\sqrt V\|W f(c)\|<0
 \quad\text{on both level boundaries.}
\]
The same Jacobian bound contracts distances between solutions at least as
fast as \(e^{-\lambda t}\). Each positive-time flow map contracts the closed
invariant ellipsoid. Its unique fixed point is fixed by all commuting flow
maps, hence is an equilibrium. The linearized real parts there are strictly
below -4 per second. Every fault-on box is inside the outer ellipsoid,
which covers the continuum of switching times. For the 60 ms switch the
additional 40 post-fault steps end inside the inner ellipsoid.

## Scope

These are model certificates. They cover a single specified switching sequence,
constant parameters, an ideal angle reference for the single inverter and no
measurement delay. The models omit switching electronics, current-loop dynamics,
relay timing, thermal limits, DC-link depletion, stochastic injections and
subsequent contingencies. They establish neither a general controller ranking
nor field readiness. No upper network CCT, network controller gain or exact
basin boundary is claimed.
