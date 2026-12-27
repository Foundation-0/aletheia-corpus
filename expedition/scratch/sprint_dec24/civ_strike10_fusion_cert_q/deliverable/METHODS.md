# How FusionCert-Q proves recovery and wall contact

The verifier checks a continuous-time model of vertical plasma motion. A proof divides time into steps and bounds the motion throughout each step. The controller receives continuous feedback. The step sizes do not specify a sampling period.

## Plant and units

Write the state as $y=(z,w,x)^T$. Positive $z$ points toward the upper wall. All three coordinates have units of metres. The current coordinates use fixed positive conversion factors. With poloidal field coil current $I_c$ and a passive vessel current $I_w$, define $x=k_c I_c$ and $w=x+k_w I_w$. The vessel coordinate $w$ is the net field expressed as a displacement.

```text
z' = g (z + w) + d
w' = (x - w) / T
x' = -x / C + u
|u| <= U = 3/2 m/s             |z| < G = 3/10 m
```

For a coil with constant inductance and resistance, $C=L_c/R_c$ and $u=k_c V_c/L_c$. Thus the supply bound corresponds to $|V_c|\le U L_c/k_c$. Absolute volts and amperes require a calibration. The wall model implies $k_w I_w'=-k_w I_w/T-x'$. The induced current initially opposes a change in coil current. At constant coil current the shielding decays.

The open-loop eigenvalues are $g,-1/T,-1/C$. Positive $g$ represents the unstable vertical mode. The model supplies this rate directly. It has no equilibrium calculation of a magnetic decay index. The vessel filters the coil field. Feedback from moving plasma into vessel currents and reciprocal coil loading are omitted.

The only supply nonlinearity is hard voltage clipping. The recovery law also switches modes. There is no nonlinear inductance law, current ceiling, delay, sensor error or sampled controller. The initial state for every displacement claim is $(z_0,0,0)$. An imposed displacement stands in for a disturbance. The proof does not model its formation.

For physical context, the [DOE review of vertical control](https://science.osti.gov/-/media/fes/pdf/program-news/Transients_Report.pdf#page=138) discusses growth rates and actuator limits. The study parameters are illustrative. The proof cannot predict two-dimensional free-boundary magnetohydrodynamics, halo currents, thermal quench or forces on the vessel.

## Quantifiers

The coil time $C$ is 1 s. The box allows $36/5\le g\le44/5$ per second, $3/25\le T\le9/50$ s and any measurable $|d(t)|\le D=3/400$ m/s. The invariant sets and recovery controller apply throughout this box. The comparisons also allow measurable changes of $g,T$ within these bounds in the stated equations.

The following cases use constants for the entire trajectory. Only the nominal case enters the unlimited comparison. The corner names identify the chosen triples and imply no ordering of baseline thresholds between them.

| Case | $g$ per second | $T$ in seconds | $d$ in m/s | Safe intervals | Safe steps | Escape steps |
| --- | --- | --- | --- | --- | --- | --- |
| Adverse | 44/5 | 9/50 | 3/400 | 35 | 2013 | 118 |
| Nominal | 8 | 3/20 | 0 | 53 | 3613 | 127 |
| Favorable | 36/5 | 3/25 | -3/400 | 97 | 7863 | 136 |

## Linear comparison

Let $A$ be the open-loop matrix above, $B=(0,0,1)^T$ and $e=(1,0,0)^T$. Write $K=(257213/1000,4627/40,19769/500)$. The baseline applies $u=-\mathrm{clip}(Ky,-U,U)$. The unlimited comparison uses $u=-Ky$ and $d=0$.

The certificate gives the symmetric Riccati matrix $S$, state cost $Q$ and input cost $R=1$. The checker tests both matrices for positive definiteness by all three leading principal minors and verifies

$$
RK=B^TS,\qquad A^TS+SA-SBR^{-1}B^TS+Q=0,
\qquad Q+K^TRK-(9/2)S\succ0.
$$

For $V=y^TSy$, completing the square gives $y^TQy+Ru^2+V'=R(u+Ky)^2$. Hence the unlimited law is optimal for this cost. Any finite-cost competitor has a sequence of times with $y$ tending to zero, so integration along that sequence bounds its cost below by $V(0)$. Under the unlimited law $V'\le-(9/2)V$.

The first 60 steps cover $15/32$ s. The checker bounds $|z|$ on each and checks all eight corners of the final box against $V\le399/1000000$. Thereafter $z^2\le V e^TS^{-1}e$. The combined peak bound is $527/10000$ m. The energy decay does not imply monotone displacement.

With clipping, the initial demand exceeds the limit in magnitude by $219713/25000$ m/s. Every step through $973005/1048576$ s stays strictly inside the walls. At that time the unstable projection already exceeds its positive escape bound. Step 150 ends at $981197/1048576$ s with $z\ge G$ in the continued equations.

Since $|x|,|w|\le CU$ from zero currents, $z'\ge-gCU$ while $z\ge0$ on the last step. The starting lower bound exceeds $gCU$ times its duration. The first contact is therefore positive and lies in $(927/1000,117/125]$ s. Continuing the equations across the boundary is only a way to prove contact.

## Invariance with clipped voltage

For a symmetric positive definite shape $P$, write $V_P=y^TPy$. The maximum squared value of a row $F$ on $V_P\le1$ is $FP^{-1}F^T$, by Cauchy-Schwarz. The checker evaluates this ratio by cofactors and determinant. The wall test requires a strict gap. For the auxiliary row $H$ the maximum must be at most $U^2$.

Inside the set, the clipped command lies between $-Ky$ and $-Hy$. This holds for both signs of saturation since $|Hy|\le U$. For each row $F$ in $\{K,H\}$, put $M=A-BF$, $p=Pe$. With decay $a$ and drift $b$, the checker requires $0<b<a$ and

$$
-(M^TP+PM+aP+(D^2/b)pp^T)\succ0.
$$

The inequality $2d p^Ty\le (D^2/b)(p^Ty)^2+b$ gives $V_P'\le-aV_P+b$. For a fixed case take $D=|d|$. The derivative is affine in the command, and the matrix test is affine in $g$ and $1/T$. Checking both rows at all four box vertices covers the clipped law throughout the box.

The derivative points strictly inward at level 1. Integration gives $V_P(t)\le b/a+(V_P(0)-b/a)\exp(-at)$. A persistent input gives a limiting upper bound of $b/a$. With zero input the same matrix test gives exponential decay to zero.

For the baseline $a=1/2$, $b=1/5$. At the certified axis radius $327/25000$ m the level margin is $1-P_{11}(327/25000)^2=103613701/62500000000$. The squared voltage margin for the auxiliary row is $1517821318527/4357241146214500$. The peak bound is $389/10000$ m and the limiting level is at most $2/5$.

## What a bracket proves

For constant parameters let $r=(1,\alpha,\beta)$ with $\alpha=gT/(1+gT)$ and $\beta=\alpha/[T(g+1/C)]$. The checker verifies $rA=gr$. For $q=ry$,

$$
q'=gq+\beta u+d,\qquad
q_+=(\beta U-d)/g,\qquad q_-=(-\beta U-d)/g.
$$

If $q>q_+$ then $q'\ge g(q-q_+)$. If $q<q_-$ then $q'\le g(q-q_-)$. Either strict excess grows at least exponentially in magnitude for every admissible voltage. The two current coordinates stay bounded, so $z$ reaches a wall in finite time. Equality alone gives no escape proof.

The positive ceiling is $5/66$ m in the nominal case and $3252519/55711040$ m in the adverse case. At the favorable start $31/625$ m, the regression control proves $q<-890447/9170880$ m at the end of its schedule. This negative escape rules out the proposed safe start.

Define the threshold as the supremum of radii for which every start from zero through that positive radius avoids contact forever. An invariant ellipsoid covers the first part. Contiguous closed intervals then cover through the safe endpoint. Each tube avoids both walls and ends inside the case's own invariant set. Each failure proof checks one start against the strict escape test.

Strict inward motion gives interior entry after a further positive time. Continuous dependence and the strict finite-time wall margin extend safety slightly beyond the safe endpoint. The threshold therefore lies in $(z_{safe},z_{escape}]$. This argument makes no claim about all larger starts or a unique separating surface in three dimensions.

## Recovery and handover

The controller starts in baseline mode if its invariant set contains the initial state. Otherwise it applies full voltage opposite the initial displacement until entering the capture ellipsoid, skipping this phase if already inside. In capture it uses the clipped row $(300,156,112)$. Upon baseline set membership during capture it switches permanently to the baseline.

For a positive start under $u=-U$, $x$ decreases from zero and $w$ follows it from above. The smallest $T$ gives the lowest $w$ and the largest $T$ gives the highest. This follows from scalar comparison since $x-w\le0$. Negative starts follow by reversing the signs of state, drive and disturbance.

Let $Z$ start at $21/400$ m with the largest growth, slowest vessel and $d=D$. On each step the checker proves $Z_{start}+w_{slow,end}>0$. Thus $Z$ increases throughout the step. At $z=Z$ every admissible derivative is at most $Z'$ since $w\le w_{slow}$ and $Z+w_{slow}>0$. This proves the upper bound up to entry.

The proof has 72 strips of duration $1/256$ s. Each uses the fast end and slow start to bound $w$, and the end and start to bound $x$. The upper edge $E(w)$ interpolates the two positive heights in the file. The strip $E(w)-\text{depth}\le z\le E(w)$ lies inside capture by convexity and the eight vertex tests.

The first strip includes zero height. At a step boundary the new lower edge is at most the old upper edge throughout the shared range of $w$, checked at both ends by affinity. Until entry, continuity keeps the trajectory above the positive upper edge. It cannot cross zero or avoid entry once $Z$ is below both final heights. This occurs by $9/32$ s.

Write $P_o,P_i$ for capture and baseline shapes. Capture has $a=1$, $b=1/100$. The checker tests $P_o-(107/10000)P_i\succ0$, so the outer level $107/10000$ implies baseline membership. For $s=8-9/32$, the following upper bound proves handover by 8 s.

$$
1/100+(99/100)\left(\sum_{k=0}^{25}s^k/k!\right)^{-1}\le107/10000.
$$

The reciprocal overestimates $\exp(-s)$ because omitted terms are positive. The full-drive comparison and both ellipsoids bound $|z|$ by $59/200$ m. The safe radius uses $4874716/5420865$ of the adverse ceiling. The joint check compares it to each proved failure using $z_{new}/z_{escape}-1$.

## Continuous-time enclosure arithmetic

The generator uses a grid of spacing $2^{-88}$ to search for schedules. Its rounding allowances do not enter the proof. The independent checker uses exact fractions and integer grid units of $2^{-100}$. It stores a centre, signed generator vectors with independent coefficients in $[-1,1]$, and componentwise error radii. Row ranges add absolute generator projections and the box support.

A word with exponent $j$ covers $h=2^{-j}$ seconds. Mode L uses the linear closed loop. Mode P requires $Ky\ge U$ and sets $u=-U$. Mode N requires $Ky\le-U$ and sets $u=U$. Only the unlimited comparison skips the L clipping test. Mode M allows the command to cross either clipping boundary.

For a fixed mode augment the state by $(u,1)$ so a constant matrix $M$ includes the drive and disturbance. Use weights $v=(1,2,6,4,4)$, vector norm $\max_i |y_i|/v_i$ on the augmented state and the associated maximum weighted row sum. With $s=h\|M\|$, the remainder after order $n$ is bounded by

$$
R_n(s)=\frac{s^{n+1}}{(n+1)!}\frac{n+2}{n+2-s},\qquad 0\le s<n+2.
$$

Successive omitted terms have ratio at most $s/(n+2)$. Endpoint propagation uses order 30. Entry $(i,j)$ has tail at most $R_{30}v_i/v_j$. The checker rounds the maximum up, adds a grid unit for coefficient rounding, and applies the resulting errors to the centre, every generator and the box. It allows one unit per truncated vector image.

For each watched row $f$ the checker bounds its order 14 series over the whole step. Factoring out $t/h$ from the change leaves the first coefficient plus higher terms bounded in absolute value. The tail uses $R_{14}\sum_i |f_i|v_i$ times the largest augmented coordinate magnitude, since every weight is at least one. Each rounded coefficient gets a grid unit of error.

The hull of zero and the resulting change interval covers every $0\le t\le h$. This validates mode assumptions and wall margins between endpoints. Agreement of the mode with the clipped law throughout a step and uniqueness of solutions justify using that mode's endpoint map.

For M steps let $m$ bound initial component magnitudes and $f=(|d|,0,U)^T$. A travel vector $l$ must satisfy $h(|A|(m+l)+f)\le l$ componentwise. Successive integration stays inside this box and converges for the Lipschitz clipped field. The checker then bounds $(Ky)'=KAy+K_zd+K_xu$, including the change $|KA|l$.

Three rounds of clipping refine the voltage interval, starting at $[-U,U]$. The midpoint gives a constant-drive map. For half-width $r$, the residual input is bounded by $r$. The impulse response $\exp(At)B$ is nonnegative since the off-diagonal entries of $A$ are nonnegative. Its coil component lies in $[0,1]$.

The checker assigns the unfiltered coil integral to a generator of radius $rh$. The other components get the integrated response times $r$ as box error. For the coil the remaining error is bounded by $r$ times the difference between $h$ and its integrated response. The constant-input column encloses these integrals with outward rounding.

## Binding and audit

The checker accepts ASCII JSON with unique decoded keys and string leaves. Rational numerators and positive denominators have at most 60 digits each and must be in reduced canonical form. The input cap is one MiB, nesting depth 12, list length 400 and schedule length 400 words with at most 48 mixed steps.

A fixed study definition covers the model, policy, initial currents, physical inputs, claims and replay lengths. Each bracket lists its safe durations in interval order followed by the escape duration. Disabling trusted digests leaves the definition and mathematics intact. The checker recomputes the statement checksum from sorted compact JSON.

The joint check matches gains, hardware, nominal data, disturbance signs, box endpoints, failure values and handover shape. Five tests generate forgeries from altered copies of the engine. A crash or unexpected rejection class fails the suite. The manifest covers the shipped bytes. It requires a trusted copy for comparison and supplies no signature.
