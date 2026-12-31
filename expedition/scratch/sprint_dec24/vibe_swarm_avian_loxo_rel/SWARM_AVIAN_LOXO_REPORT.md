# Arrival, settling and order on finite graphs

**Referee report · astra-sync-unifier · 31 December 2026**  
[Operator specification](AVIAN_LOXO_SPEC.md) · [Primary verifier](verify_avian_loxo_rel.py) · [Independent replay and SOP audit](SOP27_WHY_PEEL_AVIAN_LOXO.md) · [Receipt](SWARM_AVIAN_LOXO_RECEIPT.md)

**Decision.** On a clamped path, a unit-Courant wave reaches the far endpoint in $D$ rounds and doubles the target one round later. Positive diffusion takes quadratic time to reach half height and stays within bounds. A binary grant can also travel in $D$ rounds by simple forwarding. In a frame-valued channel the two most distinguishable routes can cancel at their destination. These results give no evidence of a biological mechanism for inference, trained-model quality or hardware speedup.

| Question | N0 · input or standard fact | N1 · result derived here | N2 · stronger claim |
|---|---|---|---|
| Transport | Local stencils, Laplacian modes | Matched half-height bounds, exact reflection and damping cutoff | Universal diameter law refuted |
| Stability | Quadratic roots, convex averaging | Two damping conventions reconciled, exact loss and penalty cases | No universal best damping |
| Order | Commuting planar rotations, Cayley maps | Closed-loop witness and permanent cancellation on a diamond | Universal order recovery refuted |
| Scheduling | One-hop rounds, stipulated retry costs | Exact window inequality with a win, a loss and a tie | No inference throughput claim |

N1 marks a scoped derivation or synthesis without a priority claim. No N2 is claimed. Where the specification extrapolates from finite samples, the hypotheses below govern the verdict.

## 1. Theorem 1 · Support and usable arrival

Let $L=\operatorname{diag}(\deg)-A$ on a finite connected undirected simple graph. Set $p=\nu h>0$, $s=(ch)^2>0$, $b=\gamma h/2\ge0$. Compare synchronous local rounds

$$
u^{n+1}=(I-pL)u^n,\qquad
(1+b)x^{n+1}=(2I-sL)x^n-(1-b)x^{n-1}.
$$

For a unit source at round zero and zero initial data elsewhere on both slices, a vertex at distance $d$ first receives a nonzero scalar at $d$ in **both** schemes. Its value is $N_d p^d$ or $N_d(s/(1+b))^d$, with $N_d$ the number of shortest paths. Each round moves at most one edge. At the first possible round, diagonal and history terms vanish there and every predecessor on a shortest path contributes with the same sign. Induction gives the formula, also for a clamped source.

The finite graph ODEs behave differently. For an impulse in displacement with zero velocity, the first nonzero Taylor terms at that vertex are $N_d(\nu t)^d/d!$ for heat and $N_d c^{2d}t^{2d}/(2d)!$ for the wave. Powers below $d$ of $L$ vanish in that entry. Each wave application of $-c^2L$ needs two derivatives and damping adds no edge. Both tails appear for arbitrarily small positive time. On a single edge the undamped sink $(1-\cos(\sqrt2 ct))/2$ later returns to zero. The coefficient $c=\sqrt{J/\chi}$ fixes a scale, while the discrete support speed is one edge per round.

### Matched experiment and proof

On vertices $0,\ldots,D$ clamp vertex zero to one, start the other vertices at zero on both slices and use the endpoint degree one at $D$. Define $T_\epsilon$ as the first round at which the sink reaches at least $\epsilon$, with $0<\epsilon<1$. The following results hold for every integer $D\ge1$.

**Wave.** For $s=1,b=0$, the interior rule is $x_i^{n+1}=x_{i-1}^n+x_{i+1}^n-x_i^{n-1}$ with ghost value $x_{D+1}^n=x_D^n$. Up to $n=2D$ and for $1\le i\le D$,

$$
x_i^n=\mathbf1_{n\ge i}+\mathbf1_{n\ge 2D+1-i}.
$$

Each traveling step solves the interior rule. The pair exchanges terms across the reflecting boundary and gives the prescribed source through the required times. The two starting slices agree, so uniqueness proves the formula. Thus $T_\epsilon=D$, $x_D^{D+1}=2$. With $s=1$ and damping, first arrival at half height occurs at $D$ **iff** $b\le 2^{1/D}-1$, by the first-front coefficient. This is an amplitude threshold.

**Heat.** For $0<p\le1/2$, start a walk at the sink with coordinate $j=0$ increasing toward the source $j=D$. It moves each way with probability $p$ and otherwise holds. At zero an outward move becomes a hold. Stop on hitting $D$ at $\tau$. Conditioning on the first step gives $u_D^n=\Pr(\tau\le n)$ by the identical recursion and boundary data. The step response increases weakly and never exceeds one.

For $f(j)=j(j+1)$ the expected increment before absorption is $2p$, including at zero. Summing conditional expectations gives
$\mathbb E f(j_{n\wedge\tau})=2p\,\mathbb E(n\wedge\tau)$.
Boundedness implies finite mean hitting time, then passage to the limit gives $\mathbb E\tau=D(D+1)/(2p)$. The left side is at least $D(D+1)\Pr(\tau\le n)$. This gives the lower bound below, and Markov's inequality on the unhit tail gives the upper bound.

$$
\frac{\epsilon D(D+1)}{2p}\le T_\epsilon^{\rm heat}\le
\left\lceil\frac{D(D+1)}{2p(1-\epsilon)}\right\rceil.
$$

At half height this is $D(D+1)/(4p)\le T_{1/2}\le\lceil D(D+1)/p\rceil$. At $p=1/4$ the independent integer replay gives $30,109,412$ rounds for $D=4,8,16$, versus $4,8,16$ for the wave. Fixed $p,\epsilon$ matter. If crossing above one disqualifies a response, diffusion wins this feasibility test for every $D$.

### What the primary samples measure

A1–A2 start from an impulse with previous slice zero. Before boundaries or wraparound interfere, $x_j^n=\mathbf1_{|j|\le n,\ j\equiv n\bmod 2}$ relative to the source, by substitution. A3 uses a free path and $p=1/2$. Counting right steps gives $2^{-n}\binom n{(n+d)/2}$ on the allowed parity until a boundary can affect the target. The nearest endpoint is 150 edges from the source and a trip back to $d\le12$ would require at least 288 steps, beyond the 250-round window.

| Primary test | Threshold and observable | Exact result |
|---|---|---|
| A1–A2 | Half height on path and ring | $T=d$ for $1\le d\le20$ |
| A3–A4 | Path impulse heat at $1/32$ | $1,2,3,4,5,8,13,18,25,34,45,60$ for $d=1,\ldots,12$ |
| A5 | First vertex on a torus distance shell at $1/128$ | Wave $1,2,3,4,5,6$ on side 31, heat $1,2,3,4,5,8$ on sides 31 and 41 |

A4 mixes thresholds. A5 measures any vertex on a shell. Neither table proves the matched asymptotic claim. For example, at $p=1/4$ an endpoint impulse on a free path stays spatially nonincreasing since adjacent differences evolve by nonnegative weights. Its far endpoint is at most the conserved mean $1/(D+1)$ and can miss any fixed positive threshold.

## 2. Theorem 2 · Damping, stability and ringing

For a positive eigenvalue $\lambda$, the ODE roots are $(-\gamma\pm\sqrt{\gamma^2-4c^2\lambda})/2$. Thus the critical value is $2c\sqrt\lambda$. To exclude complex roots for every mode requires $\gamma\ge2c\sqrt{\lambda_{\max}}$. Monotone relaxation additionally depends on the initial data. In the strongly damped limit the slow rate is $2c^2\lambda/(\gamma+\sqrt{\gamma^2-4c^2\lambda})$, asymptotic to $c^2\lambda/\gamma$. No strict cost ordering follows.

**Spectra and scale.** The second difference on a sinusoid of frequency $\theta$ has eigenvalue $4\sin^2(\theta/2)$. For the free $n$-vertex path, $\cos((j+1/2)k\pi/n)$ satisfies both ghost conditions, giving $k=0,\ldots,n-1$. For the clamped error, $\sin(j\theta)$ and $\sin((D+1)\theta)=\sin(D\theta)$ give $\theta=(2k+1)\pi/(2D+1)$ for $0\le k<D$. These lists have full dimension. The respective gaps are $4\sin^2(\pi/(2n))$ and $4\sin^2(\pi/(4D+2))$. The latter frequencies also prove $x^{n+2D+1}-1=-(x^n-1)$ in the matched wave experiment since its mode roots are $e^{\pm i\theta}$. The overshoot recurs forever.

On a ring use frequencies $2\pi k/n$. On a Cartesian grid, products of eigenvectors add eigenvalues because the Laplacian acts separately on each coordinate. Hence free paths, cycles and fixed-dimensional square grids have gap $\lambda_1=\Theta(D^{-2})$. For a normalized gap mode, fixed $p,s$ within the strict stability limits and equal initial slices, the heat half-time is $\lceil\log(1/2)/\log(1-p\lambda_1)\rceil=\Theta(D^2)$ for large $D$. The undamped amplitude is $\cos((n+1/2)\theta)/\cos(\theta/2)$ with $\theta=2\arcsin(\sqrt{s\lambda_1}/2)$. Its first drop to half or below takes $\Theta(D)$ rounds since $\theta=\Theta(D^{-1})$. This is a modal comparison. Diameter alone fails even at diameter two, where a star has gap one and a four-cycle has gap two.

**Discrete conventions.** A6–A8 and C4 use $y_{n+1}=(2-g-a)y_n-(1-g)y_{n-1}$ for a homogeneous mode or error. Match the centered specification by setting $a=s\lambda/(1+b)$ and $g=2b/(1+b)$. Holding $a$ fixed as $g$ changes is a different parameter sweep from holding $s\lambda$ fixed.

* The discriminant is $(a+g)^2-4a$. For $0<a<4$ the double root occurs at $g_*=2\sqrt a-a$ and equals $1-\sqrt a$. At $a=9/4$ it is $-1/2$. Real roots can alternate. In centered variables the equality is $b^2=s\lambda(1-s\lambda/4)$.
* For $a>0$ and $g\ge0$, both roots are strictly inside the unit disk iff $g>0$ and $a+2g<4$. Indeed the monic polynomial at $1,-1$ takes values $a,4-2g-a$, and its root product is $1-g$. Positivity of both evaluations and product modulus below one are necessary and sufficient by pairing real roots or conjugates. The inequalities imply $g<2$. This gives $s\lambda<4$ for centered damping. At equality with $g>0$ one root is $-1$. Beyond it a real root is below $-1$.
* For $g=0$, $0<a<4$ gives distinct unit roots. At $a=4$ the impulse response is $(-1)^n(n+1)$ by substitution. At $a=9/2$ the roots are $-2,-1/2$. Both cases fail power boundedness. The undamped zero mode can drift linearly when the slices have different means.
* Heat multiplies by $1-p\lambda$. At $p\lambda=2$ it alternates without decay, at one it vanishes in one round. Convex averaging requires $p\deg_{\max}\le1$. On the three-vertex path $p=2/3$ meets the spectral bound but the center diagonal is $-1/3$. Thus the weak inequality in specification §1.2 gives boundedness only.

**Failure within the stable region.** On a single edge start both slices at $(1,0)$ and take $s=3/2,g=0$. The disagreement cycles $1,-2,1$ and the first state is $(-1/2,3/2)$. Heat at $p=1/2$ gives permanent consensus immediately. Likewise on $K_5$, $L=5I-\mathbf1\mathbf1^\top$, so $g=1,s_{\rm effective}=1/5$ in A7 reduces to the averaging projector. This one-round result requires no momentum.

For C4 let $e_n=1-y_n$, $e_{-1}=e_0=1$, $a=1$. Then $e_{n+1}=(1-g)(e_n-e_{n-1})$. For $g=3/4$ and $5/4$, respectively, the errors from round one through seven, in units of $1/1024$, are

$$
(0,-256,-64,48,28,-5,-33/4),\qquad
(0,256,-64,80,-36,29,-65/4).
$$

Once two consecutive errors lie inside a bound, all subsequent ones do too since $2|1-g|\le1$. Thus the permanent $1/32$ settling rounds are 5 and 6, and the peak excesses are $1/4$ and $1/16$. The costs $5+P/4$ and $6+P/16$ cross at $P=16/3$. The real-root case wins at $P=6$ despite its own overshoot. The critical $g=1$ beats both in this example. A large peak by itself cannot imply a late first crossing.

## 3. Theorem 3 · What order survives a loop?

For a terminal product of fixed planar phase increments, multiplication adds angles in each plane. Every permutation of a multiset has identical output in exact arithmetic. This proves 100% collision for this observation, including a direct product of planes. A prefix readout or position-dependent token content can separate permutations. The statement concerns neither arbitrary attention scores nor rounding behavior.

For a rational skew matrix $K$ set $R=(I-K)^{-1}(I+K)$. The identity $\|(I-K)v\|^2=\|v\|^2+\|Kv\|^2$ gives invertibility. Transposing gives $R^\top=R^{-1}$ and $\det(I+K)=\det(I-K)$ gives determinant one. The inverse Cayley map $(R-I)(R+I)^{-1}$ shows that commuting images would give commuting generators. For cross-product matrices the commutator is the cross-product matrix of the vector cross product. Thus two nonparallel nonzero axes in this chart separate the two matrix orders. Same-axis rotations commute, including parameters $1/2$ and $1/3$.

Let $A,B$ use the $x,y$ axes with Cayley parameter $1/2$. The two planar entries are $3/5,4/5$. Multiplication gives $e_1^\top(BA-AB)e_2=16/25$, so the distinction is readable. For the two parallel routes $P=AB,Q=BA$ the return along the inverse route gives the **closed** holonomy $H=P^{-1}Q$. Here $H_{11}-1=-32/125$ in one-based indexing. A vertex frame change conjugates the loop at its base. Pure vertex differences $R_{j\leftarrow i}=F_jF_i^{-1}$ telescope around every triangle. Replacing a single identity link by $A$ in an otherwise identity triangle yields $A$ or $A^{-1}$ depending on traversal. Even an abelian connection can have nontrivial loop phase. The separating test is the order commutator.

For unit quaternions $(3,4,0,0)/5$ and $(3,0,4,0)/5$, Hamilton multiplication gives $(9,12,12,\pm16)/25$ in opposite orders. They differ even modulo the central sign, so conjugation on imaginary vectors distinguishes their rotations. In general $q,-q$ act identically this way. Ordinary oriented tangent-plane loop rotations on a sphere belong to $SO(2)$. The noncommuting model here specifies full frames and independent links.

| Primary B2–B5 | Equal products under swap, including diagonal | Distinct products over 24 orders |
|---|---:|---:|
| Planar | 16/16 | 1 |
| Cayley rotations | 4/16 | 23 |
| Unit quaternions | 4/16 | 24 |

The finite counts apply to the enumerated generators. The two three-dimensional tests use different parametrizations. In particular the quaternion $(3,4,0,0)/5$ projects to Cayley parameter $4/3$, so the difference between 23 and 24 cannot be attributed to the double cover from this experiment.

## 4. Theorem 4 · A distinguishable order can erase the signal

Put orthogonal edge maps on a four-vertex diamond with source $o$, sink $t$ and intermediate vertices $l,r$. The routes apply $B$ then $A$, and $A$ then $B$, with transpose on reverse links. Write $W$ for the sum of transported neighbor values and $L_R=2I-W$. Each edge contributes $\|x_j-R_{j\leftarrow i}x_i\|^2$ to the quadratic form of $L_R$, so it is positive semidefinite. Zero energy requires a parallel section, which exists for a specified source vector exactly when every based loop fixes it. Necessity follows around each loop and sufficiency by transporting along any path.

For an impulse $v$ at $o$, the round-two sink equals $(P+Q)v$ times $p^2$ or $(s/(1+b))^2$ by the two shortest paths. Orthogonality gives the exact tradeoff

$$
\|(P-Q)v\|^2+\|(P+Q)v\|^2=4\|v\|^2.
$$

Here take $A=\operatorname{diag}(1,-1,-1)$, $B=R_z(\pi/2)$ and $v=e_1$. The half-turn $A$ is a product of two Cayley quarter turns, outside the single finite chart. Then $Pv=-e_2,Qv=e_2$. The order gap is maximal. The sink sees zero **forever**. Indeed for the source-only state $z$, $Wz$ lives on the two middle vertices and $W^2z=2z$ by cancellation and inverse transport. The span of $z,Wz$ is invariant under $L_R$ and both time recursions. It has zero sink component throughout. This proof requires the symmetric equal weights and initial slices in that span. Separate route buffers recover both vectors. The sum after vector transport cannot in general recover their difference.

## 5. Theorem 5 · What the schedule actually buys

**Grant versus average.** C1 implements neighbor maximum, a flooding algorithm. After $n$ rounds the ones are exactly the radius-$n$ ball, by induction. Two initial states differing only at the source remain indistinguishable beyond that ball under any one-hop synchronous protocol. Thus forwarding is optimal for this binary task. C2 averages a unit impulse until the range is at most $1/16$. Its times for $D=1,\ldots,10$ are $1,4,7,12,17,21,27,32,37,43$. It solves a different task. For instance at $D=1$ both vertices end at $1/2$, whereas flooding delivers one. On an $n$-vertex path the centered ramp has energy $n-1$ and squared norm $n(n^2-1)/12$, hence Rayleigh quotient $12/(n(n+1))$. That supplies a slow mode bound, insufficient to bound every impulse threshold.

**Chunk model.** Let $k,D,W,M$ be positive integers and $R\ge0$. Serial cost is $kD$. A chunk of $m$ tokens costs $D+m-1$ rounds and incurs an additional $R$ on zero-based chunk indices divisible by $M$. With $q=\lceil k/W\rceil$, summing sizes gives the exact condition

$$
T_{\rm spec}=k+q(D-1)+R\lceil q/M\rceil < kD
\iff R\lceil q/M\rceil<(k-q)(D-1).
$$

The right side is saved pipeline fill time. Cost is nonincreasing in $W$ by the two ceilings. For $(D,k,R,M)=(6,24,24,2)$, widths $1,3,4$ cost $432,160,126$ against $144$, so width four first wins. With $R=48$ the first win moves to six. With $R=115$ even width 24 only ties. No strict win is possible for $D=1$. This condition contains no modal damping parameter.

**Transfer boundary.** The specification's work proxy $T_\epsilon$ times a per-round charge, C3's periodic retry budget and C4's penalty on excess are separate decisions. An asynchronous execution needs a bounded delay or a measured schedule to turn rounds into time. An adversary delaying one necessary edge indefinitely defeats every finite deadline. No acceptance law, memory cost, measured pipeline or accuracy comparison enters these proofs.

## Reproduction

The [frozen stdout](VERIFY_AVIAN_LOXO_REL_OUT.txt) records 281 primary checks per mode. The [peel](SOP27_WHY_PEEL_AVIAN_LOXO.md) adds 19,001 independent checks per mode. Both counts exclude reruns. Run the primary from this directory with the three flag sets in the receipt and compare each stdout to the frozen file. The independent program is included verbatim in the peel. The two programs test finite examples. The proofs above establish the quantified statements.

The separate [v2 extension](verify_avian_loxo_rel_v2.py) repeats the primary checks and adds 22 B6 probes for the diamond, same-axis control, triangle and quaternion witnesses. Its [output](VERIFY_AVIAN_LOXO_REL_OUT_v2.txt) is recorded separately. The all-time cancellation proof in §4 goes beyond that finite probe.
