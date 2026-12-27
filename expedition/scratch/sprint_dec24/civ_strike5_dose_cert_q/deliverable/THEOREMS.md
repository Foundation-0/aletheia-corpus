# DoseCert-Q mathematical contract

This is a mathematical verification framework for synthetic examples. It provides no medical advice and is not an FDA-cleared clinical device. Its thresholds are hypotheses of the benchmarks. A threshold violation proves a model event only. No result establishes clinical efficacy, injury, individual risk or appropriate treatment.

## 1. Enclosure theorem

All times are in hours. Each input and parameter interval is closed. Parameters are fixed but unknown within a path. Rates are constant within each scheduled segment. Every rational is represented exactly. On a smooth step of length $h$, let $X$ contain the initial state, $B$ be the proposed box and $P$ the parameter and rate box. Write $F(B)$ for an interval extension of $f(B,P)$ and $J(B)$ for one of the state Jacobian.

**Continuous coverage.** The checker requires the strict componentwise inclusion

$$
X + [0,h] F(B) \subset \operatorname{int} B .
$$

The vector fields below are continuously differentiable near each checked box. Divisors must be positive. For each initial point and parameter choice, Picard-Lindelöf gives a unique local solution. Until first exit, its integral equation keeps it inside the left hand side. Strict inclusion rules out contact with the boundary. Continuation on this compact box gives existence through $h$. This argument needs no assumption that the Picard operator contracts over the entire step.

**Endpoint.** Let $m$ be the midpoint of $X$. Center the map $E(x)=x+h f(x,p)$ at $m$ for each fixed $p$. Integrating its derivative over the line segment to $x$ gives the first two terms below. Taylor's formula with integral remainder and $x''=D_x f(x,p)f(x,p)$ gives the third.

$$
X^+ \subseteq m+h F(\{m\})+(I+hJ(B))(X-m)+\frac{h^2}{2} J(B) F(B).
$$

Here $X^+$ denotes the true endpoint set. The generator uses interval matrix products. The checker bounds the centered term in row $i$ by a symmetric interval of radius

$$
\sum_j \max_{d\in J_{ij}(B)} |\delta_{ij}+hd|\,(X_j^{hi}-X_j^{lo})/2 .
$$

Each field has nonnegative inward component on any zero face of the nonnegative orthant, and every jump preserves that orthant. Thus endpoints and reported state ranges may be intersected with the orthant. Raw Picard boxes, including any negative padding, are used in derivative and inclusion tests before this intersection. Endpoints are rounded down and up on the grid $2^{-32}$ by integer floor and ceiling. No floating point step enters the proof. Induction across aligned segments and exact interval additions at jumps proves coverage of the entire requested trajectory.

Each reported range encloses the nonnegative portions of all smooth boxes, initial values, endpoints and jump limits. The checker demands exact agreement with its outward projections to hundredths for ranges, exposure, extrema and the glucose witness, and ten-thousandths for terminal and pre-crossing concentrations. The exact rational linear prediction and crossing time are checked algebraically. All grid projections are conservative. Overestimation may prevent certification even for a true property.

## 2. Phenytoin

With concentration $C$ in mg/L, volume $V_d$ in L, $V_{\max}$ in mg/(L h), $K_m$ in mg/L, $R$ in mg/h and jump mass $D$ in mg,

$$
C'=R/V_d-L(C),\quad L(C)=V_{\max}C/(K_m+C),\qquad C^+=C^-+D/V_d .
$$

For positive parameters and $C\ge0$,

$$
L'(C)=V_{\max}K_m/(K_m+C)^2>0,\quad
L''(C)=-2V_{\max}K_m/(K_m+C)^3<0 .
$$

Loss increases in $V_{\max}$ and decreases weakly in $K_m$. Taking opposite ends for $K_m$ and $C$ therefore encloses the saturation fraction. Concavity and the finite limiting loss explain the failure of proportional extrapolation. At constant $u=R/V_d<V_{\max}$ the equilibrium is $K_m u/(V_{\max}-u)$.

### Escalation at capacity

Here $V_d=50$, $K_m=4$, $V_{\max}=1/3$. The starting point $C=12$ balances the constant input $25/2$ mg/h exactly. The increase to $50/3$ mg/h changes the daily mass from 300 to 400 mg. Scaling the original concentration by the rate ratio gives 16. The new input per volume equals $V_{\max}$. Thus $C'=V_{\max}K_m/(K_m+C)>0$ and

$$
(K_m+C(t))^2=(K_m+12)^2+2V_{\max}K_m t.
$$

The tube places the first crossing strictly between 119 and 121 h. The identity places equality to 20 exactly at 120 h. Strict excess follows for every later time under continued input. Growth is unbounded as time tends to infinity. The rate represents idealized continuous delivery of a daily mass. Oral absorption, binding changes and formulation kinetics are outside the model.

### Repeated maintenance with clock jitter

A separate benchmark uses the full product

$$
V_{\max}\in[79/250,159/500],\quad K_m\in[79/20,81/20],\quad V_d\in[199/4,201/4].
$$

The generator proposes the mass from 24 times midpoint metabolic loss at $C=15$ times midpoint volume, rounded to the nearest 5 mg. This gives 300 mg. Acceptance depends on the returned enclosure. Each day $n\ge0$ has exactly one instantaneous jump at $24n+12+\epsilon_n$, $|\epsilon_n|\le1$, with zero infusion. Successive gaps may range from 22 to 26 hours.

**Why two paths suffice.** Fix parameters and start value. Write $\phi_s$ for the unforced flow and $q=D/V_d$. Order preservation follows from uniqueness. For ordered solutions their difference decreases because $L$ is increasing. Thus $\phi_s(x+q)\le\phi_s(x)+q$. For two dose times $a<b$, compare immediately after $b$. The earlier path has value $\phi_{b-a}(\phi_a(x)+q)$, at most $\phi_b(x)+q$. Subsequent order is preserved. The day-end return is therefore nondecreasing in dose time. The lowest pre-dose value occurs for the latest dose and the highest post-dose value for the earliest, because the unforced flow decreases in time. The initial and final values complete the extrema on the two decreasing pieces. This proves the two outer paths bound the **range and return** for all intermediate times of administration, including off-grid offsets.

The initial phase interval $[13.5,16.5]$ maps into $[13.5238,16.4827]$. Induction proves the continuous trapping envelope $[10.36,19.81]\subset[10,20]$ for any sequence of admissible offsets. The phase condition is required at the start of the first day. For fixed parameters and a fixed repeated offset, the continuous return map has a fixed point by the intermediate value theorem. Strict contraction follows from the positive minimum of $L'$ on the trapping envelope and unchanged differences at jumps. This gives a unique attracting daily orbit within the phase interval. Arbitrary jitter requires no periodic orbit.

## 3. Vancomycin

Both coordinates use the common concentration scale in mg/L of the stated redistribution model. The second coordinate is an amount scaled to the central volume. Rates $k$ have units of inverse hours.

$$
C_1'=-(k_{10}+k_{12})C_1+k_{21}C_2+R/V_1,\qquad
C_2'=k_{12}C_1-k_{21}C_2 .
$$

The Jacobian is the coefficient matrix. Start at $(15,20)$, with $V_1=30$ L and $k_{12}=k_{21}=1/10$. The rate is 500 mg/h on $[0,2)$ and $[12,14)$, zero elsewhere in the first day. The robust claim uses $k_{10}\in[13/100,17/100]$. The comparison cohort is wider, $[2/25,17/100]$. Two certificates evaluate its nominal $3/20$ and its lower corner $2/25$ with identical schedules, initial conditions and remaining parameters. The lower corner violates the upper exposure bound. No safety claim extends to that wider cohort.

**Quadrature.** Let $[l_j,u_j]$ be the central coordinate of each continuous box and $[a_i,b_i]$ the coordinate at each grid point, including time zero. Coverage for exactly 24 hours gives

$$
\sum_j h l_j\le\int_0^{24} C_1(t)\,dt\le\sum_j h u_j .
$$

The full-day maximum lies in $[\max_i a_i,\max_j u_j]$ and the minimum in $[\min_j l_j,\min_i b_i]$, with endpoints included in the outer bounds. Witness samples supply one side of each extremum and continuous boxes the other. Peak and trough here mean global extrema over this horizon. At MIC = 1 mg/L the numerical exposure ratio equals the numerical AUC in mg h/L. The accepted window is inclusive at 400 and 600. Excess requires the lower AUC bound to exceed 600.

## 4. Two competing substrates

For $i=1,2$, inputs $r_i$ and capacities $v_i$ are concentration rates in mg/(L h). Define

$$
d=1+C_1/K_1+C_2/K_2,\qquad C_i'=r_i-v_i(C_i/K_i)/d.
$$

Both $K_i=4$, both $v_i=1$. The checker cancels the common $K$ and uses $s=K+C_1+C_2$. The diagonal Jacobian entries are $-v_i(K+C_j)/s^2$ and the off-diagonal entries $v_iC_i/s^2$ for $j\ne i$. Initially $(12,0)$ is stationary with solo input $(3/4,0)$. During 72 hours of coadministration $r_2\in[49/100,51/100]$. For $r_1=1/2$ both continuous ranges lie in their respective synthetic windows $[9,20]$ and $[0,16]$. For $r_1=3/4$ the terminal lower bound for $C_1$ exceeds 20 for the entire inhibitor interval. Continuity forces a crossing. These are abstract substrates without a named clinical dose equivalence.

## 5. Glucose and remote insulin action

The Bergman-style state is glucose $G$ in mg/dL, remote action $X$ in inverse hours and normalized excess insulin $I$. The meal $M$ is a glucose appearance rate in mg/(dL h).

$$
G'=p_1(G_b-G)-XG+M,\qquad X'=-p_2 X+p_3 I,\qquad I'=-n I .
$$

The nonconstant first Jacobian row is $(-p_1-X,-G,0)$. The remaining rows are $(0,-p_2,p_3)$ and $(0,0,-n)$. Set $(G_b,p_1,p_2,p_3,n)=(100,2/5,1,1/2,3/2)$. Start at $(100,0,0)$ and add the bolus to $I$ at time zero. An uncertain $M\in[18,22]$ lasts one hour, followed by five hours of zero input. Bolus $[1,11/10]$ has continuous lower bound 89.47, strictly above 70. Bolus $[4,21/5]$ has an upper bound of 62.81 at hour 2, which forces a crossing from the initial 100. The bolus is dimensionless and has no conversion here to clinical insulin units.

## Clinical context and limits

The total phenytoin interval and saturable metabolism are motivated by the [DailyMed prescribing information](https://dailymed.nlm.nih.gov/dailymed/lookup.cfm?setid=db8c69b0-4697-433e-98c7-b0b2d2c52a83). The vancomycin exposure comparison follows the numerical convention in the [consensus guideline for serious MRSA infections](https://www.idsociety.org/practice-guideline/vancomycin/). The glucose threshold follows the [CDC description of low blood sugar](https://www.cdc.gov/diabetes/about/low-blood-sugar.html). These references motivate thresholds only. The synthetic parameter boxes, exact input profiles and simplified physiological models have no patient-specific validation. Model discrepancy, measurement error outside the boxes, missed doses and unmodeled physiology are outside the certificates.
