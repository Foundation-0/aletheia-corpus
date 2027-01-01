# LPI-507 · How far can a local update travel?

**Ring N6 × M3 · Phase 1 · 2027-01-01**  
Mathematical discovery and CPU tests only. No weight access, model training, GPU benchmark, Grok call, Lean work or PR draft. Spectral and attention proofs use exact real arithmetic unless a format is specified.

**Decision.** Test a contractive serial body with a balanced reduction over depth. The identical wiring with unit transport can make settling *slower*. On the codec side, keep the current input signs. Fix the mismatch between 64-wide mixing and 128-wide scaling. Give each frozen cartridge a position frame and a visibility policy independent of mount order if commutativity is required.

| Evidence label | Meaning in this report |
|---|---|
| `PROVED_EXACT` | Argument with hypotheses, including finite rational certificates where indicated |
| `EMPIRICAL_TOY_VERIFIED` | Reproducible CPU probe or direct invocation of supplied code on synthetic inputs |
| `OVERCLAIM_KILLED` | Counterexample, incompatible convention or unjustified extrapolation |
| `ACTIONABLE_UPGRADE` | Design with a cost and a falsification test |

The starting points are the [N6 map](DISCOVERY_MAP_N6_SHTUKA_PC_PHASEATTN.md), [M3 PC map](M3_MAP_SCALING_PC_LLM.md), [M3 Phase map](M3_MAP_PHASE_ATTN_GEMMA4.md), [N6 log](raw_t0/n6/probes_n6_results.txt), [M3 PC probe](M3_PC_PROBE.py) and [M3 reconciliation](raw_t0/phase_attn/probe_reconciliation_n6.py). Primary evidence below takes precedence over map prose. Timings, validation results and archived decisions attributed to authors remain author reports.

## A · Predictive coding

### A1 · `PROVED_EXACT` The conserved quantity and its units

Use Euclidean operator norms. Let $L$ count free vertices after clamping the input. At the free solution, freeze the prediction Jacobian $J$ in topological order. Set $D=I-J$, $F=D^{-1}$, $g=\nabla_x C$, and $P=\Pi^{1/2}$ for block-diagonal SPD precision. With an invertible block-diagonal state change $\Delta x=Sv$, define

$$
H=D^\top\Pi D,\quad A=PDS,\quad G=S^\top HS=A^\top A,\quad
R=\operatorname{cond}_2 S,\quad B=S^{-1}DS .
$$

The paper's gauge is $S=\operatorname{diag}(\sigma_i I)$, $P=S^{-1}$, $A=B$. In this case $R=\sigma_{\max}/\sigma_{\min}$ and the precision range is $R^2$. In all formulas $\kappa$ is the SPD spectral condition number.

**Theorem 1.** For arbitrary independent block-diagonal $P,S$ as above,

$$
\boxed{\sqrt{\kappa(H)}\ \ge\ \|F\|_2,\qquad
\sqrt{\kappa(G)}\ \ge\ \|S^{-1}FS\|_2\ \ge\ \|F\|_2/R .}
$$

Indeed $B^{-1}=A^{-1}PS$ and $\|PS\|\le\|A\|$ because $PS$ is the block diagonal of $A$. Apply submultiplicativity, undo the similarity, and set $S=I$ for the first result. The constant one is sharp at $D=I$. This strengthens a bound by the largest block $\max_{ij}\|F_{ij}\|$. Diagonal precision alone cannot cure a large physical-coordinate inverse.

$F_{ij}$ is a **sum of ordered matrix products**. Replacing it by a product of norms can be arbitrarily pessimistic. Take every link equal to $a e_1 e_2^\top$ in dimension two. Each norm is $a$, yet $J^2=0$, $F=I+J$, and at unit scales $\kappa\le(1+a)^4$ for all $L$. Even the scalar chain $J=q\,\mathrm{shift}$, $0<q<1$, has $\kappa\le[(1+q)/(1-q)]^2$ at $R=1$. An aligned expanding chain of gain $a>1$ instead forces $R\sqrt{\kappa(G)}\ge a^{L-1}$.

**Local readout.** The tangent objective is $\frac12\|Av\|^2+\beta g^\top Sv$. Its unique minimizer satisfies

$$
\Pi D\Delta\bar x=-\beta D^{-\top}g=-\beta\delta,\qquad
-\beta^{-1}(\partial_{\theta_i}\hat x_i)^\top\Pi_i(D\Delta\bar x)_i
=(\partial_{\theta_i}\hat x_i)^\top\delta_i .
$$

This is the gradient for a parameter local to prediction $i$, evaluated at the free point, with any direct cost derivative added separately. Tied weights sum contributions. It follows by multiplying stationarity by $S^{-\top}$ then $D^{-\top}$. A graph change preserves this identity for the **new** network. Equality to the old function needs a separate proof. Finite nonlinear EP and the live-Jacobian ΔPC field in [the cached paper](raw_t0/scaling_pc/2612.49276.pdf), Apps. I.2 and I.5, generally have $O(\beta)$ one-sided bias under smoothness and local stability. The fixed point theorem supplies no universal $\beta_0(L)$.

### A2 · `PROVED_EXACT` Sharp range frontiers for two chains

**Unit transport.** For $L$ equal-width states with orthogonal links, allow all block gauges with condition at most $R\ge1$, even independent block precisions. Then

$$
\boxed{\inf\sqrt{\kappa(G)}=\Theta\!\left(1+\frac{L}{1+\ln R}\right).}
$$

Transport a unit vector $u_i$ along the chain. Set $n_i=\|S_i^{-1}u_i\|$ and $w_i=S_i^{-1}u_i/n_i$. Compress $B^{-1}$ to these one-dimensional spaces. Entries for $i\ge j$ are $n_i/n_j$, and the others vanish. The $\ln n_i$ lie in an interval of length at most $\ln R$. One of at most $1+\lfloor\ln R\rfloor$ unit bins contains $m\ge L/(1+\ln R)$ times. On that subsequence the compression dominates the lower triangle of ones times $e^{-1}$. Testing the normalized all-ones vector gives norm at least $m/(e\sqrt3)$. Apply Theorem 1 and $\sqrt\kappa\ge1$. One nondecaying isometric channel suffices for this lower bound.

For the upper bound take $\sigma_i=R^{i/(L-1)}$ with indices starting at zero and $P=S^{-1}$. Every transformed link has norm $q=R^{-1/(L-1)}$. Then $\|B\|\le2$ and $\|B^{-1}\|\le\min(L,(1-q)^{-1})$, with the limit understood at $q=1$. This proves both orders. Bounded range forces quadratic conditioning here. Polynomial range saves at most a squared logarithm. Constant conditioning costs exponential range.

**Expanding transport.** There is a sharper boundary than the product bound. Let the links be $aQ_i$, with $Q_i$ orthogonal and **fixed** $a>1$. Write $N=L-1\ge1$, $h=a^N/R$. Define $K$ as the smallest $k\ge1$ with $h\exp(N/k)\le k$, equivalently $K=\max(1,N/W_0(N/h))$. Then

$$
\boxed{\inf_{\operatorname{cond}S\le R,\ P}\sqrt{\kappa(G)}=\Theta_a(K).}
$$

*Lower bound.* Let $Z=\operatorname{cond}_2 A$. For the band of $G$, the normalized degree-$N$ Chebyshev residual $r_N$ with $r_N(0)=1$ obeys $\|r_N(G)\|\le2[(Z-1)/(Z+1)]^N$. Write $A^{-1}=p_{N-1}(G)A^\top+r_N(G)A^{-1}$, where $p=(1-r_N)/x$. The first term has zero $(N,0)$ block because $G$ is block tridiagonal and the first column of $A^\top$ is supported at zero. Multiply by $PS$. The endpoint block of $B^{-1}$ has norm at least $h$, hence $h\le2Z\exp(-2N/Z)$. Taking $k=2Z$ proves $K\le2Z$.

*Construction.* Use $q=e^{-1/K}$ and the clipped sequence
$$
t_i=\min\{a^i,\max(a^i/R,\sqrt K\,q^i)\},\qquad
\sigma_i=a^i/t_i,\qquad P=S^{-1}.
$$
The scales lie in $[1,R]$, $t_i/t_{i-1}\le a$, and inverse block norms are $t_i/t_j$ for $i\ge j$. Bound the latter by
$$
q^{i-j}+\sqrt K\,q^i a^{-j}+h a^{i-N-j}
+(h/\sqrt K)a^{i-N}q^{-j}.
$$
The first lower triangle has norm $O(K)$ by geometric summation. The remaining three are dominated by nonnegative outer products with norms $O_a(K)$, $O_a(h)$ and $O_a(hq^{-N})$, respectively. Both $h$ and $hq^{-N}$ are at most $K$. Together with $\|B\|\le1+a$ this proves the claim. At $R=a^N$ exact gain matching gives $\Theta(L^2)$, while the best order is $\Theta((L/\log L)^2)$. The clipped construction allows some scaled links above one, so it uses a different certificate from Prop. 2.

**`EMPIRICAL_TOY_VERIFIED`** At $a=1.5,N=256,R=a^N$, gain matching gives $\kappa=107488$ and clipping gives $28419$. On the 256-state unit chain, the geometric gauge gives $106655$ at $R=1$, $6861$ at $R=256$ and $16.66$ at $R=e^{127.5}$. See [PC results](astra_pc.json), `gauge`.

**`OVERCLAIM_KILLED`** A 62-decade range is neither a graph invariant nor a measurement of $\log_{10}\|F\|$. Mantissa loss depends on the *actual* displacement relative to its base. At $x^*=1$ a positive displacement at or below $2^{-24}$ rounds away in binary32, ties to even. For a deliberately aligned 84-state example take gain $10^{62/83}$, $\sigma_i=10^{-62+62i/83}$ and positive output force $0.05$. Then $\bar v_i=0.05(i+1)$ exactly. Of 84 merged displacements 73 vanish, and 23 scales themselves round to zero if materialized as binary32. Differencing separately stored binary32 $v$ recovers the scaled errors with maximum relative error $5.74\cdot10^{-6}$. Use log ratios, split states and exponent-aware readout. A separate buffer still has rounding error.

### A3 · `PROVED_EXACT` A tighter certificate for the paper's three-vertex blocks

For any DAG let $\Omega_{ij}\ge\|\tilde J_{ij}\|$, with the same acyclic support, $\tilde J=S^{-1}JS$ and $A=B$. Block norm domination and the finite Neumann expansion give
$$
\boxed{\kappa(G)\le\left[\|I+\Omega\|_2\,\|(I-\Omega)^{-1}\|_2\right]^2.}
$$
This is the **exact worst case over unrestricted matrix links** with these bounds and at least two channels per vertex. Put $+\Omega$ in one channel and $-\Omega$ in a second. The first attains the inverse norm and the second the forward norm. Real transformer weights can impose extra constraints. With row sums at most one and outdegree $c$, Prop. 2 gives $\kappa\le(1+\sqrt c)^2L^2$. Its $L$ counts vertices. Neither proof substitutes graph diameter for $L$.

In the [Qwen engine](raw_t0/n6/relint/repo/qwen3/tanpc_opt/qwen_tanpc.py) lines 386–454 and 476–511, the edges are $f_{\ell-1}\to a_\ell$ (combined residual attention), $a_\ell\to h_\ell$, $a_\ell\to f_\ell$, $h_\ell\to f_\ell$. Suppose **all four true scaled gains** are bounded by $r$. Collapse norms over depth separately for the three vertex types. A one-block delay has norm at most one, so the nonnegative comparison matrix is
$$
C_r=\begin{pmatrix}0&0&r\\ r&0&0\\ r&r&0\end{pmatrix},\qquad d=r^2+r^3 .
$$
For $y=Bx$ the type norms satisfy $|x|_{\mathrm{types}}\le |y|_{\mathrm{types}}+C_r|x|_{\mathrm{types}}$. Eliminating the first two types gives the feedback factor $d$. Thus if $d<1$, $(I-C_r)^{-1}\ge0$ entrywise and
$$
\kappa(G)\le \|I+C_r\|_2^2\|(I-C_r)^{-1}\|_2^2 .
$$
At $r=.6$ this is **84.429 independent of depth** before Jacobi scaling. A diagonal step divisor in $[1,1+2r^2]$ costs at most this latter factor in the symmetrically preconditioned condition number. For aligned positive scalar links saturating the bound, elimination gives $f_\ell=d f_{\ell-1}+\text{local forcing}$. The inverse contains the geometric triangular stream inverse, and the other factors are uniformly bounded at fixed $r$. For $b$ blocks the three orders are $\Theta(1)$, $\Theta(b^2)$ and $\Theta(d^{2b})$ for $d<1$, $d=1$ and $d>1$ respectively. The boundary $r_*=0.75487766624669\ldots$ solves $r_*^2+r_*^3=1$.

**`EMPIRICAL_TOY_VERIFIED`** The 28-block scalar comparison family gives the following values, without Jacobi. The last column allows the two signed channels above.

| $r$ | $d$ | $\lambda_{\min}$ aligned | $\kappa$ aligned | Worst $\kappa$ from edge bounds |
|---:|---:|---:|---:|---:|
| .60 | .576 | .04141 | 67.28 | 81.51 |
| $r_*$ | 1 | .0004875 | 7089 | 8696 |
| .80 | 1.152 | $4.408\cdot10^{-6}$ | 832025 | 1023204 |
| .90 | 1.539 | $3.374\cdot10^{-12}$ | $1.235\cdot10^{12}$ | $1.525\cdot10^{12}$ |

**`ACTIONABLE_UPGRADE`** Let $s$ be the zero-extra span in decades in `edge_floor_scales`. The [config](raw_t0/n6/relint/repo/qwen3/tanpc/config.sh) budgets extra contraction, giving a nominal edge bound $r_{\mathrm{eff}}=\max(.6,10^{-(62-s)_+/84})$. The budget starts binding at $s=43.365$ and the sufficient test remains valid for $s<62+84\log_{10}r_*\approx51.74163243$. If $s>62$ the code sets the extra to zero and does not compress the base span. Six Lanczos steps can underestimate gains. No checkpoint spectrum follows from the published ladder alone. Log $s$, realized ratios and the per-block bound $r_{f a}(r_{a f}+r_{a h}r_{h f})$ with subscripts in source-to-target order. Use the small comparison solve when the scalar threshold fails. Certify gains with upper bounds or label the result diagnostic. A failed upper-bound test is inconclusive.

### A4 · `PROVED_EXACT` Settling, information travel and graph counterexamples

**Define the clock.** From here through A6 use $P=S^{-1}$ and scalar block scales. A tick is a synchronous heavy-ball (HB) update using $Bv$ then $B^\top(Bv)$, with a constant number of local communication phases. Co-parents can communicate via a common residual. A new output force first changes the output state at tick 1. A chain with unit links has one adjacent layer per subsequent tick. Two opposite output nudges are indistinguishable at the first vertex until tick $L$, yet its exact errors have opposite signs. Any relative tolerance below one there requires $\Omega(L)$ local rounds. This holds even for a contracting chain if the tiny first signal must be resolved *relatively*. It does not imply a linear lower bound for a global norm tolerance or for work relative to BP. For the three-vertex block, the shortcut $a_\ell\to f_\ell$ reduces the shortest route to $a_1$ from $3b-1$ edges to $2b-1$. See the actual [wave schedule](raw_t0/n6/relint/repo/qwen3/tanpc_opt/qwen_tanpc.py) lines 750–768.

**Exact band clock.** With extremal eigenvalues $m,M$ of $G$, let
$$
\rho=\frac{\sqrt M-\sqrt m}{\sqrt M+\sqrt m},\qquad
\mu=\rho^2,\qquad \eta=\frac4{(\sqrt M+\sqrt m)^2}.
$$
For $v_{-1}=v_0=0$, error on eigenvalue $\lambda$ is multiplied by $\rho^t[U_t(z)-\rho U_{t-1}(z)]$, $z=(M+m-2\lambda)/(M-m)$, from the two-term HB recurrence with $U_{-1}=0$. Here $U_t$ is the Chebyshev polynomial of the second kind. Since $|U_t|\le t+1$ and $z=-1$ attains both signs, the **exact worst relative 2-norm multiplier** is
$$
E_t=[1+(1+\rho)t]\rho^t,\qquad T_{\mathrm{HB}}(\tau)=\min\{t:E_t\le\tau\}.
$$
It applies to state errors and to scaled prediction-error vectors separately, since multiplication by $A$ intertwines $A^\top A$ with $AA^\top$. For a conservative band it is a bound. A particular output forcing may miss the worst mode. For $M=m$ one step suffices. On the continuous band, the minimax polynomial with constant term one is the mapped Chebyshev $T_t(z)/T_t(z(0))$ by alternation. Its threshold is $\lceil\operatorname{arcosh}(1/\tau)/\ln(1/\rho)\rceil$. Hence $\kappa=O(\log^2 L)$ suffices for $O(\log L)$ Chebyshev ticks at fixed norm tolerance. Rest-start HB can incur an extra $\log\log L$. Neither formula alone bounds every component after undoing scales.

**Exact positive spectral example.** For $n$ unit-chain states the tridiagonal $D^\top D$ has diagonal $2,\ldots,2,1$ and adjacent entries $-1$. Sine modes with $x_0=0,\ x_{n+1}=x_n$ give
$$
\lambda_k(n)=4\sin^2\frac{(2k-1)\pi}{4n+2},\quad
K_n=\lambda_n(n)/\lambda_1(n)\sim16n^2/\pi^2 .
$$
Replace it by a balanced reduction on $n=2^h$ leaves, merging children with both coefficients $1/\sqrt2$. This has $2n-1$ states and $R=1$. From each depth to the next the row map is a coisometry on disjoint pairs. Start at the root and repeatedly lift its basis by the transpose. At every level add an orthonormal basis of the merge kernel and lift those vectors to the leaves too. These chains are orthogonal, span by induction, and $J$ shifts each chain toward its upper endpoint, killing that endpoint. Thus $G$ is an orthogonal sum of chain Grams of lengths at most $h+1$, including length $h+1$. The extreme eigenvalues nest, so **the reduction is exactly $K_n/K_{h+1}$**, and the clocks above use $m=\lambda_1(h+1)$, $M=\lambda_{h+1}(h+1)$. This uses an operator-norm bound beyond the row-sum test. More generally, if $J^{d+1}=0$ and $\|J\|\le1$, then $\kappa\le4(d+1)^2$ by summing powers.

**`OVERCLAIM_KILLED` Two counterexamples without weak shortcuts.**

1. Keep a unit chain on $n$ vertices. Attach a binary **mean** tree to all of them, with two coefficients $1/2$ at each reducer. The root is the sole output. In/out degrees are at most two, all incoming sums are at most one, each vertex reaches the output in at most $h$ hops and the undirected diameter is at most $2h$. The inverse still contains the triangular ones matrix on the chain. Thus $\kappa=\Theta(n^2)$ by compression and Prop. 2. Arrival is fast, settling can be slow.
2. Even the *longest* path can be logarithmic. Broadcast one scalar along a unit binary fork to $n$ leaves, then merge by a mean tree. The first inverse column has norm at least $\sqrt n$. The fork inverse has norm at most $\sum_{i=0}^h2^{i/2}=O(\sqrt n)$, and the mean inverse at most $(1-1/\sqrt2)^{-1}$. Their triangular product gives the full inverse. Since $\|D\|=\Theta(1)$, $\kappa=\Theta(n)$ despite longest path $2h$. This also covers a definition of directed diameter using all reachable pairs.

### A5 · `ACTIONABLE_UPGRADE` A bounded-degree skip graph with a sharp local readout time

Keep the serial body $z_i=\theta_i+f_i(z_{i-1})$ with $z_0=0$, $0\le f_i'\le q<1$, and reduce all $n$ states through a balanced binary mean tree. Take $S=\Pi=I$, so $R=1$. Write $J=P_s+M_t$ for serial and tree edges. Then $P_sM_t=0$, $\|P_s\|\le q$, $\|M_t\|\le1/\sqrt2$. Consequently
$$
D=(I-P_s)(I-M_t),\qquad
\kappa(G)\le\left[\frac{(1+q)(1+1/\sqrt2)}{(1-q)(1-1/\sqrt2)}\right]^2 .
$$
This holds uniformly for every frozen operating point. For a unit output force the direct path alone gives $\delta_i\ge1/n$ at each body node, with no cancellation. Also $\|\delta\|\le\|D^{-1}\|=O_q(1)$. A scaled error 2-norm tolerance $\tau/(n\|\delta\|)$ therefore suffices for simultaneous relative tolerance $\tau$ at all body gradients. Fixed safe band HB needs $O_q(\log(n/\tau))$ ticks. The first gradient cannot even be nonzero before tick $h+1$, because the reduction has $h$ levels and one Hessian application crosses at most one. **At fixed tolerance the local settling order is $\Theta(\log n)$.** Forward evaluation of a general serial body is still sequential.

**Same-function control.** Compare $z_i=z_{i-1}+\theta_i$, $y=z_n/n$, against $z_i=qz_{i-1}+\theta_i$ with mean-tree inputs $(1-q)z_i$ for $i<n$ and $z_n$ for the last. The weights fold into the lowest edges. The sum telescopes to $\sum_i\theta_i$. Both compute exactly the same output and all derivatives $1/n$ for every input. This identity also permits nonlinear independent injections $\theta_i\mapsto u_i(\theta_i)$, with ordinary local sensitivity factors. It does not parallelize arbitrary nested nonlinear maps.

**A cheaper clock if triangular messages are allowed.** Evolve scaled errors directly by $e_{t+1}=b+J^\top e_t$, $e_0=0$, $b$ the unit root force. The fixed point is exactly the tangent PC error. In the same-function control, after tick $h+k$, $1\le k<n$, the worst body relative error is **exactly $q^k$**. The path sum at $i$ contains the first $k$ terms of $(1-q)\sum_{j\ge0}q^j/n$ unless it has reached the terminal coefficient, in which case it is already exact. At $k=n$ every entry is exact. For $0<q<1$ this gives
$$
T_e=h+\min\left(n,\left\lceil\frac{\ln(1/\tau)}{\ln(1/q)}\right\rceil\right).
$$
With tree nodes firing once and then $k-1$ body sweeps the schedule uses $(k+1)(n-1)$ edge messages. This is a reverse triangular solve, algebraically BP. Only the HB experiment below actually relaxes the primal PC energy. Both use local prediction derivatives. Exact forward values, tied-weight reductions and global optimizer logic have their own costs.

**Depth attention.** [AttnRes](https://arxiv.org/abs/2603.15031) motivates selection over depth, and [ReDAPT](https://arxiv.org/abs/2612.44397) motivates repeated blocks. Neither supplies this certificate. For $y=\sum_i p_i z_i$, $p=\mathrm{softmax}(s_i(z_i))$, the incoming Jacobian is $p_i[I+(z_i-y)\nabla s_i^\top]$. At $z_1=1,z_2=-1$, scores $s_1=K(z_1-1),s_2=0$ give first derivative $(1+K)/2$ with perfectly balanced weights. Include gate derivatives, normalization and query paths. Use disjoint binary reducers with full row operator norm at most $r<1$ and replace $1/\sqrt2$ by $r$ above. A concrete starting point uses static learnable pairs $(p,1-p)$ clipped to $p\in[\epsilon,1-\epsilon]$ per node, giving $r\le\sqrt{\epsilon^2+(1-\epsilon)^2}$ for $0<\epsilon\le1/2$. Every scalar direct path then has weight at least $\epsilon^h$, still polynomially large. For signed vector channels test gradient cancellations separately. Unroll shared passes and count all incoming and outgoing edges before claiming the bound.

### A6 · `EMPIRICAL_TOY_VERIFIED` Matched linear and live nonlinear tests

[astra_pc.py](astra_pc.py) uses SVD of the triangular factor for the band, a triangular oracle for the exact error and sparse local products for HB. This avoids reading a negative numerical $\kappa$ from a rounded Gram, as in [N6 Probe 2](raw_t0/n6/probes_n6_results.txt) at $L=36$. The oracle is for evaluation and optimal band tuning. In the table $T$ is one plus the last tick exceeding $10^{-4}$ maximum componentwise relative error on the $n$ body parameters. We simulate through the certified norm guard $E_t\|\delta\|\le10^{-4}\min_i|\delta_i|$ and distinguish this stable threshold from first crossing. The HB and Chebyshev band columns use uniform relative 2-norm tolerance $10^{-4}$. See [full results](astra_pc.json).

| $n=256$ | States | First body signal at vertex 1 | $\kappa$ | HB band | Cheb. band | $T$ | $2\,\#\text{edges}\,T$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Serial sum divided by $n$ | 256 | 256 | 106654.71 | 2920 | 1618 | 1964 | 1001640 |
| Direct binary mean | 511 | 9 | 21.19 | 30 | 23 | 30 | 30600 |
| Corrected serial $q=.5$ + tree | 511 | 9 | 22.38 | 31 | 24 | 32 | 48960 |
| Plain $q=.5$ + tree | 511 | 9 | 31.35 | 38 | 28 | 36 | 55080 |
| Plain $q=1$ + tree | 511 | 9 | 212740.98 | 4208 | 2284 | 2867 | 4386510 |
| Normalized $1/\sqrt2$ tree | 511 | 9 | 142.67 | 86 | 60 | 71 | 72420 |

The first three rows compute the same function. The next two isolate transport on the same graph. Edge counts charge every JVP and VJP in all-edge sweeps, excluding state arithmetic, setup and readout. The corrected case saves $61.4\times$ ticks and $20.46\times$ edge applications against the serial HB control. Its direct reverse schedule took 22 ticks and a budget of 3825 active edge messages. Scalar BP on the serial sum traverses just 255 edges. Faster relaxation and cheaper learning are distinct claims.

| $n$ | 16 | 32 | 64 | 128 | 256 |
|---|---:|---:|---:|---:|---:|
| Serial $T$ | 126 | 249 | 494 | 984 | 1964 |
| Corrected skip $T$ | 25 | 27 | 29 | 30 | 32 |
| Unit skip $T$ | 177 | 348 | 706 | 1389 | 2867 |
| Fork–join $\kappa$ | 458 | 988 | 2064 | 4238 | 8614 |

**Nonlinear stress.** With 128 serial states, $f_i(z)=.5\tanh z$, $\theta_i=.32\sin(.3(i-1)+.1)$, plain mean tree and $C=(y-1)^2/2$, a central finite difference of the free loss agreed with the adjoint to $1.99\cdot10^{-10}$ relative 2-norm. The tangent Gram had $\kappa=26.679$ and HB took 33 ticks. Independently relax the actual nonlinear energy with $e=x-\hat x(x)$ or use live ΔPC with $e=(I-J(x))(x-x^*)$. Both apply $(I-J(x))^\top e+\beta\nabla C(x)$, and read $-e_i/\beta$. Both signs were run to force and step norms below $10^{-11}|\beta|$.

| $\beta$ | EP one-sided | EP centered | ΔPC one-sided | ΔPC centered | EP ticks $+/-$ |
|---:|---:|---:|---:|---:|---:|
| .1 | .1672694 | .0420452 | .1672691 | .0420459 | 76 / 87 |
| .05 | .0912679 | .0101900 | .0912678 | .0101901 | 74 / 80 |
| .025 | .0478160 | .0025282 | .0478159 | .0025282 | 73 / 77 |
| .00625 | .0123986 | .00015764 | .0123986 | .00015764 | 73 / 74 |

Entries are relative gradient errors. At $.05$, solving to high precision still leaves about 9.13% one-sided bias here. This constructed example does not estimate Qwen's bias.

### A7 · `PROVED_EXACT` BAOAB, Schur elimination and the price of a tick

For a fixed SPD mass $\mathcal M$, kick $p\gets p-\frac h2 g(x)$, drift $x\gets x+\frac h2\mathcal M^{-1}p$, apply zero-temperature friction $p\gets a p$ with $a=e^{-\gamma h}$, then drift and kick again. Eliminating the half-step momentum gives
$$
x_{t+1}=x_t+a(x_t-x_{t-1})-\tfrac12 h^2(1+a)\mathcal M^{-1}g(x_t).
$$
Indeed the two drifts sum to $h(1+a)/2$ times the pre-friction velocity, and successive pre-friction momenta satisfy $p_{t+1/2}=a p_{t-1/2}-h g(x_t)$. To match HB from rest initialize $p_0=-h g(x_0)/2$ before the first kick. Zero initial momentum halves the first force. With the generalized spectral endpoints $m,M$, take $a=\mu$, $h^2=4/(m+M)$, $\gamma=-\ln\mu/h$ for $0<\mu<1$. Unit mass in $v$ means physical mass $S^{-\top}S^{-1}=\Pi$ in the paper's gauge. $\Pi^{-1}$ is the mobility. This is a constant-metric deterministic identity. Thermal noise, changing metrics, stale updates and the generally nonconservative ΔPC field need separate analyses.

**Same-chain escape.** With the exact mass $\mathcal M=H$, the generalized $\kappa$ is one and one preconditioned Richardson step solves the tangent system. Applying $H^{-1}=D^{-1}\Pi^{-1}D^{-\top}$ *is* the solve. For $\ell\mathcal M\preceq H\preceq u\mathcal M$ one obtains $\kappa\le u/\ell$ and the preceding clocks with those bounds. For scalar chains or small structured blocks eliminate alternate nodes in $x_i=a_i x_{i-1}+b_i$ by composing $(a_2,b_2)\circ(a_1,b_1)=(a_2a_1,b_2+a_2b_1)$. Restore omitted nodes on descent. Reverse indices and transpose for the adjoint. This is a [parallel prefix scan](https://iclr.cc/media/iclr-2025/Slides/31368.pdf), equivalent to triangular elimination, with linear scalar work and at most $2\lceil\log_2 L\rceil$ communication levels per solve **if dyadic links exist**. It preserves every frozen Jacobian of the original chain. For $L$ a power of two the implementation pairs exactly. For other lengths pad with identity maps. The readout needs only the first solve. Dense width-$d$ block compositions cost $O(Ld^3)$ conventional arithmetic and $O(Ld^2)$ storage, often prohibitive for implicit attention Jacobians. Nearest-neighbor transport alone still takes linear time.

**`EMPIRICAL_TOY_VERIFIED`** On a nonlinear 128-chain frozen along $x_i=\tanh(x_{i-1})+.01\cos(.4i)$, two scans of at most 14 levels each gave stationarity error $3.60\cdot10^{-14}$ and adjoint discrepancy $3.44\cdot10^{-14}$ in infinity norm. Under a separate nonuniform physical mass in $[1/16,1]$, 300 BAOAB and HB position steps differed by at most $8.13\cdot10^{-12}$.

### A8 · `OVERCLAIM_KILLED` What the 34× figure buys

[Forasassi, Qi & Salvatori](https://arxiv.org/abs/2612.49276), Tables 1–4 and Apps. E–F, report 1B-token PPL 26.49 TanPC, 26.69 ΔPC, 26.38 BP. The $+2.28$ cap difference is **a separate 250M-token BP ablation**, 32.36 to 34.64 at branch scale $1/\sqrt{28}$. The six-H100 cost experiment uses the 0.5B checkpoint and 85.6 mean ticks. Wall ratios are 11.9× and 22.7×. [M3 §7](M3_MAP_SCALING_PC_LLM.md) flags source/log skew and mismatched validation settings. No matched training rerun was attempted.

Re-executing [the supplied analytic counter](raw_t0/n6/relint/repo/qwen3/cost/compute_flops.py) gives BP $1.96982$ TF per sequence. Retain all non-relaxation charges and replace only relaxation by $k$ **full** ticks.

| Method | Published-schedule FLOP ratio recomputed | Fixed cost / BP | TF per full tick | Ratio with 7 full ticks |
|---|---:|---:|---:|---:|
| TanPC | 34.217 | 3.564 | 1.02243 | 7.197 |
| ΔPC | 59.155 | 4.130 | 1.69751 | 10.162 |

The seven-tick scenario prices a hypothetical schedule. It makes no forecast of convergence. The original wavefront already saves 30% / 25% of relaxation work. With fixed charges held constant even **zero** TanPC ticks cannot buy a tenfold total FLOP reduction, since $3.564>34.217/10$. A skip graph changes edge counts, active sets and possibly model quality. A serial local latency bound cannot imply a universal 34× work lower bound.

**`ACTIONABLE_UPGRADE`** First test the corrected scalar control, then the original residual blocks with the comparison diagnostic, a bounded binary depth reducer and a same-graph unit-gain control. For a real trial keep training/evaluation precision, seed, context, data order, caps, backend and stopping criteria paired. Measure per-layer relative gradient error including the earliest layer, gate drops, realized span, active products, setup, memory, end-to-end FLOPs and wall time at matched PPL. Charge the six gain iterations and live vocabulary head. HB is a local solver given a band. Global band estimation, precision broadcasts, optimizer reductions and accelerator communication remain. No claim of clockless robustness follows.

## B · PhaseGemma4

Source locations below are relative to the [cached phase-attn tree](raw_t0/phase_attn/repo/) at `bce25f2e37834cb4197883481b97c825b86b6ecf`. The [model card](raw_t0/n6/phaseattn/hf_phasegemma_README.md) specifies 25 SWA-1024 layers and five global K=V layers. Distinguish the Python gauge, the packed v9 format and the later cartridge experiments.

### B1 · `PROVED_EXACT` Which group is maximal?

Use the conventional lattice $\Lambda=D_8\cup(D_8+\frac12\mathbf{1})$, $D_8=\{z\in\mathbb Z^8:\sum z_i\text{ even}\}$. Its norm-$\sqrt2$ roots are the 112 vectors $\pm e_i\pm e_j$ and the 128 sign halves with even negative parity. The [root data](https://www.mimuw.edu.pl/~jarekw/pragmatic2010/rootsystems_Ch18_Tauvel-Yu.pdf#page=40) and the finite check in [astra_moments.py](astra_moments.py) use this convention. The codec divides each by $\sqrt2$ to obtain unit directions. Write $\mathcal B$ for the 128 unit Type-B directions. Write $W_d$ for the unnormalized Walsh table on binary labels and $H_d=W_d/\sqrt d$.

**`OVERCLAIM_KILLED`** Signed normalized order-eight Hadamards lack the identity and therefore cannot form a group. No such single matrix is an automorphism of this coordinate realization of $\Lambda$. A root $e_i+e_j$ maps to four entries $\pm1/\sqrt2$ and four zeros. Also $H_{64}$ acts in dimension 64. The useful inclusion concerns **directions of eight-entry chunks of images of axes**, with normalization. There are three precise stabilizers.

| Object preserved | Exact group | Order |
|---|---|---:|
| All Type-B directions in $O(8)$, equivalently the parity split inside $\operatorname{Aut}(\Lambda)$ | $W(D_8)=2^7\rtimes S_8$ | 5160960 |
| Signed Walsh rows as a set, among signed coordinate permutations | $\mathrm{RM}(1,3)\rtimes\mathrm{AGL}(3,2)$ | 21504 |
| The eight unoriented Walsh root lines inside $\operatorname{Aut}(\Lambda)$ | $H_8(2^8\rtimes\mathrm{AGL}(3,2))H_8$ | 344064 |

Here $2^k$ denotes an elementary abelian sign group. For rotations only intersect with determinant $+1$. In the first row this restricts the permutation to $A_8$. For the whole lattice without the parity split, $\operatorname{Aut}(\Lambda)=W(E_8)$.

**Proof of the first row and maximality.** The shortest nonzero differences of Type-B vertices, up to common scale, are exactly the $D_8$ roots. An orthogonal symmetry must preserve them. Among sums of unordered pairs of orthogonal $D_8$ roots, $\pm2e_i$ have seven decompositions, while signed four-coordinate sums have three, the pairings of the support. These exhaust equal-support and disjoint-support cases. Thus the axes are intrinsic. An axis permutation with signs preserves $\mathcal B$ iff the number of sign flips is even. Such maps preserve both cosets of $\Lambda$. The roots generate $\Lambda$. Its root reflections act transitively on chambers, and a chamber stabilizer permutes the simple roots by a diagram automorphism. The $E_8$ diagram has three unequal arm lengths, so this permutation is trivial. Hence the full lattice group is the Weyl group. Any lattice automorphism outside $W(D_8)$ sends some Type-A root to Type B. Conjugating the corresponding Type-A reflection gives a Type-B reflection, and even signed permutations act transitively on Type B. All root reflections are then generated. Thus $W(D_8)$ is also a maximal proper subgroup of $W(E_8)$.

**Proof of the code and frame rows.** Label coordinates by $u\in\mathbb F_2^3$. The signs $(-1)^{a\cdot u+b}$ give the 16 affine words $\mathcal C=\mathrm{RM}(1,3)$, the extended Hamming $[8,4,4]$ code. Nonconstant affine functions have weight four. The full even code has dimension seven, so weight-two masks preserve parity but leave $\mathcal C$. Acting on the zero word forces a sign translation to belong to $\mathcal C$ to preserve this smaller set. A coordinate permutation preserves $\mathcal C$ iff pulling back the three coordinate functions gives affine functions, precisely $\mathrm{AGL}(3,2)$ of order $8\cdot7\cdot6\cdot4=1344$.

For the lattice viewed in the Walsh frame there is the stronger identity
$$
\sqrt2 H_8\Lambda=\{y\in\mathbb Z^8:y\bmod2\in\mathcal C\}.
$$
Type-A generators map to half sums or differences of characters, with affine binary supports. For a Type-B lattice root whose negative set is $N$, the $j$-th coordinate becomes $2\mathbf{1}_{j=0}-\frac12\sum_{u\in N}(-1)^{j\cdot u}$. Modulo two it equals $|N|/2+j\cdot(\bigoplus_{u\in N}u)$. This proves inclusion. Both covolumes are 16 since $\Lambda$ has covolume one and $|\mathcal C|=16$. In these coordinates a line stabilizer is monomial, all signs disappear modulo two, and the permutation must be affine. Conjugate back. In particular **all 256** $H_8D_sH_8$ preserve the lattice. Only the 16 affine $s$ preserve Type B as a set, because for the conjugate to be monomial its first column must have Walsh support one, equivalent to $s$ being a signed character. This resolves the distinction between parity of half roots and lattice symmetry.

**64 coordinates and Clifford grading.** For the product of eight arbitrary Type-B chunks the full orthogonal stabilizer is $W(D_8)\wr S_8$. Shortest differences isolate $D_8^8$ and the components of the nonorthogonality graph recover the eight orthogonal blocks. For the smaller test on $H_{64}e_j$, write labels as $(a,b),(u,v)\in\mathbb F_2^3\times\mathbb F_2^3$. With $u$ fixed, the signs $(-1)^{a\cdot u+b\cdot v}$ are affine in $v$. Every nonzero chunk normalizes to a Type-B root. In $\mathrm{Cl}(0,6)$ the ordered blades have the same six-bit labels. Left multiplication by a fixed blade $e_I$ translates $J\mapsto I\oplus J$ with sign exponent
$$
|I\cap J|+\#\{(i,j)\in I\times J:i>j\}\pmod 2 .
$$
It is linear in $J$ by the anticommutation and square relations. Including an overall sign gives affine chunk masks. These 128 signed blade actions are a concrete subgroup in the regular representation. The Walsh table describes the additive labels and omits the multiplication signs. No Clifford identification enlarges the parity budget.

**Exact one-off criterion.** Allow arbitrary input signed permutations and let each output chunk draw eight distinct Walsh labels $x_1,\ldots,x_8$ with sign bits $s_1,\ldots,s_8$. For column $j$ the chunk parity bit is
$$
\bigoplus_i s_i+j\cdot\left(\bigoplus_i x_i\right).
$$
It vanishes for all columns iff **both XORs are zero**, by $j=0$ and the six basis labels. With fixed aligned blocks the maximal output sign subgroup is $(2^7)^8$, allowing 56 free bits. Arbitrary input masks are free. If the same guarantee is needed for the transpose too, impose the even condition on both sides in aligned order. Admissible one-off permutations need not form a group. In zero-based labels swap 1 and 2 within block zero, or exchange $0,1,4,5$ with their partners eight places later. Both pass separately. Composing the label maps in that order as $p\circ q$ fails on 64 of 512 chunks, verified by [the phase probe](astra_phase.py).

### B2 · `OVERCLAIM_KILLED` The observed parity defect has the wrong orientation

[`lattices.py` lines 30–43](raw_t0/phase_attn/repo/python/phase_attn/lattices.py) returns $D_sH$. [`gauge.py` lines 168–171, 207–209](raw_t0/phase_attn/repo/python/phase_attn/gauge.py) packs **row** data as $xD_sH$. A coordinate impulse gives a whole signed row. The [WGSL path](raw_t0/phase_attn/repo/shaders/wgsl/phase_attn_kv.wgsl) signs inputs before the transform, equivalent to $HD_s x$ for columns. The v9 packed path uses its own rotation setup. $D_sH e_j$ tests *output* signs, hence a different operation. There each odd mask block breaks all 64 columns. With fair independent signs the number of bad blocks is $\mathrm{Binomial}(8,1/2)$, so 25% is one possible draw, with probability $28/256$.

**`EMPIRICAL_TOY_VERIFIED`** Integer checks over 256 masks and $8!$ permutations returned 128 parity masks, 16 affine masks and 1344 affine permutations. All 240 roots were checked for each of the 256 two-Hadamard internal masks. With the recorded CPU default sign fixture in [astra_phase.py](astra_phase.py), the real packing convention gives **0/512** odd chunks, reversing orientation gives 448/512. A mask negative only at coordinates 0 and 8 gives exactly N6's 128/512 in reversed orientation. The [N6 log](raw_t0/n6/probes_n6_results.txt) itself records 512/512 even rows. The fixture is version-specific. The proof is seed-independent.

**`ACTIONABLE_UPGRADE`** Keep random signs on the input. For an output-signed implementation with fixed blocks, precompute `s[7] = product(s[0:7])` for each eight signs in $\{\pm1\}$. This is uniform over the largest allowed sign group given seven independent fair bits. Fold into the existing sign table and use the corresponding inverse and paired query transform. It adds zero per-token operations and no code bytes. It changes the output mask distribution. No sign change is required for the tested input-signed path.

### B3 · `PROVED_EXACT` The actual outlier obstruction is the shared radius

The [v9 patch](raw_t0/phase_attn/repo/llamacpp/phaseattn_llamacpp_vulkan_v9_1579b0254.patch) lines 318–371, 872–934 and 2446–2477 and [`cartridge.py` lines 237–262](raw_t0/phase_attn/repo/python/phase_attn/cartridge.py) specify 16 unit roots and **one least-squares amplitude** stored in half precision per 128 coordinates, 18 bytes. This differs from a fixed RMS rule and from the Python EM-fitted 256-center VQ. The [whitepaper line 50](raw_t0/phase_attn/repo/paper/PHASE_MEMORY_PHYSICS_WHITEPAPER.md) extends its single-$H_{64}$ directional test to intact outliers.

For block $x_i$, choose the best unit root $r_i$, score $z_i=x_i^\top r_i\ge0$. The least-squares radius is $d=\sum_i z_i/m$. Then $\langle x,\hat x\rangle=\|\hat x\|^2=md^2$ and the retained fraction is
$$
\alpha_x=\frac{(\sum_i z_i)^2}{m\sum_i\|x_i\|^2}.
$$
Even if **every direction is exact**, equality to one for nonzero input requires equal norms across the pool by Cauchy–Schwarz. With two independent $H_{64}$ halves a single unit impulse gives eight scores $1/\sqrt8$ and eight zeros. Thus $d=1/(2\sqrt8)$, $\alpha_x=1/2$, NMSE $=1/2$. Half the fitted energy goes to the empty half. The ceiling $\alpha_x\le 1/2$ under the paired-64 layout follows from Cauchy–Schwarz on eight active scores regardless of the signs. Exact active directions attain it. Odd output masks can lower it.

**`EMPIRICAL_TOY_VERIFIED`** All 128 axes through the supplied NumPy byte codec, with shader LUT entries checked against integer roots, gave the following [results](astra_phase.json). The experiment applies the stated transforms to synthetic inputs, without claiming a trace of a running Vulkan model.

| Mixing within 128 | Ideal retained fraction | Stored $d$ | Decoded slope | Decoded NMSE |
|---|---:|---:|---:|---:|
| $H_{64}\oplus H_{64}$ | .5 | .1767578125 | .4999465942 | .5000000057 |
| $H_{128}$ | 1 | .25 | .9999999829 | $2.93\cdot10^{-16}$ |

**`ACTIONABLE_UPGRADE` Two fixed-byte remedies.**

1. Add a final normalized sum/difference butterfly across halves, giving $H_{128}$. All 16 blocks now have norm $1/4$ on an impulse. Use only within homogeneous 128-aligned fields of the $128+384+128$ layout. Update query, inverse, fusion and cartridge shifter together. One extra FWHT stage costs arithmetic and potentially shuffles. Avoid crossing a rotary/NoPE boundary.
2. Reserve index 240 for the zero vector. Sort $z_{(1)}\ge\cdots\ge z_{(16)}$, let $S_k$ be prefix sums, and choose $k$ maximizing $S_k^2/k$, with the empty choice scoring zero. Use $d=S_k/k$ on the winners, zero elsewhere. For fixed $k$ the top $k$ maximize the sum and LS saves exactly $S_k^2/k$. Including $k=16$ proves weak improvement for every pool in real arithmetic. For rounded scales compare actual savings $2dS_k-kd^2$ after rounding. A cheap three-candidate version tests left, right and both, still fixing half-empty impulses at real precision. Vulkan LUT slots 240–255 are zero in this patch, but the CPU bit decoder and Python LUT need a versioned update. This changes encode work and calibration, with the same 18-byte footprint. Two independent half scales instead cost 1.25 bpe.

### B4 · `PROVED_EXACT` Pooled $\chi_8$ shrinkage with a certified angular integral

Assume independent $x_i\sim N(0,I_8)$, $x_i=R_i u_i$ with $u_i$ uniform on $S^7$ independent of $R_i\sim\chi_8$. Let $c=\max_{r\in\Phi(E_8)/\sqrt2}u^\top r$, $a_1=\mathbb E c$, $a_2=\mathbb E c^2$. The regression slope is $\mathbb E\langle x,\hat x\rangle/\mathbb E\|x\|^2$. Expand the square in B3 using $\mathbb E R^2=8$ and $\mathbb E R=\sqrt2\,\Gamma(9/2)/\Gamma(4)$ to get the exact law
$$
\boxed{\alpha_m=\frac{a_2}{m}+\frac{m-1}{m}\frac{11025\pi}{36864}\,a_1^2
       =\alpha_\infty+\frac{a_2-\alpha_\infty}{m}.}
$$
This also equals $\mathbb E\alpha_x$ by independence of the total Gaussian radius and direction. Separate even sign flips, coordinate permutations and block exchange make the cross-moment matrix $\alpha_m I$ under this model. Orthogonality yields $1-\mathrm{NMSE}=\alpha_m$ for real LS using a ratio of expected energies. None of these are pointwise logit identities. Orthogonal mixing alone cannot Gaussianize an arbitrary source.

**Exact specification of the two constants.** This removes the Monte Carlo assumption from the angular step. Take the $E_8$ simple-root Gram $C$ with diagonal 2 and $-1$ on edges $13,34,24,45,56,67,78$. Use fundamental weights $\omega_i$ and highest root $\theta=\omega_8=\sum_i h_i\alpha_i$ with $h=(2,3,4,6,5,4,3,2)$. [astra_moments.py](astra_moments.py) checks on the doubled integer roots that each simple reflection permutes the shell, all simple coefficients of each root have one sign and are bounded in magnitude by $h_i$, and $\theta$ is a root. Thus the dominant chamber is one component off the root hyperplanes and $\theta$ maximizes the dot there. Maximizing the dot with $\sum_i\omega_i$ over the finite reflection orbit moves any vector into this chamber. Distinct chamber interiors are disjoint and equivalent.

Slice the chamber by $\theta^\top x=1$. Its vertices are $v_i=\omega_i/h_i$, with Gram $Q_{ij}=(C^{-1})_{ij}/(h_i h_j)$. For uniform simplex barycentrics $\lambda$, put $q=\lambda^\top Q\lambda$ and $y=1-4q/3$. The Gram entries lie in $[1/2,1]$, so $|y|\le1/3$. In the radial parametrization $t x$ volume has factor $t^7\,dt$ times constant slice measure. Integrating to $t=1/\sqrt q$ weights directions by $q^{-4}$, and $c=1/\sqrt{2q}$. With $M(a)=\mathbb E_{\lambda}(1-y)^{-a}$,
$$
a_k=(2/3)^{k/2} M(4+k/2)/M(4),\qquad k=1,2 .
$$
For a closed special-function representation, put $z_{ij}=(2-\mathbf{1}_{i=j})(1-4Q_{ij}/3)$ for $i\le j$. Then the absolutely convergent Horn-type series is
$$
M(a)=\sum_{n\in\mathbb N^{36}}\frac{(a)_{|n|}\prod_i d_i!}{(8)_{2|n|}}
 \prod_{i\le j}\frac{z_{ij}^{n_{ij}}}{n_{ij}!},\quad
d_i=2n_{ii}+\sum_{j\ne i} n_{\min(i,j),\max(i,j)} .
$$
Here $(a)_k$ is rising factorial. Expand the binomial, then use uniform Dirichlet monomial moments. The series of absolute values converges by $\sum|z_{ij}|\lambda_i\lambda_j\le1/3$. No elementary expression for the angular moments is assumed.

**Reproducible enclosure.** On each face $F$ of dimension $d$ let $x_*$ be the affine foot of zero with barycentric coordinates $b=Q_F^{-1}\mathbf{1}/(\mathbf{1}^\top Q_F^{-1}\mathbf{1})$. Set $m_{F,n}=\mathbb E_F y^n$. Integrating the tangential divergence of $(x-x_*)y^n$ gives
$$
(d+2n)m_{F,n}=d\sum_i b_i m_{F\setminus i,n}+2n\,y(x_*)m_{F,n-1}.
$$
The boundary weight is $d b_i$ by the signed pyramid volume. The interior derivative uses $(x-x_*)\cdot\nabla y=2(y-y(x_*))$. Start with $m_{F,0}=1$ and point values. After degree $N=68$ the absolute binomial tail is bounded by
$$
\frac{(a)_{N+1}}{(N+1)!\,3^{N+1}}\left(1-\frac{a+N+1}{3(N+2)}\right)^{-1}.
$$
Rational arithmetic, alternating bounds on Machin's formula for $\pi$ and outward rounding give [the certificate](astra_moments.json).

| Quantity | Value, shortened |
|---|---:|
| $a_1$ | .84960492575058079908 |
| $a_2=\alpha_1$ | .72329201492633945126 |
| $(\mathbb E R)^2/8$ | .93956323257995525320 |
| $\alpha_8$ at 1.25 bpe | .68383960538874067921 |
| $\alpha_\infty$ | .67820354688336942606 |
| $1/\alpha_{16}$ | 1.46838225842086855 |
| $1/\sqrt{\alpha_{16}}$ | 1.21176823626503288 |

$$
\boxed{0.68102157613605505264\le\alpha_{16}\le0.68102157613605505265.}
$$

**`OVERCLAIM_KILLED`** This is $0.000921576136055\ldots$ above decimal $0.6801$ and $0.000221576136055\ldots$ above N6's 0.6808. The literal `0.6801f` (v9 lines 1846–1855, 4049 and 4093) is binary32 $0.6801000237464905$ to displayed precision, leaving a gap of $0.000921552389565$. The [N6 addendum](raw_t0/n6/probes_n6_results.txt) actually prints a shared-64 simulation, $m=8$. The M3 EM comparison is a different quantizer. For a normal binary16 scale without overflow, $\tilde d=d(1+\xi)$, $|\xi|\le2^{-11}$. Slope changes by $\alpha_x\xi$ and excess NMSE is $\alpha_x\xi^2$. That rounding alone is too small to explain the ideal-model gap in a normal-range ensemble. Real keys, grouping, codeword rounding and estimation protocol still matter.

**`EMPIRICAL_TOY_VERIFIED`** Two independent implementations with seed 507 agree. The standard-library run used 32768 pools and obtained $.68094828$ (SE $.00011650$). NumPy used 524288 pools and obtained $.68101292$ (SE $.00002912$), with ratio of sums $.68100974$. Rounding only $d$ changed the latter slope by $-6.87\cdot10^{-8}$. Allowing a zero entry improved the per-pool mean to $.68245224$, a paired gain $.00143933$ (SE $.00000511$). Re-estimate per-head slope and partition bias on a matched workload before changing any production gain. A Gaussian regression constant alone cannot determine a softmax partition correction.

### B5 · `PROVED_EXACT` The commutativity criterion for frozen cartridges

Fix one head and a query. Align **token identities**, including the common anchor once. Hold the pre-RoPE query $q$ fixed. Logical order $o$ specifies a visible set $I_o$, positions $p_i^o,t^o$ and finite biases $b_i^o$ on that set. Write $R(p)=\bigoplus_j e^{i\omega_j p}\oplus I_{\mathrm{NoPE}}$ in real coordinates, absorb the dot-product scale into $q$, and define
$$
u_i^o=R(p_i^o-t^o)k_i,\quad
w_i^o=\mathbf{1}_{i\in I_o}\exp(q^\top u_i^o+b_i^o),\quad
Z_o=\sum_i w_i^o,\quad N_o=\sum_i w_i^o v_i,\quad Y_o=N_o/Z_o .
$$
Take the weights to be zero outside the visible set and assume nonempty supports. A frozen key shifted by $\Delta$ in real arithmetic gets $R(\Delta)$, since rotations form a representation. This translates positions correctly. It does not make the translation invisible to a fixed query.

**Exact levels of equality.** Let primes denote the reverse order.

* For this query and these values, $Y=Y'$ **iff** $NZ'=N'Z$. This includes accidental cancellation, repeated values and K=V constraints. For equality at *every* query on fixed banks, expand $NZ'-N'Z$ and group equal effective key sums. The necessary and sufficient conditions are
$$
\sum_{\substack{i\in I,\ j\in I'\\ u_i+u'_j=s}}
e^{b_i+b'_j}(v_i-v_j)=0\qquad\text{for each distinct }s .
$$
To prove necessity, restrict the query to a line separating all distinct sums. Exponentials with distinct real rates are independent by the Vandermonde determinant of their derivatives at zero. Sufficiency follows by summation. If the value itself changes with order, replace $v_j$ by $v'_j$.
* For identical attention weights, equivalently identical outputs for **all independently variable values**, the exact criterion is
$$
\boxed{I=I',\qquad q^\top(u'_i-u_i)+b'_i-b_i=c(q)\quad\text{for all visible }i.}
$$
Test one value coordinate at one token at a time, use strict positivity on the support, then take log probability ratios. Conversely softmax cancels the common offset. For all $q$ this requires a common vector key increment and a common bias increment, by subtracting one reference token. An unchanged visible anchor fixes both increments to zero. For restricted queries project key increments onto their span if it is the tested linear space.
* For arbitrary independent keys and queries with at least two visible tokens, universal positional invariance requires the relative rotation of each visible token to agree on every active plane, modulo its periods, and the bias difference to be common. A common translation of **all keys and query** works. Merely commuting two rotations on a single vector says nothing about which rotation is assigned to which token.

A disjoint union at fixed effective positions, biases and masks is commutative because $(Z_A,N_A)+(Z_B,N_B)$ is. Equivalently use the log-sum-exp merge with each normalized value weighted by its partition mass. In contrast, sequential global mounting with body lengths $a,b$ moves $A$ by $+b$ and $B$ by $-a$ on reversal while a suffix query stays at the same time. Universal invariance then requires $R(b)=R(-a)=I$ on the relevant rotary subspaces, absent compensating offsets. NoPE has this property. A frequency of one radian per integer position has no nonzero integer period. Local rebasing that preserves each token's **relative** phase can restore it. Global attention alone cannot.

**Zero metric gap, opposite outputs.** Use positions $0,1,2,3$, query $q=e_1$ at time 4 and a rotary pair with frequency $\pi/2$. Both bodies have pre-rotation keys $(e_1,e_2)$. Give A two scalar values $(+1,-1)$ and B $(-1,+1)$. They may occupy a third shared NoPE coordinate ignored by $q$. The logits are $(1,-1,-1,1)$ in either sequential order, so both bodies have partition $2\cosh 1$ and $F_B-F_A=0$ **in both orders**. Nevertheless $Y_{AB}=\tanh 1$ and $Y_{BA}=-\tanh 1$. For any $\sin\omega\ne0$ use complex keys $(i e^{3i\omega},-i e^{2i\omega})/\sin\omega$ in both bodies. Taking real parts after $e^{i(p-4)\omega}$ gives the same logits. The probe verifies $\omega=1$, and keeping offsets attached to identities restores $+\tanh1$ on reversal. A shared anchor with unmatched logits is unnecessary for this counterexample. Adding identical zero-valued anchor mass to both orders only attenuates the difference.

**SWA obstruction.** Let $W$ count visible slots and $s$ the common suffix occupying them, including the current token if the kernel counts it. Put $w=\min(a+b,(W-s)_+)$. With two nonempty, disjoint bodies the number of visible A labels in AB is $(w-b)_+$ and in BA is $\min(a,w)$. They differ strictly whenever $0<w<a+b$. At $w=0$ neither body is visible, and at $w=a+b$ both are fully visible. Thus **partial truncation always destroys universal weight commutativity** for suffix mounting, even if every common phase has already been corrected. Only the support obstruction disappears at the endpoints. Fixed-value outputs still obey the cross-product test. If $w=0$ the local layer has no direct cartridge access.

**`EMPIRICAL_TOY_VERIFIED`** Take $a=b=W=1024$, equal logits, A values $+1$, B values $-1$ and a zero-valued suffix. Full attention gives zero. SWA gives $Y_{AB}=-(1024-s)_+/1024$ and $Y_{BA}=-Y_{AB}$ for $s\ge0$. [The probe](astra_phase.json) checks $s=0,1,512,1023,1024$. The extremal gap 2 is attainable with equal partition functions. At fixed query, for values of norm at most one the supremum over independent values is exactly the $\ell_1$ distance between the two attention distributions, by assigning a common direction times the sign of each weight difference. This is a useful per-head audit metric.

### B6 · `OVERCLAIM_KILLED` What the 0.0083 nats actually measure

The [v12 Gemma harness](raw_t0/phase_attn/repo/benchmarks/run_v12_gate1_commutative_sinks_gpu.py), lines 163–204, 225–280, 291–297 and 376–403, uses first diagnostic-step layer means and averages over conflict queries. It keeps a 32-token anchor from A for the reversal, translates global segments and shifts the SWA tail from the **last** segment. The [v12 receipt](raw_t0/phase_attn/repo/benchmarks/phaseattn_v12_neural_time_and_geometry_receipt.json), Gate 1, `phase_q2` at $\Delta\mu=0$ on Gemma 4 26B-A4B, already separates the two claims.

| Order | Mean raw $F_B-F_A$ in nats | Chose A | Chose B |
|---|---:|---:|---:|
| AB | −0.1903 | 7 | 2 |
| BA | −0.1986 | 10 | 0 |

The difference of the reported means is 0.0083. The two A/B counts need not sum to ten because the harness requires one exclusive match. This statistic bounds neither individual weight differences nor recall. [X11 and X12](raw_t0/phase_attn/repo/docs/CLAIMS_AND_SCOPE.md) concern BOS primacy and key collisions. They do not individually prove a window mechanism. **X24-Commute is a Glimmer SWA-2048 experiment**, AB $(0/5,4/5)$ versus BA $(5/5,1/5)$, not a Gemma SWA-1024 measurement. The algebra above covers both. The aggregate Gemma result alone cannot apportion causality between phase, truncation, query drift and quantization.

There are two further implementation limits in [`cartridge.py`](raw_t0/phase_attn/repo/python/phase_attn/cartridge.py).

* Lines 484–487 describe clearing SWA. Lines 547–589 actually retain B's SWA in both branches, rotating its keys in the true branch. A last-only cache can differ even when the conceptual union would fit in a window.
* Lines 290–330 dequantize, undo two $H_{64}$ transforms, rotate, remix and requantize the global rotary prefix. This is no group action on packed bytes. On synthetic 8-cell, two-head, 640-wide fused E8 data, applying $+137$ then $-137$ changed **117/288 rotary bytes** and zero nonrotary bytes. Relative decoded rotary error was 0.57030. The measured error is specific to this synthetic round trip.

**`ACTIONABLE_UPGRADE`** Expose two explicit composition modes. For order-independent retrieval, deduplicate the anchor by identity, bind positions and bias to immutable bank IDs, keep a common local prefix plus new suffix only, or allocate symmetric bank-specific windows independent of order. Merge $(Z,N)$ per bank. For a bank shifted by $\Delta$, rotate the rotary query slice by $R(-\Delta)$ before the bank's mixing transform, since $q^\top R(\Delta)k=(R(-\Delta)q)^\top k$. This charges one transform per bank/query/head and avoids rewriting archived keys. Physical layout may vary. Logical offsets must stay fixed on permutation. Cache masks, values and any temperature policy must also be order-independent. Under exact arithmetic, or identical floating-point reductions in canonical order, equality then propagates to the next layer by induction on equal suffix states. For chronological continuation keep the true suffix window and explicitly allow order dependence. Neither mode recreates the earlier hidden states of a jointly prefilled sequence from independent frozen caches. Test permutations at equal query first, then layer-by-layer suffix drift, per-token weight distance and downstream decisions.

## C · Short arithmetic audit

**`PROVED_EXACT`** The [Bulka PDF](raw_t0/n6/bulka/extra/lambda_rings_christol_and_shtuka.pdf), §§3–4, already states the linear law, unit and gap. Put $A=z\exp(\sum_{j\ge0}A(z^{p^j})/p^j)$ and $T=z\exp(\sum_{j\ge0}T^{p^j}/p^j)$. Both start $z+z^2$. The first distinct exponent term is $(T^p-A(z^p))/p=z^{p+1}+O(z^{p+2})$ by coefficient induction, since the unshifted difference feeds back one degree later. Thus $[z^{p+1}]\,(T-A)=0$ and $[z^{p+2}]\,(T-A)=1$, including $p=2$.

For $A$, isolating $A=z(A(z^p)/z^p)^{1/p}e^A$ and applying Lagrange inversion gives
$$
[z^{p^r}]A^m=\sum_{m\le jp\le p^r}
\frac{m(jp)^{jp-m-1}}{(jp-m)!}\,[z^{p^{r-1}}]A^j .
$$
For odd $p$ induct simultaneously for $1\le m\le p^r$ with lower bound $(p-2)r-(m-1)$, initially $r=0,m=1$. If $t=jp-m>0$, the excess over this target is at least $v_p(m)+(t-1)v_p(j)+(j-1)(p-1)-v_p(t!)$. Since $v_p(t!)\le v_p((jp-1)!)\le p(j-1)/(p-1)$, this is positive for $j>1$ and nonnegative for $j=1$. At $t=0$ the coefficient is one and excess $j(p-1)-(p-2)>0$. Thus at $m=1$ only $j=1$ leads with multiplier $p^{p-2}/(p-1)!$. At $p=2$ use integrality first. In fact, $A=z\prod_{n\ge1}E_p(z^n)^{[z^n]A}$ with the Artin–Hasse exponential $E_p$ proves $p$-integrality recursively by the binomial theorem and $E_p(x)=\prod_{p\nmid k}(1-x^k)^{-\mu(k)/k}$. At $m=1$ the binary prefactor valuation (with $s_2$ the binary digit sum) is $s_2(j)-1+(2j-1)v_2(j)$, positive for $j>1$. Wilson's theorem now gives valuation $(p-2)r$ and stripped unit $(-1)^r$.

For $T$, Lagrange gives $p^{-r}[x^{p^r-1}]\exp(\sum_{i<r}p^{r-i}x^{p^i})$. The digit choice $m_i=p-1$ uniquely minimizes valuation. Every other partition arises by splitting $b_i$ parts of size $p^i$ into $p$ smaller ones, $1\le i<r$. Each split increases the numerator valuation by at least $2p-1$. Since $m_i\le p-1+p b_{i+1}$ with $b_r=0$, the denominator costs at most $\sum_i(b_{i+1}+v_p(b_{i+1}!))\le p\sum b_i/(p-1)$, strictly less for any split. The leading valuation is $(p-1)r(r+1)/2-r=(p-2)r+(p-1)\binom r2$ with the same stripped unit.

**`EMPIRICAL_TOY_VERIFIED`** [Ten lines of exact Python](astra_bulka.py) use the logarithmic derivative for $A$ and Lagrange for $T$. [Output](astra_bulka.txt) gives equality, gap one and alternating pairs of stripped residues at 22 prime powers through $(p,r)=(2,8),(3,5),(5,3),(7,2),(11,2),(13,2)$.

**`OVERCLAIM_KILLED`** The gap is elementary. The valuations require these specific recurrences. [Borger–de Smit on Frobenius lifts](https://maths-people.anu.edu.au/~borger/papers/_all/ExplicitClassFieldTheory.pdf#page=2) supplies the structural setting. [Christol's theorem](https://adamczewski.perso.math.cnrs.fr/Chapter25.pdf#page=26) characterizes algebraicity over finite fields by automaticity and cannot by itself recover higher valuations lost modulo $p$. The methods are standard. The targeted search for “Adams-Frobenius”, “p-Otter”, and Artin–Hasse tree valuations did not establish earlier independent priority for this pair of laws. Credit the supplied paper for its stated result. Novelty beyond it remains unverified.

## Reproduction

Run in the report directory with Python, NumPy and SciPy. The PC and Phase scripts read the supplied caches. Modules used for the reference calculations are [the counter](raw_t0/n6/relint/repo/qwen3/cost/compute_flops.py), [the byte codec](raw_t0/phase_attn/repo/python/phase_attn/cartridge.py) and [the v9 LUT](raw_t0/phase_attn/repo/llamacpp/phaseattn_llamacpp_vulkan_v9_1579b0254.patch). The [PC PDF](raw_t0/scaling_pc/2612.49276.pdf) duplicates the N6 copy byte-for-byte, SHA-256 prefix `17678239980b`. Both copies of Bulka's PDF have prefix `a63ba6c750f6`.

```bash
export OPENBLAS_NUM_THREADS=1
uv run --no-project --with numpy==2.6.0 --with scipy==1.18.1 python -B astra_pc.py > astra_pc.json
uv run --no-project --with numpy==2.6.0 python -B astra_phase.py
python -B astra_moments.py > astra_moments.json
python -B astra_bulka.py > astra_bulka.txt
```

## Executive receipt

1. Block gauges obey $R\sqrt{\kappa(G)}\ge\|(I-J)^{-1}\|$. Neither 62 decades nor quadratic conditioning is universal.
2. Unit transport has optimal $\sqrt\kappa$ of order $1+L/(1+\ln R)$. Aligned expansion has the Lambert-$W$ frontier in A2.
3. Four true gains at most .6 give a depth-independent pre-Jacobi bound of 84.429. The sufficient threshold ends at .754878.
4. On 256 inputs, matched serial and corrected skip HB took 1964 and 32 ticks. Unit transport under the same tree took 2867.
5. Contractive depth reduction gives logarithmic local readout latency. The published TanPC fixed charges alone cost 3.564× BP.
6. The parity group is $2^7\rtimes S_8$. Input signs break 0/512 chunks. Precompute even output masks only where needed.
7. Paired $H_{64}$ with one scale loses half an impulse's energy. Aligned $H_{128}$ or a null index fixes the ideal case.
8. Certified Gaussian $\alpha_{16}=0.681021576136055\ldots$. The v9 constant is an approximation.
9. Fixed-frame union commutes. Sequential RoPE can fail globally, and partial SWA truncation forces different supports.
10. Gemma's 0.0083 nats coexist with different choices. Bulka's coefficients check out. Neither priority nor model speed was established.

