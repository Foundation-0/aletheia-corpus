# Verge-ACO | Exact obstruction search on proof DAGs

**LPI-284A · Theory and upgrade blueprint · 22 December 2026**

**Verdict.** A strict separation holds for specified search policies on a family of branching proof obligations. At width and depth $m\ge2$, greedy retry and flat scalar edge-local ACO each use $m(m^2+2)$ candidate evaluations in expectation. With one negative update per obstruction orbit and leverage-weighted electrical routing, the expectation is

$$
m\left(\frac72+\frac1{2m}-\frac2{m+1}\right)<\frac72 m.
$$

Either single removal costs $\Theta(m^2)$ on this family. The general guarantee is sound admission plus a positive, potentially tiny, conditional escape probability. **No universal dominance, new proof strength, generic polynomial runtime or empirical four-way synergy follows.** Direct enumeration of sound quotient classes can beat this policy. The important distinction is between spending fewer trials to find a proof and changing which proofs count.

## 1. What the checkout actually does

Inspected `[REDACTED_SECRET:unix_home_path]/Projects/verge` at `1a5e6ddc012ac99db251e37e5b38fb940385bb71`. All paths below are relative to that checkout. No changes to it are needed. `python3 -B -m verge` reproduced the following Stage 1 outcomes.

| Pencil | Boundary | Multimode steps | Sequential novel steps | First only converged |
|---|---:|---:|---:|---|
| Q_Schur | 9/2 | 1 | 1 | yes |
| Q_WCS | 247/210 | 1 | 4 | yes |
| Q_MM | 7/3 | 1 | 4 | no |

The README diagram motivates a composition. `verge/cli.py:12–20` currently aggregates **separate** suites A, B and C. Its Stage 1 certificate does not invoke the live auditor. The new joint terminal gate is part of this proposal.

| Source | Operator, consequence and limit |
|---|---|
| `verge/exact.py:8–22` | `require` survives optimization. `frac_str` canonicalizes fractions. `frac_bits` adds numerator and denominator bit lengths. Use the same discipline for probabilities, pivots and receipts. |
| `verge/lakatos.py:19–151,235–264,288–431` | Positive-pivot rational congruence, reverse substitution and primitive sign normalization give SOS or strictly negative vectors. The loop commits one $(\alpha,V)$, even when `multimode_rref` takes **all** returned witnesses. `sequential_novel` prefers rank growth and `naive_first_only` is an ablation. Primitive-normalized RREF rows encode the span. Determinants use interpolation, the root search has a $10^9$ endpoint-coefficient guard after clearing and stripping zero roots, and Rayleigh is the fallback. The $>2000$ bit stop and step budget give inconclusive exits. |
| `verge/ef_compression.py:103–182,315–378,381–487` | `ProofDAG` charges every operation including introduction and reference, records M16 and coefficient bits, and checks polynomials. The bank $p_1,p_2,e_2,\Delta_2$ is fixed. The code tests the swap $(0\,1)$, insufficient on its own to certify all $S_N$ symmetries of a new expression. Random and asymmetric overhead controls price unused definitions. There is no general orbit cache. |
| `verge/reverse_math.py:25–72,175–216` | Chain continuity and axiom-label membership support footprint extraction for that trace. An arbitrary rewrite's mathematical validity does not follow from a matching label. Suite C demands both $\Delta K>0$ and set inclusion. |
| `verge/lean_axiom_auditor.py:206–229,241–302,495–512,628–731` | M9 traverses compiled declarations, calls `Lean.collectAxioms`, distinguishes synthesized and private entries and checks matched leading binders. `check_di1_axiom_inflation` compares **public unions** only. A different baseline theorem can hide an added per-goal dependency. Capped tree sizes are lower bounds. The report alone neither checks target equivalence nor runs `leanchecker --fresh`. |
| `verge_phys_v2/discovery.py:180–238` and `compiler.py:33–79` | `identify` separates low signal, fault and acceptance. `compile_trace` requires approved coefficient branches, and `publish` stages outputs and rechecks input identity. Transfer abstention, domain checks and binding of results to inputs. Statistical thresholds have no logical role here. |
| `verge_phys_v2/certificates.py:155–204,234–246,308–356` and `r5.py:26–79` | Exact polynomial replay, positive denominator clearing with round trip, generated Lean and separate C replay suggest independent checkers. Single-site mutation campaigns require baseline success and meaningful rejection. A syntax or build error is an invalid experiment. No C bounds or physics laws are assumed by this theory. |

### Where branching matters

For $M(\alpha)=\alpha A+C$, a pivot $d>0$ and column $b$ replace the trailing block $H$ by $S=H-bb^\top/d$. Completing the square gives
$$
 (t,z)^\top M(t,z)=d(t+b^\top z/d)^2+z^\top S z .
$$
Lift a negative $z$ by $t=-b^\top z/d$ and clear denominators and gcd. When all remaining diagonals vanish but $S_{ij}\ne0$, use $e_i-\operatorname{sgn}(S_{ij})e_j$. Thus checking diagonal signs alone is unsafe. The number of rays returned need not equal the negative inertia. To count inertia use complete rational congruence including nonsingular $2\times2$ pivots where needed.

For a verified $v$ with $v^\top Av>0$, the ray $r=-v^\top Cv/(v^\top Av)$ strictly exceeds the current parameter and is a lower bound for every feasible parameter. If $A\succeq0$, feasibility is upward closed. On a fixed monotone pencil, adding valid independent rows only strengthens the restricted problem. A stronger feasible lower bound cannot itself cut off the true optimum. With $A$ positive definite on the restricted span, a singular PSD restriction certifies its boundary. For semidefinite $A$, check a positive-slope null ray before treating a singularity as sharp. An SOS alone proves feasibility. A matching ray or separate necessity proof proves sharpness.

A single path can still exhaust resources by choosing a costly span, repeatedly using dependent local modes, or missing a rational determinant route. A rank cap, a mutually exclusive definition recipe or a footprint budget makes branches genuinely incompatible. Column relabelling changes the serialized RREF even if the problem is symmetric. Two paths can rediscover isomorphic failing completions. This is distinct from cycling in $\alpha$, which the strict cut check prevents. Greedy M3 savings can buy a forbidden axiom, and an expensive definition today can enable cheaper reuse tomorrow. These are limits of a branching extension. The shipped multimode run above is a useful null.

### Classical ingredients and what is retained

* [Ant System, MMAS and ACS](https://lopez-ibanez.eu/doc/StuLopPelMau2010adaptiveACO.pdf) give a local categorical law $p_e\propto t_e^\alpha\eta_e^\beta$, additive credit and evaporation $t\gets(1-\rho)t+\sum_a R_a\,1_{e\in a}$, bounded trails, and the local relaxation $t_e\gets(1-\xi)t_e+\xi t_0$. Keep rational updates and integer powers, with no mandatory greedy step.
* [Blum and Dorigo's hyper-cube framework](https://www.lia.deis.unibo.it/Courses/SistInt/articoli/hypercube-ant.pdf) supplies convex mixing of bounded component targets. The Euclidean mirror interpretation below is a derivation for the specified surrogate. Ordinary HCF does not automatically preserve a categorical simplex for arbitrary incidences.
* [Best–Worst Ant System](https://sci2s.ugr.es/sites/default/files/ficherosPublicaciones/0012_MandSC-9%282-3%29-177-192.pdf) and [negative learning in ACO](https://www.mdpi.com/2227-7390/9/4/361) motivate selective discouragement and distinct repellent memory. Replace rank-based blame by checked, scoped counterevidence.
* [Bonifaci, Mehlhorn and Varma](https://arxiv.org/abs/1106.0423) analyze flux feedback $\dot D_e=|J_e|-D_e$ with conductance $D_e/l_e$. Keep the pressure solve and allow a bounded, verified-credit version of the relaxation. The shortest-path convergence theorem does not apply to the policy below.

If every attempted failure has reward zero, its deposit is zero. A reward constant over all actions also gives $\sum_e R\nabla p_e=0$. With rare success the unconditional gradient can be nonzero. The plateau diagnosis concerns the observations before success. Evaporating a bad edge locally leaves its unvisited aliases fresh. Conversely, reinforcing an arbitrary tied hub while competitors decay by $1-\rho$ drives their relative mass to zero in the unclamped case. With identical action sets and the same winning hub, the row laws can converge to $\mathbf 1 e_h^\top$, a rank-one matrix. Positive floors bound concentration but even a uniform matrix can have rank one. No rank theorem follows from diversity. Sampling and ranking alone supply no SOS, proof or axiom check.

## 2. Search state and four operators

Freeze a problem manifest containing the rational inputs, ordered goals, baseline proofs and costs, allowed logical contexts, permissible group action, budgets and checker versions. A state contains a checkpoint, the pencil and exact parameter, primitive RREF span, remaining obligations, typed DAG and definition environment, footprint evidence, and remaining resources. A move proposes one **complete local attempt** with a destination and a replay descriptor. A rejection can branch into repairs. Only a checked progress event commits a checkpoint. Keep the directed proof DAG separate from the undirected routing graph.

### O1 · Positive credit and quotient repulsion

Let $\Gamma$ act by admissible variable permutations, typed renamings and declared presentation symmetries. Write
$$
 k(e)=\min_{\gamma\in\Gamma}\operatorname{encode}(\gamma\cdot(\text{manifest, checkpoint, state, attempt, context})).
$$
Recompute RREF **after** permutation. Normalize bound names and unordered data only where the semantics permit it. Use structural equality after any hash lookup. A smaller closed subgroup is safe. Distinct budgets, pending hypotheses, target families, base footprints, substitutions or changed $\alpha$ generally require distinct keys. For a proof-specific axiom rejection the actual proof recipe is part of the key.

A permutation matrix $P$ sends $(M,v)$ to $(PMP^\top,Pv)$, preserving the negative evaluation. Re-primitive sign changes leave it unchanged. A bijection of axiom labels preserving the base transports set difference, and typed ring renaming transports equality. Verify these actions on generators or require a checked transport witness. A single transposition, matching eigenvalues or a shared negative ray does not establish equivalence. Fallback is the singleton. Record bad evidence on the **attempted node**, never all its possible tightenings. A refutation can be valuable input to another edge.

For each edge and metric use the first coordinate of a binary simplex $(t,1-t)$ with $0<a=\tau_{\min}<1/2$ and $b=\tau_{\max}=1-a$. The negative channel uses the same box, indexed by $k$ and read by **every** lift. This avoids requiring $d a\le1$ for a node of arbitrary outdegree $d$. The actual policy is a separate simplex. A categorical trail block is also possible with $d a\le1\le d b$. For any such block define
$$
 C=\{x:\mathbf1^\top x=1,\ a\le x_i\le b\},\quad
 y=\Pi_C z,\qquad H_\rho(x,y)=(1-\rho)x+\rho y.
$$
Projection has $y_i=\min(b,\max(a,z_i-\lambda))$. The sum is continuous piecewise linear between rational breakpoints $z_i-b,z_i-a$. Solve for sum one, accepting any endpoint of a flat solution. This is the nearest point since each coordinate minimizes its shifted quadratic and feasible competitors have the same sum. Independent clipping can violate normalization.

For verified progress $u_{ej}\in[0,1]$ use binary target $a+(b-a)u_{ej}$, averaging over validated batch events by rational weights. In the absence of credit relax toward $a$. For local ACS apply $H_\xi$ toward $(a,b)$ on the traversed positive component after freezing and using the current flow. On an exact negative witness or an axiom-inflation rejection update
$$
 \tau^-_{k(e)}\gets (1-\gamma)\tau^-_{k(e)}+\gamma b,\quad 0<\gamma\le1 .
$$
Deduplicate simultaneous identical reports. Persist within the checkpoint unless an explicit decay rule is selected. A timeout, singular routing solve or missing audit is abstention. It gives no mathematical negative deposit. With checked progress one can mix $u$ with the normalized absolute flux multiplied by $u$ before updating to retain Physarum-style feedback. This option is off in Theorem 1. Pure popularity is insufficient credit.

### O2 · Two electrical solves

For each colony let $t_e$ be a positive score from O3. Form the finite, connected, loop-free undirected routing multigraph of a decision, with source $s$, distinct boundary ports $F$ for all candidate outcomes and internal vertices $I$. Ports can receive several labelled final edges. Require each usable final edge to have an approach from $s$ through interior vertices only. Attach an explicit port for each admissible attempt if necessary. Failed candidates remain routable. No success label is needed in the boundary data. Never interpret an electrical reverse edge as a reverse inference.

1. Set $g_e=t_e/\tau^-_{k(e)}$ and $L(g)=\sum_e g_e b_e b_e^\top=D-G$, $b_e=e_u-e_v$. Ground **one** vertex to solve $L(g)z=b_e$. Set $R_e=b_e^\top z$, $\ell_e=g_eR_e$. Other ports are free here. Do not short all candidate ports when computing leverage.
2. Freeze $c_e=g_e\ell_e\eta_e$. Rebuild $L=L(c)$ and prescribe $v_s=1$, $v_f=0$ for all $f\in F$. For $B=\{s\}\cup F$,
$$
 v_I=-L_{II}^{-1}L_{IB}v_B,\qquad
 \Lambda=L_{BB}-L_{BI}L_{II}^{-1}L_{IB},\qquad
 (Lv)_B=\Lambda v_B .
$$
3. Use $J_e=c_e(v_u-v_v)$, $J_s=\Lambda_{ss}$ and $p(f)=-\Lambda_{fs}/J_s$. Sample the final edge into a port by its share of that inflow, equivalently with unconditional probability $J_{uf}/J_s$. Draw exactly by a common denominator and uniform integer rejection sampling. A seeded replay is deterministic. Probability statements assume unbiased random bits.

To justify elimination, $v^\top Lv=\sum_e c_e(v_u-v_v)^2$. A zero-boundary vector of zero energy vanishes by connectedness. Thus $L_{II}$ is positive definite, and the unique energy minimizer gives the displayed equations. Its energy is $v_B^\top\Lambda v_B$. Minimizing over disjoint interiors sequentially or jointly gives the same quadratic form, hence the same symmetric response. Use an empty elimination if $I$ is empty. Recompute leverage on the original graph before reduction when weights change.

At every interior vertex the net current is zero. Orient nonzero current downhill to obtain an acyclic flow. Splitting proportionally to outgoing current conserves mass by induction in decreasing voltage. This is the precise conservation and no-circulation meaning of “laminar” here. Paths may merge and split. Reweighting the currents after the solve can violate conservation. For $k$ equal parallel edges in a bundle whose removal disconnects its ends, $\ell_e=1/k$. The second solve therefore cancels that multiplicity. General hubs need not be suppressed.
