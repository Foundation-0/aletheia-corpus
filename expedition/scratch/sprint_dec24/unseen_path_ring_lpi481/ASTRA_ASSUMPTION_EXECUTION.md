# LPI-481 · Assumption Executioner

**Spend the next research cycle on counting repeated representatives in Pisot clocks.** At plastic age 29 the two standard counts agree at 3,481. Exactly 29 returning residue classes have two fixed representatives and 29 have none. Their contributions cancel. A graph that follows **two distinct representatives of one class** sees all 58. The surprising consequence is a candidate subquadratic algorithm for an entire denominator, including orbits invisible at that age.

This is a Phase-1 mathematical argument and five small CPU experiments. I use “herd” for a tempting premise in the brief, with no estimate of how many teams believe it. **N0** marks prior machinery, **N1** a derivation or experiment here whose priority is open, and **N2** a claim broken by a witness. The four survivors below have different scopes. Only the first earns escalation.

## Five assumptions worth deleting

| Frontier | The assumption doing the most damage | Delete it and keep this object |
|---|---|---|
| Arithmetic geometry, motives, shtukas, Stepanov | A signed trace on a scalar level measures how many lifts exist. | Keep the action on each fibre and vary the finite module of classes. Compute an unsigned return count and an extremal growth law in the module's index. |
| Fluid PDE and continuum equilibrium | The separate gains of the propagators determine which observation fails under forcing. | Pin the readout and admissible shocks. Sum the **aligned** matrices $B_t C_t B_t^\top$ before taking the worst direction. Two systems with matching singular spectra at every interval reverse order under averaging. |
| Long context, quantization and graph inference | The rounded scores contain enough information to locate errors cheaply. | Compute the set of possible winners over the preimage of a rounding code. Charge the exact reads needed to distinguish them, or carry a bit across the rounding operation. |
| Algebraic logic, $I_1$ and non-erasing computation | Nontrivial growth should be visible in an endomorphism of a fixed finite square. | Vary the set of occurrences. A surjective ancestry map pulls back both operations exactly and sends equality to a possibly larger equivalence relation. |
| Recursive self-improvement | Equal parents and equal one-step proposal laws imply equal capacity to improve. | Put the persistence of the mutation coordinates into the state. Measure the difference between averaging before and after taking powers of the accepted transition kernel. |

**Sieve.** T1 isolates bugs and capacity. T2 changes representation with a matched control. T3 turns the obstruction into a construction. T4 states the precise impossibility or the remaining open boundary. I used the [SOP-27 definitions](../../../../../.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/RETRODICTIVE_RECURSIVE_WHY.md) §3.4. A search hit is a lead only. The [inventory](../retro_catchall_lpi480/BLIND_SPOT_INVENTORY.md) misses 38 of 80 tracked items in both indexes. The [coordinator crystal](../../../cartography/crystals/coordinator_crystal.md) CX-04/05/07/14 already anticipates information loss, finite-horizon quotients and rank errors. I found no reason to promote a Laver or continuum match on retrieval score alone.

## 1 · Count pairs before taking a trace

### T1 · A missing class and a double class have opposite signs

Use the conventions of [math0 #622, `1.3, 6, 9](../portal_math0_622_pisot_lefschetz/t0_pr622/studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/MANUSCRIPT.md). Let $R=\mathbb Z[\beta]$, $T(x)=\beta x-\lfloor\beta x\rfloor$ on $[0,1)$, and $m_c$ count purely periodic representatives in class $c\in\mathbb Q(\beta)/R$. For a finite $R$-submodule $H$ of classes put

\[
 D(H)=\sum_{c\in H}(m_c-1),\qquad
 H_n=(\beta^n-1)^{-1}R/R,\qquad U_n=D(H_n),\qquad
 \Delta(q)=D(q^{-1}R/R).
\]

Every class has a periodic lift. The conjugates of a forward orbit stay bounded at fixed denominator, and multiplication by the unit permutes the classes. On periodic lifts $T$ is a permutation. Write $f_c(n)$ for the number fixed by $T^n$. Then $E_n=\sum_{H_n}(f_c(n)-1)$, $|E_n|\le U_n\le\Delta(e_n)$, where $e_n$ is the exponent of $H_n$. Containment of the fixed subgroup in the level is enough. Equality of the groups is a much stronger demand.

[astra_pisot.py](astra_pisot.py) enumerates cyclic greedy words independently of its gap graph. For a word with numerator $v=\sum d_i\beta^{n-i}$, bucket its coefficient column by $\operatorname{adj}(J)v\bmod|\det J|$, $J=M^n-I$ in the power basis. Equality of buckets means the two points differ by an element of $R$. Missing buckets count as zero. The table uses the plastic base $\beta^3=\beta+1$.

| $n$ | $e_n$ | $|H_n|$ | $f=0$ | $f=1$ | $f=2$ | $E_n$ | $U_n$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 23 | 23 | 0 | 23 | 0 | 0 | 0 |
| 22 | 23 | 529 | 44 | 485 | 0 | −44 | 44 |
| 12 | 35 | 35 | 4 | 31 | 0 | −4 | 4 |
| 24 | 35 | 875 | 24 | 847 | 4 | −20 | 28 |
| 28 | 40 | 2,560 | 4 | 2,486 | 70 | 66 | 74 |
| **29** | **3,481** | **3,481** | **29** | **3,423** | **29** | **0** | **58** |

The [earlier counterexample](https://github.com/Foundation-0/math0/pull/622#issuecomment-8272406035) changes age at fixed level. **Age 29 cancels inside a single age.** The interpretation of missing buckets as swaps uses the two-lift bound below. This does not give $\Delta(3481)=58$.

### T2 · A finite graph independent of the denominator

Take $s=0$ for plastic and $s=1$ for Tribonacci, with $f(X)=X^3-sX^2-X-1$. For two distinct periodic lifts track the signed gap $\delta=x-y=a+b\beta+c\beta^2$ and the two digit memories. An edge with digits $u,v$ sends

\[
 (a,b,c)\longmapsto(c-u+v,\ a+c,\ b+sc).
\]

Enforce $0<|\delta|<1$. A zero gap cannot occur because the orbit is periodic. For plastic, a 1 forces four zeros. For Tribonacci, 111 is forbidden. For cyclic words the only additional exclusions are rotations of $(10000)^\infty$ and $(110)^\infty$ respectively. Partition each suffix into blocks of length 5 or 3. The maximal block value sums geometrically to 1, and equality requires every block maximal. This also proves sufficiency of the digit rules.

**Why the finite cutoff is safe.** At the complex conjugate $\alpha$, $|\alpha|=\beta^{-1/2}<7/8$. Summing the past digit differences gives $|\delta(\alpha)|<8$. Lagrange interpolation gives $c=\sum_r\delta(r)/f'(r)$ and $b=\sum_r(r-s)\delta(r)/f'(r)$ over the three roots. Here $4<f'(\beta)<6$ and $|f'(\alpha)|^2=|\operatorname{disc} f|/f'(\beta)>4$ using 23 or 44 and the root brackets below. Hence $|c|<9,\ |b|<17$. The script takes 10 and 18, encloses the real root with integers and keeps possible $a$'s. Constant gaps are impossible.

Delete sources and sinks, then keep only edges on closed walks for the return calculation. Identify $(\delta,i,j)$ with $(-\delta,j,i)$ and record a minus on every change of order. A closed walk in this quotient lifts after at most two laps. The infinite digit streams then determine the real points uniquely. The forced gap agrees with their difference since a periodic solution of the homogeneous difference equation $z_{t+1}=\beta z_t$ is zero.

| Base | After source/sink deletion, vertices / arrows | Recurrent unordered vertices | Branch and first returns, in the order of the two original streams | Order |
|---|---:|---:|---|---|
| Plastic | 52 / 62 | 8 main + 5 excluded | $\beta^2-\beta$, cooldowns $(0,2)$, words $(0100,0000)$ or $(10000,00100)$ | $4^-,5^+$ |
| Tribonacci | 14 / 18 | 7 | $2-\beta$, preceding run lengths $(0,1)$, words $(010,001),(110,101),(1001,0110)$ | $3^+,3^+,4^-$ |

**Endpoint and multiplicity attacks.** In plastic the separate 5-cycle and the repetition of the length-5 branch both encode endpoint phases. With any length-4 block, over a full ordered return the two strands share the alternating swaps equally and each has density of ones below $1/5$. In the main component the positive gaps are $\beta-1,\beta^2-\beta,1+\beta-\beta^2,2-\beta^2$. The only possible sum of two that is another gap is the first plus the last. In descending order the first has lower cooldown 3 while the last has upper cooldown 0 or 2. In reverse order the last has lower cooldown 4 while the first has upper cooldown 0 or 1. **A middle point is impossible.** Thus $m_c\le2$.

In Tribonacci the second length-3 return alone gives the excluded endpoint orbit. All other mixtures have density below $2/3$ on both strands. The first length-3 return alone gives the three unordered pairs of the unique triple. Its class is fixed and its points cycle, so it contributes **two** surplus points at every age. The four gaps and the triple were already derived in [#567, `3.2–3.4](../pure_math_physics/metallic_clocks_norm_plus_one_higher_degree_and_witt_carry/MANUSCRIPT.md). That triple is the immediate counterexample to blindly counting unordered pairs as surplus.

### T3 · Recover both signs, then vary the module

Let $L_n(F)=[z^n](-zF'/F)$ for $F(0)=1$. A graph in which all cycles go through a branch has $\det(I-zA)=1-\sum_{\rm first\ returns} w z^\ell$ by the disjoint-cycle expansion. Take $w=1$ to count all returns, or the order sign to count the trace. The logarithmic derivative counts walks with a distinguished starting time. Remove the endpoint and correct the triple as above.

| Base | Unsigned surplus $U_n$ | Signed discrepancy $E_n$ |
|---|---|---|
| Plastic | $L_n(1-z^4-z^5)-5[5\mid n]$ | $L_n(1+z^4-z^5)-5[5\mid n]$ |
| Tribonacci | $L_n(1-2z^3-z^4)+2-6[3\mid n]$ | $L_n(1-2z^3+z^4)-1-3[3\mid n]$ |

The signed column recovers [#622](https://github.com/Foundation-0/math0/pull/622) independently. The script includes the extra plastic 5-cycle in its raw trace and therefore subtracts 10 there. Direct bucket counts and the corrected graph agree for **every** plastic age 1–29 and Tribonacci age 1–14. The bucket estimate uses the fibre caps, so the two routes test the return calculation without independently proving those caps.

**N1 · A sharp law after deleting the scalar-denominator assumption.** Define

\[
 M_\beta(X)=\max_{H\ \mathrm{finite}\ R\text{-submodule},\ \#H\le X}D(H),\qquad
 a_\beta=\log_\beta\lambda,
\]
where $\lambda>1$ solves $\lambda^5=\lambda+1$ for plastic or $\lambda^4=2\lambda+1$ for Tribonacci. The candidate theorem for these two bases is

\[
 \boxed{M_\beta(X)\asymp X^{a_\beta}},\qquad
 \boxed{\tfrac12<a_\beta\le\omega(\beta)\le 3a_\beta<\tfrac53},
 \qquad
 \omega(\beta)=\limsup_{q\to\infty}\frac{\log\max(1,\Delta(q))}{\log q}.
\]

1. **Lower bound.** The main return lengths are coprime. The positive singularity at $1/\lambda$ is simple and unique on its circle by the equality case of the triangle inequality. Thus $U_n\sim\lambda^n$. Also $\#H_n=|N(\beta^n-1)|\sim\beta^n$. Choosing $n$ a fixed number of steps below $\log_\beta X$ gives the lower bound for every large $X$. Taking the integer $q=\#H_n$ gives the scalar lower bound since $q$ kills every class in $H_n$.
2. **Upper bound.** Lift $H$ to its inverse image $\Lambda\supset R$. If $0\ne z\in\Lambda$, then $zR\subseteq\Lambda$ and $[\Lambda:zR]=\#H\,|N(z)|\ge1$ by covolumes. Two lifts with the same first $k$ digits have real difference below $\beta^{-k}$ and complex difference below 8. Thus $k=\lceil\log_\beta(64\#H)\rceil$ identifies each lift uniquely. Every surplus point belongs to a distinct-lift pair. A length-$k$ path specifies both prefixes and hence at most one ordered pair. There are $O(\lambda^k)$ such recurrent paths by the same first-return recurrence, with bounded initial and final pieces. This proves the upper bound. Setting $H=q^{-1}R/R$ costs $\#H=q^3$.
3. **Strict exponents without fitted slopes.** In thousandths, $(\beta,\lambda)$ lie in $(1324,1325)\times(1167,1168)$ or $(1839,1840)\times(1395,1396)$. In each box $\lambda^2>\beta$ and $\lambda^9<\beta^5$ by integer powers. As a separate upper check, on the larger trimmed graph take $v=A^{45}\mathbf1$. The maximum component ratios $(Av)_i/v_i$ are $769/641$ and $861505/615769$, both below $\beta^{2/3}$ in their respective bases.

This would answer the **upper-bound part** of #622 Question 1 for both cubics. The precise scalar limsup remains open. Passing from $H_n$ to the whole scalar grid can add many unrelated periods.

### T4 · Make the count executable without traversing the grid

[astra_mesh.py](astra_mesh.py) uses the equal magnitudes of the two contracting conjugates. For $h=\lceil\log_\beta q\rceil$ take a length-$3h$ branch path. Write $w$ for the larger endpoint's digit polynomial in descending powers. Then

\[
 z=q\beta^{2h}x\in R,\qquad L=q\beta^{-h}w,\qquad
 L\le z<L+1,\qquad |z(\alpha)|<3 .
\]

Indeed $q|\alpha|^{2h}\le1$. The backward digit sum is bounded by $1/(1-|\alpha|^5)$ or $(1+|\alpha|)/(1-|\alpha|^3)$, using $|\alpha|<7/8$ or $<0.74$. Interpolate around the real-only embedding $(L,0,0)$. The coefficients of $\beta,\beta^2$ are within $4,4$ of $( (\beta-s)L,L )/f'(\beta)$ for plastic and $7,4$ for Tribonacci. The interval fixes the constant coefficient. Recover $qx=\beta^{-2h}z$ and its partner using the branch gap.

The list deliberately overcounts. Iterate the actual two greedy maps, stopping at the first revisit to the candidate set within five steps. Every genuine pair cycle visits the branch that often. Every cycle of the resulting partial map is genuine because the actual unordered pair returns. Sum the elapsed lengths of cycle edges and subtract one for the Tribonacci triple when $2\mid q$. This yields a candidate $\widetilde O(q^{3a_\beta})$ algorithm for fixed base, allowing sorting and algebraic comparisons on $O(\log q)$-bit coefficients. The script uses a finite root enclosure and stops if a floor is undecidable at that precision. A general implementation must refine it. The norm bound on a nonzero integer polynomial of degree at most two evaluated at $\beta$ gives separation inverse polynomial in the coefficient height.

| Base | $q$ | Distinct branch prefixes | Candidate pairs at branch | Unordered cycle lengths, with multiplicities | $\Delta(q)$ |
|---|---:|---:|---:|---|---:|
| Plastic | 23 | 286 | 6,125 | $2\times22$ | 44 |
| Plastic | 35 | 457 | 10,515 | $4,24,4\times48$ | 220 |
| Plastic | 40 | 769 | 16,687 | $4,14,2\times28$ | 74 |
| Plastic | 59 | 1,280 | 28,599 | $2\times58$ | 116 |
| Plastic | 100 | 3,129 | 66,350 | $4,14$ | 18 |
| Tribonacci | 14 | 201 | 3,960 | $3,6$ | 8 |
| Tribonacci | 28 | 547 | 11,123 | $3,4,6$ | 12 |

All 13 plastic and 18 Tribonacci values in the [pinned census](../portal_math0_622_pisot_lefschetz/t0_pr622/studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/CERTIFICATES.json) agree, as do the [separate levels 23 and 35](../portal_math0_622_pisot_lefschetz/MATH0_622_TOMOGRAPHY_CONVERGENCE_WHYPEEL.md). At 35 the four 48-cycles contribute exactly the $220-28=192$ missed by $U_{24}$. Timing on these tiny inputs does not establish a speed advantage.

**Priority boundary.** [Akiyama and Sadahiro](https://math.tsukuba.ac.jp/~akiyama/papers/Min_pisot.pdf#page=14) already give the plastic tile boundary dimension. [Minervino and Steiner](https://arxiv.org/abs/1310.1277) study boundary graphs and tilings, and [Sidorov](https://arxiv.org/abs/math/0006159) studies arithmetic codings. [#567](https://github.com/Foundation-0/math0/pull/567) even contains the Tribonacci return lengths. [#576](../codex_cloud_blitz_dec31/local_10c_higher_clocks/LOCAL10C_HIGHER_CLOCKS_RESULT.md) already counts periodic subsets with a denominator-dependent graph. The candidates worth a priority search are the unsigned arithmetic identities, the extremal index law and the sparse integer-grid enumeration. A boundary of measure zero alone gives no such count on a prescribed grid.

## 2 · Fluid PDE & continuum equilibrium

**T1 · Pin the experiment.** Observe $w=(1,0,-1)^\top$. Allow zero-sum shocks at each resolution $m=3,7,12$ with one budget $\sum_m\|u_m\|^2\le1$. The incidence experiment in [astra_actor.py](astra_actor.py) takes $B_m=I,P,PQ$ respectively. With $C_m=I-\mathbf1\mathbf1^\top/m$, Cauchy–Schwarz gives

\[
 \sup (w^\top\sum_m B_m u_m)^2=w^\top\left(\sum_m B_m C_m B_m^\top\right)w .
\]

Choose shocks proportional to $C_mB_m^\top w$ with a common normalization to attain it.

**T2 · Match every interval.** Use consecutive fibre sizes $(1,2,4)$ for $P$ and either A $(2,2,4,1,1,1,1)$ or B $(4,1,1,1,1,2,2)$ for $Q$. Disjoint rows give identical sorted squared singular values in both arrangements.

| Aggregation | $P$ | $Q$ | $PQ$ |
|---|---|---|---|
| Sums | 1,2,4 | 1,1,1,1,2,2,4 | 2,4,6 |
| Row means | 1/4,1/2,1 | 1/4,1/2,1/2,1,1,1,1 | 3/16,1/4,1/2 |

**T3 · Retain alignment.** Unrestricted forcing sets $C_m=I$. Then the Gramian is diagonal and its maximum entry gives the worst squared gain over unit readouts.

| Aggregation | Unrestricted diagonal | Maximum | Zero-sum gain² for $w$ |
|---|---|---:|---:|
| Sums A | 4, 9, 9 | 9 | 239/21 |
| Sums B | 6, 5, 11 | 11 | 323/21 |
| Means A | 5/2, 27/16, 3/2 | 5/2 | 4 |
| Means B | 9/4, 2, 23/16 | 9/4 | 59/16 |

**T4 · `RE_ENTER_PORTAL`** B leads by 4 for sums. A leads by $5/16$ for means. The Gramian is N0. The matched reversal (N1) kills prediction from interval spectra alone. Test a fixed physical observable with the energy norm and divergence-free shocks under refinement. No continuum or blowup conclusion follows.

## 3 · Long context, quantization & graph inference

**T1 · Lose a sign.** [astra_cliff.py](astra_cliff.py) rounds inputs to nearest-even and accumulates exactly. In units of $1/8192$ the dot is $t=1-2d$. The frame takes sums and differences of the first two coordinates and halves the transformed key pair. Swapping coordinates 2 and 3 on both sides hides the cancellation.

| $d$ | Exact | FP16 / BF16 | FP32 | Frame | Hidden frame | Ozaki 6 |
|---|---:|---:|---:|---:|---:|---:|
| −1 | 3 | 8193 | 1 | 1 | 8193 | 3 |
| 1 | −1 | 8193 | 1 | 1 | 8193 | −1 |
| 4 | −7 | 8193 | 1 | −7 | 8193 | −7 |
| 11 | −21 | 8193 | 1 | −23 | 8193 | −21 |

**T2 · Change shear.** Age $j$ scores $a_jt-512$ with $a_j=r^j+gjr^{j-1}$ from the readout $(1,1)J^j(0,1)^\top$ of $J=\left(\begin{smallmatrix}r&g\\0&r\end{smallmatrix}\right)$ and $r=2047/2048$. Sentinel $-1$ scores zero and wins ties. Set every 128th $d=1$, others $4+(37j\bmod23)$. FP16/BF16 fail at $N=1$. FP32 and frame survive $g=0$ through 2048 but first fail at **731 and 768** for $g=1$. Setting $d_{255}=-1$ moves both failures to 256. Ozaki agrees throughout all five panels.

**T3 · Enumerate possible winners.** Union the argmaxes over all compatible inputs, allowing each key independently $d\in\{-1,1,4,\ldots,26\}$. At $g=1$ a positive key beats zero starting at $j=186$. Each eligible ambiguous key wins if it alone is positive. All negatives realize the sentinel. The loose frame guard tests $a_j(\hat t+4)\ge512$. Cap $\hat t+4$ at 3 for the tight guard and use 3 alone when hidden. The extra bit records $d<0$ before rounding.

| $N=2048$ | Exact | Tie replay | Possible winners incl. sentinel | Exact reads loose / tight / bit |
|---|---:|---:|---:|---:|
| Sparse negatives | −1 | 2047 | 16 | 16 / 15 / 0 |
| Positive at 255 | 255 | 2047 | 16 | 16 / 15 / 1 |
| Same, hidden | 255 | 2047 | 1863 | 1862 / 1862 / 1 |
| All $d=1$ | −1 | 2047 | 1863 | 1941 / 1862 / 0 |

**T4 · `RE_ENTER_PORTAL`** On the dense negative input any skipped eligible key could change the answer without changing the code. Thus 1,862 individual exact reads are necessary for certainty with that code alone. Universal sparsity fails (N2). Charge bit generation and traffic before claiming speedup.

## 4 · Algebraic logic, $I_1$ & non-erasing computation

**T1 · Fixed square.** NOR gives Boolean operations, so singleton images partition the square and define an inverse image map on pairs. Composition with the full relation on either side forces separate coordinate maps. Products through each middle label require a common preimage of that label. On a fixed finite square the maps are therefore identical permutations.

**T2 · Vary occurrences.** For ancestry $f:Y\to X$, pull back relations along $f\times f$. NOR always commutes. Composition restricts middle witnesses to $f(Y)$. For each new size 3 through 8, [astra_actor.py](astra_actor.py) finds **0/81** broken atom products onto three labels and **4/81** when label 2 disappears, one per surviving endpoint pair through 2.

**T3 · Count equality.** Equality pulls back to the kernel equivalence. Fibres $(1,2,4)$ give 21 pairs on seven occurrences, 14 off diagonal. Both composites in §2 give $2^2+4^2+6^2=56$ pairs on twelve occurrences.

**T4 · `HOLD_NO_PR`** Literal equality forces injectivity and kills duplication. Ancestry preserves descendants, but this N0 mechanism supplies neither a membership-fixing actor nor a rewrite simulation.

## 5 · Recursive self-improvement

**T1 · Match proposals.** [astra_rsi.py](astra_rsi.py) finds one perfect policy among 108 on [384 frozen development cases](../portal_enuminous/clones/RSI/examples/frozen_demo/development_cases.json). Base $(1,1,0,0,1)$ scores $-315$, trap $(2,2,1,1,0)$ scores 199. Mutate one uniform coordinate of $(x,y-kx\bmod3,r,b,c)$ uniformly to another value. Decode and accept strict improvements only, giving kernel $K_k$.

**T2 · Persist or refresh.** For perfect-score indicator $v$, holding a fair chart gives $H_n=(K_a^n+K_b^n)v/2$. Redrawing gives $R_n=((K_a+K_b)/2)^nv$. Initial laws agree, yet $H_2-R_2=(K_a-K_b)^2v/4$. At the trap $(0,1)$ gives $19/200$ versus $39/400$, while $(1,2)$ gives $1/10$ versus $39/400$. The sign reverses.

**T3 · Count parents with unequal probabilities.** Base first succeeds at step 4 with probability $7/2500$ under all four laws.

| Charts | 1 | 2 | 3 | 4 | 5 | 10 | 64 | Base step 5 H / R |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| 0,1 | 0 | 6 | 35 | 81 | 100 | 100 | 100 | 251/25000 / 99/10000 |
| 1,2 | 0 | 4 | 29 | 72 | 96 | 100 | 100 | 241/25000 / 31/3125 |

**T4 · `RE_ENTER_PORTAL`** Exact floors of base success per million at step 64 follow. The last columns fix 32 steps per chart. Reversing charts 1 and 2 changes the reported floor by 314,640. Equal initial proposal laws do not imply equal conditional laws after selection. Include chart history in the state. No holdout was used.

| Charts | H | R | Forward | Reverse |
|---|---:|---:|---:|---:|
| 0,1 | 584469 | 941242 | 844693 | 934975 |
| 1,2 | 412953 | 424527 | 576483 | 261843 |

## Final ranking · Phase 1

| Rank | Frontier | Route | Next test |
|---:|---|---|---|
| 1 | Arithmetic geometry · Pisot clocks | **`ESCALATE_TO_PROVER`** | Prove the unsigned identities and extremal index law. |
| 2 | Long context and graph inference | `RE_ENTER_PORTAL` | Measure winner sets and bit traffic on real keys. |
| 3 | Recursive self-improvement | `RE_ENTER_PORTAL` | Repeat matched schedules on a second task. |
| 4 | Fluid PDE and equilibrium | `RE_ENTER_PORTAL` | Test projected gain under refinement. |
| 5 | Logic and non-erasure | `HOLD_NO_PR` | Require a rewrite invariant beyond fibre sizes. |

**First falsifier.** Independently bucket plastic fixed words for ages 30–35. Compare $\sum_c|f_c(n)-1|$ with $L_n(1-z^4-z^5)-5[5\mid n]$. A mismatch after endpoint correction, a third lift or a genuine pair cycle missing the branch stops escalation pending repair.
