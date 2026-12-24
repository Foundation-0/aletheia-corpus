# High-EV roadmap: five strikes for the exact-certificate pipeline

**Evidence labels.** PROVED: a complete argument is written here, not yet independently audited. EXACT: checked over the integers or rationals. FLOAT: numerical evidence only. LIT: from a short literature search on 2026-12-22, mostly abstracts; novelty is provisional throughout. Probabilities are judgement, not measurement.

**The three decisions that matter**

1. Publish the uniform odd-girth theorem first. The pilot mechanism gives a complete short proof that $D_2(G)\le 2N^2/k^2$ for every $k$.
2. Do not work on the Bollobás-Nikiforov inequality itself. A weighted proof with a Lean development was announced in September 2026. Publish our exact counterexample to its rank-3 analogue instead.
3. Make three-charge Maxwell the moonshot. The proved bound is now 6, the target is 4, and that gap is exactly "two minima or one".

## 1. Honest diagnosis

### The real edge

- **Turning a finite inequality into a theorem.** The $k=5$ certificate (1,359 orbits, 11 blocks, 234 positive pivots, 190 tight orbits) needed the correct tight face, including split cuts, before rounding could work. Finding that face is a scarcer skill than running an SDP.
- **Stationarity at an extremal weighting.** Maximising the cheapest-cut cost $F$ over vertex weights gives a mixture of minimum cuts in which every supported vertex has expected same-side degree $2F$. This held four-point certificates together at $k=5$. Strike 1 shows that it also proves theorems without any SDP.
- **Catching false certificates.** A 2026 preprint claiming the $N^2/25$ bound for small multiples of five withdrew the claim because its order-10 flag certificate was invalid ([arXiv:2606.28041](https://arxiv.org/abs/2606.28041)). Our own zero-margin false pass at $k=5$ was the same class of error, and we caught it.
- **Sharp obstructions.** The union-closed constants $27/55$ and $23/47$ came with witnesses that end the method. That is a repeatable product.

### The traps

| Tempting path | Why it is negative EV now |
|---|---|
| Rank-2 Bollobás-Nikiforov | Claimed for all nonnegative edge weights, with Lean ([MathWorld entry](https://mathworld.wolfram.com/Bollobas-NikiforovConjecture.html)). Specialist review was still pending on 12 September 2026. |
| Square energy, $\min(s^+,s^-)\ge n-1$ | A July 2026 preprint claims the full conjecture (arXiv:2607.18031). Audit it before extending joins to more classes. |
| General Maxwell bound $(n-1)^2$ | False: five charges with at least 24 nondegenerate critical points ([arXiv:2607.27197](https://arxiv.org/abs/2607.27197)). Only $n=3$ and $n=4$ are sensible targets. |
| $k=6$, then $k=7$, by larger certificates | Pattern growth is steep and each case teaches less. Run $k=6$ only with the new rows from Strike 1. |
| Union-closed by more fixed weights | Our witnesses $F_m$ already defeat every fixed weighting on the base points. |
| More search heuristics in Verge | The ablations credit exact algebra. Verge needs real instances, not new operators. |

## 2. Five ranked strikes

### Strike 1. A uniform odd-girth theorem for all $k$

**Target.** For odd girth at least $2k+1$, prove $D_2(G)\le C\,N^2/k^2$ with explicit $C$, moving towards the conjectured $N^2/(2k+1)^2$, which is asymptotically $C=1/4$.

**Status.** LIT: we have $k=3,4,5$; $k=2$ is open. The search found no explicit uniform constant, but the older literature on covering short odd cycles (Komlós; Győri, Kostochka and Łuczak) must be read before any novelty claim.

**Theorem (PROVED here).** If $G$ has odd girth at least $2k+1$, then $D_2(G)\le 2N^2/k^2$.

*Proof.* Choose probability weights $x$ maximising the cheapest-cut cost $F$, and assume $F>0$. By stationarity, some mixture of cheapest cuts gives every supported vertex expected same-side degree $2F$. Fix a supported root. Let $s_i$ be the weight of the sphere of radius $i$, let $W_i=s_0+\dots+s_i$ be the ball weight, and let $e_i$ be the edge weight between spheres $i$ and $i+1$, for $0\le i\le k-1$.

1. An edge inside a sphere of radius $j\le k-1$ would give an odd closed walk of length $2j+1\le 2k-1$. So each such sphere is independent, and parity of distance properly 2-colours the ball of radius $i$.
2. Recolour the ball by parity, in either orientation, and leave the outside alone. Every boundary edge is monochromatic in exactly one orientation, so one orientation costs at most $e_i/2$ on edges touching the ball. A cheapest cut therefore has monochromatic weight at most $e_i/2$ touching the ball.
3. That weight is at least half the same-side degree sum over the ball. Averaging over the mixture gives the **ball inequality** $F\,W_i\le e_i/2$.
4. Since $e_i\le s_is_{i+1}\le (s_i+s_{i+1})^2/4$, we get $W_{i+1}-W_{i-1}\ge 2\sqrt{2FW_i}$, with $W_{-1}=0$.
5. Put $c^2=F/2$. Then $W_0\ge 0$, and $i=0$ gives $s_1\ge 2F\ge c^2$. If $W_{i-1}\ge c^2(i-1)^2$ and $W_i\ge c^2i^2$, then $W_{i+1}\ge c^2(i-1)^2+4c^2i=c^2(i+1)^2$.

Hence $1\ge W_k\ge k^2F/2$. Uniform weights give $D_2(G)/N^2\le F\le 2/k^2$. $\square$

**What the pilot revealed** (`p1_ball_switching.py`)

- EXACT: no violation of the ball inequality, of $F\le 2/k^2$, or of the conjectured bound on 110 circulants with $5\le n\le 17$.
- The ball inequality is nearly tight where it should be. On $C_7,C_9,C_{11},C_{13},C_{15},C_{17}$ the worst ratio is $5/7,\,7/9,\,9/11,\,11/13,\,13/15,\,15/17$, that is $(2k-1)/(2k+1)$.
- **Killed path:** sharpening the recurrence alone. The profile $s_0\to0$, $s_1=s_2=2F$, $s_3=s_4=4F$, $s_5=s_6=6F$ and so on meets every one-root constraint with equality and has $W_k\approx k^2F/2$. One root and $e_i\le s_is_{i+1}$ cannot beat $C=2$ asymptotically.
- **Surviving mechanism:** on a cycle blow-up $e_i=s_is_{i+1}/2$ for $i\ge1$. The bipartite graphs between consecutive spheres have density $1/2$, not 1. Averaging over roots must recover that factor.

**Honest limit.** The $k=5$ theorem already gives $N^2/121$ for all larger $k$. So $2/k^2$ is new information relative to our own work only for $k\ge16$. A constant of $C=1$ would help from $k=12$.

**Unfair advantage.** The stationarity lemma and the blow-up lemma are already written and audited for $k=5$.

**Stage-1 gate (1 to 2 days).** (a) Independent blinded audit of the proof above. (b) Pose the two-root problem as a finite exact LP or SDP for $k=3,4,5$ and compute its best $C$. **Kill** the constant-improvement branch if an exact feasible two-root profile still has $C\ge 2-10^{-2}$ at $k=20$. The theorem with $C=2$ survives either way.

**Expected value.** Publishable uniform theorem: 85%, subject to the priority check. Constant $C\le1$: 30%. Sharp $1/(2k+1)^2$ for all $k$: 3%.
**Deliverable.** Writeup "Odd girth forces near-bipartiteness: an explicit bound for every $k$", plus a Lean PR with four lemmas: stationarity, parity switching, ball inequality, recurrence. No SDP data is needed, so this is our cheapest strong formalisation.

### Strike 2. The spectral Turán inequality stops at two eigenvalues for weighted graphs

**Target.** Let $A\ge0$ be symmetric with zero diagonal and support in a graph of clique number $\omega$. The weighted Bollobás-Nikiforov inequality bounds the two largest positive eigenvalues by $\lambda_1^2+\lambda_2^2\le(1-1/\omega)\|A\|_F^2$. Elphick, Linz and Wocjan conjectured, for unweighted graphs, that the $\omega$ largest positive eigenvalues may be used ([arXiv:2101.05229](https://arxiv.org/abs/2101.05229)). Decide what survives at three eigenvalues.

**Exact reformulation (PROVED here).** For each graph, the best weighted constant for $\ell$ eigenvalues equals
$$\sup_{x_1,\dots,x_n\in\mathbb R^\ell}\ \frac{\sum_{i\sim j}\langle x_i,x_j\rangle_+^2}{\sum_{i,j}\langle x_i,x_j\rangle^2}.$$
One direction takes $X=\sum_{i\le\ell}\lambda_i^+v_iv_i^\top$ and applies Cauchy-Schwarz to $\langle A,X\rangle=\|X\|_F^2$. The other takes $A_{ij}=(X_{ij})_+$ on edges and uses $\langle A,X\rangle\le(\sum_{i\le\ell}(\lambda_i^+)^2)^{1/2}\|X\|_F$.

**What the pilot revealed** (`p5_vector_ms.py`, `p5b_vector_ms.c`, `p5c_elw.c`, `v5_exact_witness.py`)

- FLOAT: at rank 2 the supremum found is $1/2$, $2/3$, $3/4$ for $\omega=2,3,4$, with 2,000 trials each. This agrees with the announced theorem.
- FLOAT control: at rank 3 and $\omega=2$, $C_7$ gives $0.50785>1/2$. The conjecture uses at most $\omega$ eigenvalues, so this is not a counterexample to it.
- **EXACT, new:** at rank 3 and $\omega=3$ there are 11 integer vectors on a $K_4$-free graph with 35 edges and ratio
$$\frac{466042}{696303}=0.66931\ldots>\frac23.$$
The direct weighted extension of the conjecture is therefore false at $\ell=\omega=3$. FLOAT ascent reached $0.670345$.
- **Surviving question:** restricted to vertex weights, which model blow-ups of unweighted graphs, 100 trials at $\ell=\omega=3$ stayed at $2/3$. The witness does **not** refute the unweighted conjecture.

The witness, vertices 0 to 10:

```
X = (10,2,-6) (-5,-4,-10) (9,-2,-7) (-2,-6,-10) (-5,5,-6) (-2,10,-7)
    (4,-6,-8) (-3,4,-5) (3,10,-5) (-7,1,-10) (8,7,-6)
E = 0:2,4,6,7,8,9,10  1:3,4,6,7,8,9,10  2:3,4,5,6,7,10  3:5,6,8,9
    4:5,8,9  5:7,8,9,10  7:8,9  8:10  9:10
```

**Unfair advantage.** This is a rational Gram problem with a finite witness, which is Verge's native format. The unweighted question becomes a structured search over blow-ups.

**Stage-1 gate (1 day).** Re-verify the witness with zero shared code, then minimise the number of vertices. Next, search vertex-weighted $K_4$-free graphs on at most 11 vertices at $\ell=3$. An exact value above $2/3$ refutes the unweighted conjecture after clearing denominators into a blow-up. **Kill** the refutation branch after one exhaustive pass over maximal $K_4$-free graphs on at most 9 vertices.

**Expected value.** Publishable obstruction note: 85%. Refutation of the unweighted conjecture: 5%. Positive theorem for a natural class at $\ell=3$: 20%.
**Deliverable.** Short note "Two eigenvalues and no more", with a tiny Lean PR: integer Gram matrix, clique check by `decide`, one rational comparison.

### Strike 3. Maxwell's problem for three positive charges: from 6 to 4

**Target.** Three positive Coulomb charges have at most 4 equilibria, all assumed nondegenerate.

**Status.** LIT: the bound was improved from 12 to 6 in 2026 by Gabrielov, Novikov, Novikov and Shapiro ([arXiv:2607.28785](https://arxiv.org/abs/2607.28785)). Expect competition.

**Reduction.** Equilibria lie in the triangle, at points with barycentric coordinates $\mu_k\propto q_k/r_k^3$. With $S=\sum\mu_ku_ku_k^\top$ and unit vectors $u_k$, the planar Hessian is a positive multiple of $3S-I$. Since $\operatorname{tr}S=1$, its trace is positive and there are no planar maxima. Morse counting gives
$$\#\{\text{equilibria}\}=2+2\,\#\{\text{minima}\}.$$
So the known bound 6 says "at most two minima", and Maxwell's 4 says "at most one". Minima occupy $M=\{9\det S>2\}$. The conjecture is therefore equivalent to injectivity of the charge map $x\mapsto[\mu_kr_k^3]$ on $M$. If $M$ is a disc with well-behaved closure, it is enough that the image of $\partial M$ (the caustic) is a simple closed curve.

**What the pilot revealed** (`p4_maxwell.py`, `p4b_cusps.c`, `p4c_dual.c`)

- EXACT: $\det S=\dfrac{D^2\mu_1\mu_2\mu_3\sum\mu_kr_k^2}{r_1^2r_2^2r_3^2}$, with $D$ twice the triangle area. Zero failures in 500 random rational draws, degenerate triangles skipped.
- FLOAT, 250 triangles: exactly 3 cusps every time (750 in total), all of the expected type, no caustic self-intersection, and $M$ never empty. The quartic cusp invariant never rose above $-110.29$.
- FLOAT, 100 of these on a finer test: $M$ connected and convex, tangent direction monotone, total turning $\pi$.
- **Two artefacts, both explained.** A coarse grid reported disconnected $M$ in 15 of 250 cases; the finer test, run on 8 of those, found one component each time. At 720 rays one triangle failed monotone turning; at 2,160 rays none did.
- **Not completed:** the direct two-minima search hit its 24 second limit, so it contributes no evidence.
- **Surviving mechanism:** three cusps plus monotone half-turn. That it forces a simple caustic is a lemma still to be proved, not a fact to be assumed.

**Unfair advantage.** The point-charges work already has the locus $q_k=\kappa\mu_kr_k^3$, the exact Hessian determinant and the pitchfork.

**Stage-1 gate (2 days).** (a) Prove or refute the lemma "three cusps, monotone tangent, total turning $\pi$ implies simple". (b) Clear radicals and write the monotonicity condition as a polynomial inequality on $\partial M$. Certify it exactly along the isosceles family. **Kill** if one triangle shows a fourth cusp, a sign change stable under refinement, or a self-intersection, confirmed in interval arithmetic. A confirmed self-intersection would point to two minima, hence a counterexample, so the kill is itself a result.

**Expected value.** Full bound of 4: 12%. Theorem for isosceles or near-equilateral triangles: 45%. Clean equivalence note with exact identities: 85%.
**Deliverable.** Writeup "Maxwell's three charges: one minimum or two", and a Lean PR containing the determinant identity and the trace argument.

### Strike 4. Erdős Problem 23 in the middle density window

**Target.** Triangle-free graphs: improve $N^2/23.5$, and ideally prove $N^2/25$ for edge density $2e/N^2$ in $(0.2486,\,0.3197)$, the range left open by Balogh, Clemen and Lidický ([arXiv:2103.14179](https://arxiv.org/abs/2103.14179)).

**What the pilot revealed** (`p2_orbits.c`, `p2_window.c`)

- Cut-labelled triangle-free orbits (FLOAT Burnside sum with integral output): 56, 212, 1,031 and 6,222 for 4, 5, 6 and 7 points. The six-point problem is **smaller** than our certified $k=5$ problem (1,359 orbits).
- FLOAT, 60 random maximal triangle-free graphs on 5 to 11 vertices: the unrestricted maximum is $1/25$ at density $0.4$, which is $C_5$. Restricted to density at most $0.3197$, the best found is $0.02811=1/35.6$.
- **Killed path:** rounding on the $C_5$ tight face. $C_5$ lies outside the window and nothing near-extremal was found inside.
- **Surviving mechanism:** a strict inequality with apparent slack of about 30%, so a strictly feasible certificate could round easily. The sample is small and is only a lower bound on the true maximum.

**Unfair advantage.** Cut labels plus stationarity bought a whole sampled point at $k=5$.

**Stage-1 gate (2 days).** Six points, cut labels, stationarity and ball rows, density constraint included. Run two controls first: the code must **fail** at $1/25.5$ without the density constraint, and redundant minimum-cut rows must be absent. **Go** to seven points only if six points beats $1/22$ in the window. **Kill** if seven points cannot reach $1/23.5$. One subtlety needs settling on day one: stationarity under a density constraint carries an extra multiplier, so the identities from $k=5$ do not transfer verbatim.

**Expected value.** New record constant: 20%. Closing the window, and hence $N^2/25$ after blow-up: 6%. Quantified wall for cut-labelled flags: 60%.
**Deliverable.** Certificate, two verifiers, and a writeup. Lean only for a final bound below $1/23.5$.

### Strike 5. Sparse halves at higher odd girth

**Target.** Odd girth at least $2k+1$ implies some $\lfloor N/2\rfloor$ vertices span at most $\dfrac{N^2}{2(2k+1)^2}$ edges. Start with $k=3$ and $N^2/98$.

**Status.** LIT: for $k=2$ this is Erdős's $N^2/50$ conjecture, recently proved for minimum degree above $N/3$ ([arXiv:2612.17292](https://arxiv.org/abs/2612.17292)). Bedenknecht, Mota, Reiher and Schacht treated higher odd girth under structural hypotheses. We found no unrestricted $N^2/98$ theorem. Read their paper first.

**What the pilot revealed** (`p3_halves.c`, `p3b_halves_sym.c`)

- FLOAT weighted search on at most 12 vertices: best values $1/50$, $1/98$, $1/162$ for odd girth 5, 7, 9, each attained on the cycle and never exceeded (60, 60 and 40 trials).
- Integer enumeration, uniform weights, 246 circulants and generalised Petersen graphs of odd girth at least 7: maximum ratio exactly 1. The cases printed at ratio 1 are all cycles or their blow-ups, such as $C_7[3]$ and $C_{11}[2]$.
- **Favourable contrast:** at $k=2$ the Petersen graph is a second extremal example. No second extremal family appeared for $k\ge3$, so the tight face may be simpler than in the classical problem.
- **Bottleneck:** a rooted random set must have weight exactly $1/2$. If its weight is $w\ge\frac12$, thinning gives cost at least $4w^2h$, where $h$ is the optimum. For $w<\frac12$ no such row is available.

**Unfair advantage.** The $k=3$ orbit list, multiplication tables and verifier can be reused with a new objective.

**Stage-1 gate (2 days).** Build rows only from rooted sets with a certified lower bound $w\ge\frac12$, padding with a uniform random part where needed. Compute the five-point bound at odd girth 7. **Go** if it is below $1/80$. **Kill** if it is above $1/60$, or if any exact weighted graph beats $1/98$. In between, allow one further row family.

**Expected value.** Sharp $N^2/98$: 20%. Nontrivial unrestricted bound: 55%. Counterexample: 2%.
**Deliverable.** Exact certificate, a separate verifier, and Lean by adapting the $k=3$ development.

## 3. Bridges inside the portfolio

1. **Ball inequality into flag certificates.** For the maximising weights, $\frac12e_i(v)-F\,W_i(v)\ge0$ for every root $v$ and every $i\le k-1$. The walk-length colours already determine membership of these balls for $i\le k-1$. Multiplying by a nonnegative flag density at the same root gives new linear rows, affine in $F$ exactly like the 42 stationarity identities. This is the one good reason to attempt $k=6$. **Test:** add the rows to the four-colour $k=5$ problem and see whether the wall between $1/101$ and $1/102$ moves.
2. **Sparse halves to bipartite deletion.** In a $d$-regular graph with $|S|=N/2$, degree counting gives $e(S)=e(V\setminus S)$. Hence $D_2(G)\le2\min_{|S|=N/2}e(S)$, and Strike 5 at $k$ implies the deletion bound at $k$ for regular graphs of even order. A sparse-half counterexample search can therefore be seeded by near-tight deletion instances, and any regular graph violating the deletion bound kills Strike 5.
3. **Moment pushforward to Maxwell.** The `continuum` identity at $p=d=2$ reads $\det S=\sum_{i<j}\mu_i\mu_j\det(u_i,u_j)^2$, which is the origin of the pilot's determinant formula. For $n$ charges in $\mathbb R^3$, the Hessian is a positive multiple of $3S-I$, and $\operatorname{tr}S=1$ gives
$$\det(3S-I)=27e_3(S)-9e_2(S)+2.$$
The degenerate locus is thus written in Gram determinants already formalised in Lean, ready for $n\ge4$.
4. **Verge to rank-3 spectral witnesses.** For fixed directions $\hat x_i$ and weights $p_i=|x_i|^2$, the rank-$\ell$ inequality is copositivity of $(1-\frac1\omega)K-A\circ K^+$, where $K_{ij}=\langle\hat x_i,\hat x_j\rangle^2$ and $K^+$ keeps only positive inner products. Rational directions make this an exact quadratic-form test, so Rayleigh cuts and orbit quotients apply directly. It is a real benchmark with one known violating instance.
5. **Union-closed fibres to circuit decomposition.** The sharp constants are values of finite LPs over fibres, and the witnesses are their dual solutions. For three 3-sets, generate violated fibres on demand instead of listing them all, and let solved-block retention keep tight fibres between pricing rounds. **Control:** recover $27/55$ from the 2,216 fibres and $23/47$ from the 808,154.

## 4. Two-week sequence

| Days | Track A: fast win | Track B: moonshot | Track C: compounding tool |
|---|---|---|---|
| 1 | Blinded audit of the $2/k^2$ proof; zero-shared-code check of the rank-3 witness | Interval-check cusp count on the isosceles family | Implement ball rows; reproduce the $k=5$ certificate unchanged |
| 2 to 3 | Priority search; shrink the witness; start Lean lemmas | Settle the simple-caustic lemma | Four-colour $k=5$ test against the $1/101$ wall |
| 4 to 7 | Publish both notes; two-root LP for $C$ | Polynomial form of monotonicity; exact isosceles certificate | Six-point window run, with both controls first |
| 8 to 10 | Lean PRs with empty axiom lists | Extend from isosceles to a neighbourhood | Go or kill seven points; odd-girth-7 sparse-half run |
| 11 to 14 | Finish $C$ improvement or publish the obstruction | Full proof attempt or publish the equivalence note | Release the row generator with controls; decide on $k=6$ |

**Day-1 pass criteria**

- **Track A:** the auditor reconstructs the ball inequality from the statement alone, and the ratio $466042/696303$ is reproduced from the vectors and edges above. If the proof has a gap, stop publication, not the programme.
- **Track B:** three cusps with interval enclosures at ten rational isosceles shapes. If enclosures are inconclusive, refine once, then change coordinates.
- **Track C:** every ball row evaluates nonnegatively on balanced blow-ups of $C_{11}$, and a deliberately reversed row is rejected.

**Kill gates**

- **Track A:** if the priority search finds an equal or better explicit uniform constant, recast the note as a short formalised proof and move effort to the two-root constant.
- **Track B:** if the simple-caustic lemma is unresolved by day 5, drop to the isosceles theorem.
- **Track C:** if ball rows do not move the four-colour wall by day 3, abandon $k=6$ and use the time on Strike 5.

**Standing rules.** Every search carries a control that must fail. Every tight problem is solved on its declared face. No floating-point threshold is called a wall without an exact dual. Statements are frozen before the blinded audit starts.

**If only one thing gets done:** audit, formalise and publish Strike 1. It is short, it covers every $k$, and its ball inequality feeds Strike 4 and the first bridge.
