# SOP-27 Recursive Why-Peel & Four-Test False-Bedrock Sieve — `duo-frontier` (LPI-171)

**Method:** SOP-25 recursive "Why?" peeling (each answer interrogated again until bedrock or suspect) × SOP-27 four-test sieve on every surprise, negative control, and open boundary:
- **T1** prototype/capacity/bug split — is the effect a proof bug, a capacity limit of the engine/prototype, or intrinsic?
- **T2** basis/metric/representation swap — would changing coordinates, metric, or invariant dissolve it?
- **T3** dual/quotient/inversion flip — would dualizing, quotienting, or inverting the problem dissolve it?
- **T4** explicit true-bedrock certificate — a kernel-verified witness proving the obstruction intrinsic. **Without T4 the claim is tagged `FALSE_BEDROCK_SUSPECT`.**

Sources: `FINDINGS.md`, `REPORT_duo-frontier.md`, `DIALOGUE_duo-frontier.md` (5 turns), `FrontierNegativeControls.lean` (all witnesses kernel-verified, `leanchecker -v` PASS, axioms `⊆ [propext, Classical.choice, Quot.sound]`).

---

## Boundary 1 — Generic $(m+1)$-term `abc`: simultaneous $1+\varepsilon$ vs. `HasRelationOfSize E` (Browkin–Brzeziński)

**Surprise.** `LogJacobianBound` delivers $(1-\tfrac1B)h(x) \le N_{S_x} + \log m + \log\mathrm{rootDiscr}(K) + E/B$ — slope $1+\varepsilon$ on **both** radical and discriminant **simultaneously for all $m\ge2$** — shattering `AbcManyTerms` $\binom m2+\varepsilon$ and Browkin–Brzeziński $2m-3+\varepsilon$ outside `HasRelationOfSize E`; yet BB $x(k)=((2^k-1)^2,-2^{2k},2^{k+1},-1)$ hits `HasRelationOfSize 4`/`3`.

**Why-peel.**
1. *Why do the old bounds scale with $m$?* They iterate 3-term `abc`: $\binom m2$ pairwise (resp. $2m-3$ inductive) applications, **each contributing its own radical term**; the contributions sum.
2. *Why does the direct engine not sum?* The tangent matrix $V=[I_{m-1}\mid-\mathbf 1]$ has **all** maximal minors $\Delta_j=\pm y_j/\prod_{i=1}^m y_i$ sharing the **same rank-1 pole** $\pi_F$ and the **same error function** $\gamma(w)$ (`LEUpToSimplePole`: $|\Delta|_w\le\exp(\gamma_w)|\pi_F|_w^{-1}$). One determinant estimate covers every minor at once.
3. *Why is the surviving coefficient exactly $(1-1/B)$, $m$-independent?* Averaging $\log\max_j|y_j|_w-\sum_i\log|y_i|_w$ over places: the **product formula cancels $\sum_i\log|y_i|_w$ identically**; recovering the omitted coordinate $1=-\sum y_i$ costs $\le\log m$ at infinity, $0$ at finite places. $m$ survives only additively ($\log m$), never as slope.
4. *Why does BB escape?* $x(k)$ lies **on** the relation locus: $V^2+4U(1+U+V)=0$ (norm $13\le2^4$, $x_0$-chart) and $V^2-4U=0$ (norm $5\le2^3$, $x_3$-chart) — there the logarithmic-Jacobian tangent vectors become dependent, the rank-1 pole degenerates, and $h(x)\ge2\log\mathrm{rad}(x)-2\log2$ (kernel-verified) certifies **no exponent $<2$** on that locus.

**Four-test sieve.**
- **T1:** capacity upgrade of the prototype (one simultaneous determinant vs. summed iterations) — not a bug. The BB escape is an intrinsic capacity limit of the rank-1-pole engine **on** the relation locus.
- **T2:** chart swap ($x_0$ vs $x_3$) changes only *which* witness appears (size 4 vs 3), not locus membership — representation swap does **not** dissolve the obstruction; both charts certify it.
- **T3 (quotient/stratification flip):** `HasRelationOfSize E` with bounded $E$ = finitely many bounded-degree, bounded-norm polynomials = a **finite union of proper subvarieties** of the hyperplane $\sum x_i=0$. Subspace-Theorem-style **inductive descent on dimension** would classify *every* exception stratum-by-stratum (each stratum lower-dimensional, carrying its own exponent from its own geometry) — replacing the blunt exclusion with a classification. Open lead.
- **T4:** certificate **exists** for "some exclusion is necessary" (kernel-verified BB family: primitive, $\sum x_i=0$, both relation witnesses, $h\ge2\log\mathrm{rad}-2\log2$) → that sub-claim is `TRUE_BEDROCK`. **No** certificate that $E$ is irreducible or that stratified descent cannot classify the exceptions.

**Verdict:** split. "Exclusion/degradation on the relation locus is necessary" = `TRUE_BEDROCK` (T4: BB witness). "$E$ is irreducible bedrock" = **`FALSE_BEDROCK_SUSPECT`** (T3 stratification lead open; a Subspace-Theorem-style descent would *classify*, not eliminate — BB certifies stratum exponent $\ge2$ is sharp on its stratum).

---

## Boundary 2 — Möbius Case 4: 3-point cancellation kills the ghost root, yet $\Delta_N\to0$ with $|c-c'|=1$

**Surprise.** $z_0(z_2-z_1)=(R_{01}-R_{02})\,c$ eliminates the ghost root $c_2=z_0z_i/(uv c)$ exactly (kernel-verified over any field), yet exact discrepancy $\Delta_N=\frac{5(3N-10)}{(N+5)(3N+10)}\to0$ ($N\Delta_N\to5$, leading term $5/N$) with slope gap $|c-c'|=1$ leaves Case 4 (all $\alpha,\beta,\gamma,\delta\neq0$) open.

**Why-peel.**
1. *Why does 2-point anchoring fail?* Curves $d(z+vc)=b(z+uc)$ are bilinear in $(b,z)$; two distinct ones intersect in $\le2$ points (Bézout). $(c,d)=(1,1)$ and $(2,9/10)$ intersect at **both** $(3/2,1)$ and $(6/5,4)$ (kernel-verified) — two shared anchors cannot distinguish the curves.
2. *Why does a ghost root appear?* The pair identity $uv\cdot c+z_0z_i\cdot c^{-1}=-R_{0i}$ is **quadratic** in $c$: roots $c$ and $c_2=z_0z_i/(uv c)$; near-pole cancellation can select the ghost.
3. *Why does 3-point cancellation kill it?* Subtracting two pair identities eliminates the $uv\,c^2$ term **identically**, leaving $z_0(z_2-z_1)=(R_{01}-R_{02})c$ — linear in $c$, unique recovery.
4. *Why does perturbation stability still fail?* Recovery divides by $R_{01}-R_{02}$; when the 3rd anchor approaches the 2nd Bézout point ($b_2=6/5+1/N$), denominator and numerator discrepancies both $\to0$ at rate $5/N$, and the **raw-coordinate** discrepancy $\Delta_N\to0$ even though $|c-c'|=1$: the anchor metric is **not invariant** under the $\mathrm{PGL}_2$ action that defines the problem.

**Four-test sieve.**
- **T1:** split. (a) Bézout-2 two-point intersection: intrinsic capacity, kernel-verified → `TRUE_BEDROCK` for "2 anchors insufficient". (b) $\Delta_N\to0$ instability: representation artifact suspect.
- **T2 (anchor/cross-ratio swap):** $\mathrm{PGL}_2$ is sharply 3-transitive; the intrinsic invariant of 4 points is the **cross-ratio**. Raw $(b,z)$ anchors are chart-dependent; a **cross-ratio-anchored** clustering (curve closeness measured in the Möbius-invariant metric) is the natural representation swap that could dissolve the $\Delta_N\to0$ paradox — the discrepancy was measured in a non-invariant metric. Lead, not proof.
- **T3 (inversion/quotient flip):** invert — fix $c$, classify stable anchor configurations; or quotient the curve family by $\mathrm{PGL}_2$ reparametrization. Unexplored.
- **T4:** no certificate either way for the cross-ratio fix.

**Verdict:** Case 4 as a whole = **`FALSE_BEDROCK_SUSPECT`** (T2 cross-ratio lead open). Only the narrow sub-claims are `TRUE_BEDROCK` (T4 kernel-verified): the Bézout-2 two-point intersection exists, and raw-coordinate 3-point perturbation stability fails.

---

## Boundary 3 — Non-primitive mixed powers: $\lambda=s^{210}t^{84}(s^2+t+1)^{300}$ on a Zariski-dense grid

**Surprise.** $\lambda=s^{210}t^{84}(s^2+t+1)^{300}$ solves $x^4+y^5+z^6=w^7$ on the entire Zariski-dense ratio grid $(s^2:t:1:-(s^2+t+1))$ — non-primitive solutions are dense, so the unrestricted mixed-exponent Fermat–Catalan claim is false even generically.

**Why-peel.**
1. *Why does a common multiplier exist?* Need $\lambda$ with $\lambda s^2=x^4$, $\lambda t=y^5$, $\lambda=z^6$, $\lambda r=w^7$ ($r=s^2+t+1$) — a CRT system on prime valuations modulo $(4,5,6,7)$.
2. *Why always solvable?* The only compatibility condition is between moduli $4$ and $6$ (shared factor $2$), and the shift $2v(s)$ is even — compatible. CRT always delivers $\lambda$.
3. *Why Zariski-dense?* The grid contains (positive squares) $\times$ (positive integers), on which no nonzero polynomial vanishes (kernel-verified `crt_ratio_grid_dense`).
4. *Bedrock — the exact LCM-weight lattice obstruction.* Writing $\lambda=s^a t^b r^c$, the power conditions force the congruence system on the exponent lattice:
   - $a\equiv2\pmod4$, $a\equiv0\pmod{5,6,7}$ → minimal $a=210=\mathrm{lcm}(5,6,7)$ (indeed $210\equiv2\bmod4$);
   - $b\equiv0\pmod{4,6,7}$, $b\equiv4\pmod5$ → minimal $b=84=\mathrm{lcm}(4,6,7)$ ($84\equiv4\bmod5$);
   - $c\equiv0\pmod{4,5,6}$, $c\equiv6\pmod7$ → minimal $c=300=5\cdot\mathrm{lcm}(4,5,6)$ ($300\equiv6\bmod7$).

   All moduli divide $\mathrm{lcm}(4,5,6,7)=420$; the ratio-grid **weight vector** $w=(2,1,0,1)$ over bases $(s,t,1,r)$ supplies exactly the congruence shifts. The resulting powers are $x=s^{53}t^{21}r^{75}$, $y=s^{42}t^{17}r^{60}$, $z=s^{35}t^{14}r^{50}$, $w=s^{30}t^{12}r^{43}$ (all identities kernel-verified in `crt_nonprimitive_4567_exists`). The multiplier's height grows like $(str)^{\Omega(420)}$, swamping any radical bound — this **is** why the unrestricted claim fails.

**Four-test sieve.**
- **T1:** intrinsic capacity — the primitivity hypothesis is load-bearing, not a bug.
- **T2:** the per-prime valuation basis swap is exactly what CRT exploits; the obstruction **survives** the swap — it *is* the swap.
- **T3:** quotienting by $\lambda$ (projective normalization) is precisely what primitivity forbids for **unequal** exponents ($w\not\equiv0\bmod p_i$); equal exponents permit it automatically ($\min_i v(z_i)=0$ outside coefficient primes).
- **T4:** certificate = kernel-verified `crt_nonprimitive_4567_exists` + `crt_ratio_grid_dense` (explicit closed-form $\lambda$, exact power identities, Zariski density).

**Verdict:** **`TRUE_BEDROCK`** (T4 certified). Necessity of primitivity for unequal exponents, with the exact LCM-weight lattice obstruction $\mathrm{lcm}(4,5,6,7)=420$, exponents $(210,84,300)$ as above.

---

## Boundary 4 — Iterated shifted products: is the quantifier-swap exponent $h-(h-1)^2/(n+1)$ sharp?

**Surprise.** The logical swap $(\forall i,j,\,P_i\lor Q_j)\Rightarrow(\forall i,\,P_i)\lor(\forall j,\,Q_j)$ collapses independent telescoping to **one entire expanding sequence**, giving the explicit large-set exponent $h-\frac{(h-1)^2}{n+1}$ (then $h-\varepsilon$ uniformly).

**Why-peel.**
1. *Why did independent telescoping lose more?* Separate bad indices $k_1,k_2$ with per-index loss $\varepsilon/(h-1)$ and cross-term bookkeeping — messier and weaker.
2. *Why is the swap valid?* Propositional tautology: $\neg(\forall i P_i)\land\neg(\forall j Q_j)$ gives $\exists i\,\neg P_i$, $\exists j\,\neg Q_j$, contradicting $\forall i,j\,(P_i\lor Q_j)$. Pure logic, kernel-verified in Lean.
3. *Why exactly $(h-1)^2/(n+1)$?* Parameter choice $N=q^{h-1}$ (bounding all intermediate $|X^j|,|Y^i|\le q^{h-1}$), $\delta=\frac{h-1}{n+1}$ **saturating** the `shifted_three_sets` threshold $N^{-1/(n+1)}=q^{-\delta}$; $h-1$ expansion steps each losing $\delta$: total loss $(h-1)\cdot\delta=\frac{(h-1)^2}{n+1}$. Factorization: **(number of steps) $\times$ (per-step loss)**.
4. *Is $(h-1)^2$ sharp?* The step count $h-1$ is intrinsic (telescoping from power $1$ to $h$). The per-step loss $\frac{h-1}{n+1}$ is a **uniform-$N$ parameter artifact**: per-step $N_j=q^j$ would give $\delta_j=\frac{j}{n+1}$ and total loss $\frac{h(h-1)/2}{n+1}<\frac{(h-1)^2}{n+1}$ for $h>2$ — a lead suggesting the uniform choice may be suboptimal (subject to `shifted_three_sets`' exact $N$-hypotheses). **No optimality certificate exists.**

**Four-test sieve.**
- **T1:** split — swap validity: pure logic, not a bug (`TRUE_BEDROCK`); explicit-exponent sharpness: parameter-choice suspect.
- **T2:** parameter/basis swap (non-uniform $\delta$ allocation, per-step $N_j$) — the lead in step 4.
- **T3:** dual flip — lower-bound $\min$ instead of $\max$, or invert the telescoping direction — unexplored.
- **T4:** no certificate that $(h-1)^2$ is optimal.

**Verdict:** split. Headline uniform theorem (exponent $h-\varepsilon$, choose $n$ with $(h-1)^2/(n+1)<\varepsilon$) = `TRUE_BEDROCK` (T4: kernel-verified `iterated_shifted_products`); sharpness of the **explicit intermediate exponent** $(h-1)^2$ = **`FALSE_BEDROCK_SUSPECT`**.

---

## Auxiliary negative control — constant-intercept geometric-progression obstruction

**Surprise.** $A_M=\{2^i:i<M\}$ has $|A_M\cdot A_M|\le2M-1$ **and** $|\{ya+c\}|\le2M-1$, proving $\deg h\ge1$ sharp.
**Peel:** multiplicative closure of the GP gives $A\cdot A=\{2^{i+j}\}$ ($2M-1$ sums); adding constant $c$ only shifts. **T2:** log-basis swap turns the GP into an AP; small sumset of an AP (Freiman) — the obstruction **survives** the swap, so it is intrinsic. **T4:** kernel-verified `constant_intercept_gp_obstruction`. **Verdict:** `TRUE_BEDROCK`.

## Auxiliary open boundary — tower-scale constants

` tower 9` (Track 1) and `Vojta.inequalityConstant` (Track 2) are inherited from `abc-lean`'s `FewUnits` tower. **T1:** prototype capacity, not intrinsic. **T4:** no optimality certificate. **Verdict:** **`FALSE_BEDROCK_SUSPECT`** (sharpening open; not a surprise, a inherited constant).

---

## Verdict table

| Boundary | Claim peeled | Verdict | Certificate / lead |
|---|---|---|---|
| 1 | Exclusion on relation locus necessary | `TRUE_BEDROCK` | T4: kernel-verified BB ($h\ge2\log\mathrm{rad}-2\log2$, size-4/3 witnesses) |
| 1 | $E$ irreducible | `FALSE_BEDROCK_SUSPECT` | T3: Subspace-Theorem-style stratified descent |
| 2 | Case 4 genuinely blocked | `FALSE_BEDROCK_SUSPECT` | T2: 4-point cross-ratio rigidity in $\mathrm{PGL}_2$ |
| 2 | Bézout-2 intersection; raw-metric instability | `TRUE_BEDROCK` | T4: `mobius_case4_two_point_intersection`, oracle $\Delta_N$ |
| 3 | Primitivity necessary (unequal exponents) | `TRUE_BEDROCK` | T4: `crt_nonprimitive_4567_exists` + `crt_ratio_grid_dense`; lattice $\mathrm{lcm}=420$, $(210,84,300)$ |
| 4 | Uniform $h-\varepsilon$ theorem | `TRUE_BEDROCK` | T4: kernel-verified `iterated_shifted_products` |
| 4 | $(h-1)^2$ sharp in explicit exponent | `FALSE_BEDROCK_SUSPECT` | T2: per-step $N_j=q^j$ gives $h(h-1)/2/(n+1)$ lead |
| aux | $\deg h\ge1$ sharp (constant intercept) | `TRUE_BEDROCK` | T4: `constant_intercept_gp_obstruction` |
| aux | tower-scale constants optimal | `FALSE_BEDROCK_SUSPECT` | inherited from `abc-lean`; no T4 |
