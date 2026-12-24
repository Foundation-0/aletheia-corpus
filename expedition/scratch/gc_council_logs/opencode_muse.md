# Cross-Domain Exact-Operator Convergence: Universal Wilkinson-Tube Law
**Scope:** exact arithmetic and certified floating-point sign decisions only.
## 1. Universal Wilkinson-Tube Sign-Stability and Two-Tier Escalation Law
**Setup.** Let $\mathcal X$ be an exact-object space, $\mathcal R$ a representation space, and $r:\mathcal X\to\mathcal R$ a representation map.
Let $\Phi:\mathcal R\to\mathbb R$ be the exact decision functional: a determinant, Hermitian-form value, eigenvalue, Cholesky pivot, Schur-complement determinant, or logit margin.
Only $\operatorname{sgn}\Phi(r(x))$ is used downstream; its magnitude relative to computation error determines safety.
A floating computation is a directed graph $\Gamma_\varepsilon$ whose nodes are exact operations and edges carry rounding, contraction, or solver perturbations $\delta\in\mathcal D_\varepsilon(r(x))$.
Write $\widehat\Phi_\varepsilon(r(x),\delta)$ for the value produced by that graph.
Define the sharp radius
$\rho_\varepsilon(r(x)):=\sup_{\delta\in\mathcal D_\varepsilon(r(x))}|\widehat\Phi_\varepsilon(r(x),\delta)-\Phi(r(x))|$.
Define any computable certified bound $\bar\rho_\varepsilon(r(x))\ge\rho_\varepsilon(r(x))$, obtained from a backward-error residual, componentwise growth bound, and a Lipschitz bound for $\Phi$ on the perturbation ball.
For backward-stable solvers this is the Wilkinson form $\bar\rho\le L_\Phi\,\eta_\varepsilon$, where $\widehat\Phi_\varepsilon(r(x))=\Phi(r(x)+\delta r)$, $\|\delta r\|\le\eta_\varepsilon$.
For FMA graphs, extend the state by product nodes; then the same definition applies on the extended representation.
### (a) Certified tube
**Theorem A.** If $|\widehat\Phi_\varepsilon(r(x),\delta)|>\bar\rho_\varepsilon(r(x))$, then
$\operatorname{sgn}\widehat\Phi_\varepsilon(r(x),\delta)=\operatorname{sgn}\Phi(r(x))$ for every admissible $\delta$.
Equivalently, $[\widehat\Phi-\bar\rho,\widehat\Phi+\bar\rho]$ excludes $0$, so $\Phi$ and $\widehat\Phi$ lie on the same side of $0$.
The certified tube is $\mathcal T_\varepsilon(x)=\{x:|\Phi(r(x))|\le\bar\rho_\varepsilon(r(x))\}$, up to the looseness factor $\bar\rho/\rho_\varepsilon$.
This condition is worst-case sharp for the perturbation class: if $|\Phi(r(x))|<\rho_\varepsilon(r(x))$ and the admissible segment between $r(x)$ and the extremal perturbed representation is connected, continuity gives an admissible perturbation on the other side of $\Phi=0$.
Thus no guarantee based only on $(\widehat\Phi,\bar\rho)$ can uniformly shrink the sharp tube.
**Composition under upstream drift.** Let $h\in\mathcal H$, $r(x)=F(h)$, and $\Phi(F(h))$ be the composed decision.
Exactly, for polynomial or smooth $F$ and $\Phi$,
$\Phi(F(h+\delta h))-\Phi(F(h))=D(\Phi\!\circ\!F)_h[\delta h]+\sum_{k\ge2}\frac1{k!}D^k(\Phi\!\circ\!F)_h[\delta h]^k$.
Hence
$\bar\rho_{\rm tot}\le \bar\rho_{\rm down}+L_{\rm down}\bar\rho_{\rm up}+R_2$,
where $L_{\rm down}$ is the downstream Lipschitz constant on the upstream cell and $R_2$ is the explicit higher-order remainder.
Also $\rho_{\rm tot}\ge \rho_{\rm up}^{\rm proj}-\rho_{\rm down}$, where $\rho_{\rm up}^{\rm proj}$ is the projected upstream term $\sup_{\delta h}|D(\Phi\!\circ\!F)[\delta h]|$ plus attainable higher-order terms.
If the downstream computation is made exact, $\rho_{\rm down}=0$, then $\rho_{\rm tot}=\rho_{\rm up}^{\rm proj}$: exactification downstream cannot remove upstream sign flips.
This is the V5 MoE obstruction: exact FP16 routers still leave $54.5\%-76.9\%$ of flips because $78\%-81\%$ originate in upstream activation drift $\delta h$.
**Five empirical instantiations.** (i) V2 coupler: $\Phi=\det H=-805306363/1073741820<0$, $v^\dagger Hv=-1$, but binary64 gives $+0.75$; resonance has $\det Y_{II}=0$, null vector $(5,-3)$, binary64 $-2^{-56}$.
(ii) V4 solvers/grid/orbit: on exact binary64 inputs, unanimous wrong eigensign on $152/1000$ core matrices, $5.0\%$ IEEE-57 false-safe states, $51/100$ phantom Newton–Raphson crossings of $P_{\max}=(-61+65\sqrt{57})/128$.
(iii) V5 LLM: $\Phi=\Delta(z)=z_{(1)}-z_{(2)}$ or a Hessian pivot; $\kappa(H_0)=8.12\times10^{20}$ fails FP64/FP32 Cholesky at $a=0$, and margin predicts flips only at AUROC $0.921$--$0.946$.
(iv) V6 Hankel: at the exact harmonic point $(E_0,m_2)=(1,\tfrac12)$, raw binary64 falsely rejects at $K_{\rm cliff}=18$ with $\log_{10}\kappa_2=18.22$, $\lambda_{\min}=-2.47\times10^{-2}$; equilibration moves the cliff to $K=40$.
(v) V7 FMA: exact $\det(a,b;c,d)=3$ becomes $-1/-4$ in FP32, exact $-2$ becomes $+6/+8$ in FP64, with $90.25\%/86.25\%$ antisymmetry violations under swap.
In every case the flip is exactly $\Phi(r(x))\in[-\bar\rho,\bar\rho]$ while $\widehat\Phi$ has the opposite sign.
### (b) Gauge-fixable versus intrinsic dichotomy
Let $G$ act on representations by invertible congruences, signed permutations, orthogonal/dyadic transforms, tensor gauges, or exact splittings.
Assume equivariance $\Phi(g\cdot r)=\chi(g)s(g,r)\Phi(r)$ with known $\chi(g)\in\{\pm1\}$ and $s(g,r)>0$, so the exact sign is recoverable from the transformed value.
Define the orbit ratio $\mathcal R_\varepsilon^*(x):=\inf_{g\in G}\bar\rho_\varepsilon(g\cdot r(x))/|\Phi(g\cdot r(x))|$.
**Theorem B.** Exactly one case holds: $\mathcal R_\varepsilon^*(x)<1$, or $\mathcal R_\varepsilon^*(x)\ge1$.
If $\mathcal R_\varepsilon^*(x)<1$, some $g\in G$ is certifying in the same precision: the interval after transformation excludes $0$.
If $\mathcal R_\varepsilon^*(x)\ge1$, no $g\in G$ certifies, and sharpness in Theorem A gives admissible perturbations attaining a flip; escalation to $\rho=0$ exact arithmetic, a larger $G$, or higher precision is necessary.
Gauge-ejectable examples: diagonal Hankel equilibration $DMD$ changes $\log_{10}\kappa$ from $19.64$ to at most $12.59$ through $K=20$, giving $0/1000$ flips.
Mean-centred FWHT is an orthogonal congruence plus centring that removes the Walsh-DC sector: $100\%$ of DC-cliff failures removed and $92.0\%$ of BF16$\to$NVFP4 perplexity loss removed.
De Groote gauge descent changes the $\mathbb Z$-lift representation: a 43-triple mod-4 Farkas obstruction on pre-gauge $\langle3,4,4\rangle$ $R=39$ disappears after gauge change.
FMA-free Dekker/Kahan splitting changes the computation graph to an exact-product representation; the strict no-FMA control has $0/12000$ sign disagreements versus $766/2000$ FP32 and $637/2000$ FP64 flips under `-fmad=true`.
Intrinsic subtypes are: exact boundary $\Phi(x)=0$ (resonant pole $\det Y_{II}=0$, saddle-node $\det J=0$, tie $z_{(1)}=z_{(2)}$, PSD boundary $\lambda_{\min}=0$), where the ratio is $+\infty$.
Also intrinsic for fixed $(G,\varepsilon)$ is an equilibration floor $\inf_g\kappa(g\cdot r(x))\gg \eta_\varepsilon^{-1}$, as in ungraded Hadamard matrices with up to $28.0\%$ unanimous flips.
Orbit-invariant algebraic obstructions are the discrete analogue: $\langle4,4,4\rangle$ $R=47$ and $\langle4,4,5\rangle$ $R=63$ carry 33-triple sign and 237-triple unrestricted mod-4 Farkas certificates $y^\top A\equiv0$, $y^\top b\equiv1\pmod2$ on the whole orbit.
Upstream-drift floors are intrinsic relative to downstream $G$ when $D(\Phi\!\circ\!F)[\delta h]\ne0$ on the quantization cell: downstream transforms do not act on $\delta h$.
Mixed DC-plus-spike blocks are therefore conditional: the crest gate bypasses Hadamard on lone-spike blocks ($-18.2\%$ L2, $-22.5\%$ flips) and applies it on DC blocks ($0\%$ bypass, $14.4\times$ better L2 than plain).
### (c) Optimal two-tier law
Let $o(x)$ be a cheap observable, normally $(|\widehat\Phi|,\bar\rho_\varepsilon)$, with observation cost $C_{\rm obs}$, fast cost $C_1$, exact-tier cost $C_2\gg C_1$, escalation set $\mathcal S$, and silent-flip loss $\Lambda$.
Expected cost is $\mathbb E C=C_{\rm obs}+C_1+C_2\Pr(\mathcal S)+\Lambda\Pr(\text{silent flip},\mathcal S^c)$.
For zero silent flips, Theorem A gives the unique minimal certified rule $\mathcal S^*=\{|\widehat\Phi|\le\bar\rho_\varepsilon\}$ up to bound looseness.
Any zero-error rule must escalate the sharp tube, by Theorem A sharpness, and $\mathcal S^*$ suffices, by Theorem A soundness.
Its cost is $C_{\rm obs}+C_1+C_2p_{\rm tube}$, with $p_{\rm tube}=\Pr(|\widehat\Phi|\le\bar\rho_\varepsilon)$.
Two-tier dominates both single tiers iff $C_{\rm obs}+C_1+C_2p_{\rm tube}<C_1+\Lambda p_{\rm flip}^{(1)}$ and $<C_{\rm obs}+C_2$, i.e. $p_{\rm tube}<1$ and $p_{\rm flip}^{(1)}>0$.
If finite loss is allowed and the local perturbation density is approximately uniform, escalate iff $\Pr(\text{flip}\mid o)\Lambda>C_2-C_1$, giving threshold $|\widehat\Phi|\lesssim\bar\rho_\varepsilon-2\bar\rho_\varepsilon(C_2-C_1)/\Lambda$, clipped at $0$.
Empirically: V4 natural escalation is $2.50\%$, cuts flips to $0/10600$, with only $+2.18\%$ median latency ($1528$ ns vs $1496$ ns).
V5 logit margin is only a proxy for $\bar\rho_{\rm tot}$ because $\rho_{\rm up}$ is partly unobserved, so bottom-$10\%$ escalation catches $58.1\%$, not $100\%$, of flips.
V7 fused margin computation costs $+2.72\%$ over argmax, satisfying $C_{\rm obs}\ll C_2$ at $V=151936$, $B=128$.
## 2. Two New Cross-Pillar Transfers
### Transfer A: V2 exact Schur complement $\to$ V4 AC nose, with V6 equilibration
**Exact operator.** Partition a dyadic admittance/Jacobian system as $Y=\begin{pmatrix}Y_{PP}&Y_{PI}\\Y_{IP}&Y_{II}\end{pmatrix}$ and form, over $\mathbb Q(i)$,
$S=Y_{PP}-Y_{PI}Y_{II}^{-1}Y_{IP}$, with exact identity $\det Y=\det Y_{II}\det S$ when $Y_{II}$ is nonsingular.
The singular subcase $\det Y_{II}=0$ is detected exactly and routed to the intrinsic branch.
Tier 1 equilibrates $Y_{II}$ by dyadic diagonal congruence, solves for $S$ in binary64, and bounds $|\delta\det S|\le\|\operatorname{adj}(S)\|\,\|\Delta S\|_{\rm comp}$ from the Schur residual.
Escalate iff the interval for $\det S$ (or $\lambda_{\min}$ of its Hermitian part) straddles $0$.
Tier 2 evaluates $S$ and $\det S$ by fraction-free Bareiss elimination over scaled Gaussian integers, giving $\rho=0$.
**Why it breaks the bottleneck.** Full-Jacobian LAPACK signs share one backward error on the full ill-conditioned matrix, producing unanimous wrong signs; Schur elimination isolates the resonant/internal block, exactly as in the V2 coupler, and transfers the sign question to the smaller $S$.
**Immediate test.** Designated $<150$-line prototype: $\approx90$ lines zero-float Python `Fraction` harness for $n\le10$ dyadic networks plus the exact 2-bus nose witness, and $\approx50$ lines ISO C11 `__int128` Bareiss for scaled integer cases.
Generate $10{,}000$ exact dyadic networks; ground truth is exact $\det Y$; tier 1 is simulated binary64 Schur with residual tube.
**Kill gates.** Any false-safe sign outside the certified tube kills soundness.
At matched escalation $p_{\rm esc}\le5\%$, false-safe rate must fall by $\ge80\%$ relative to unguarded full-Jacobian binary64; needing $p_{\rm esc}>15\%$ kills the efficiency claim.
**Matched nulls.** (i) Same-cardinality random bus partition Schur, destroying resonance locality. (ii) Full determinant in binary64 with a norm-based tube at the same $p_{\rm esc}$.
Success requires beating both nulls at matched escalation, not merely adding exact arithmetic.
### Transfer B: V5/V7 crest-gated centred Hadamard congruence $\to$ V6 Hankel PSD
**Exact operator.** Let $\mathcal H=I\otimes H_B$ be block-Hadamard congruence, $H_B$ dyadic orthogonal ($H_BH_B^\top=I$ over $\mathbb Q$), optionally preceded by the centring decomposition $\mathbb R^K=\mathrm{DC}\oplus\mathrm{DC}^\perp$ per block.
Then $M\succeq0\iff \mathcal H M\mathcal H^\top\succeq0$ exactly, by Sylvester inertia.
For each block compute the crest statistic from $c_{ss}=\sum c_i^2$, $c_{\rm amax}=\max_i|c_i|$: apply $\mathcal H$ unless the lone-spike condition $2c_{\rm amax}^2>c_{ss}$ holds, in which case bypass $\mathcal H$ on that block.
Tier 1 applies butterfly $\mathcal H(\cdot)\mathcal H^\top$ (error growth $O(\log B)$), then $DMD$ equilibration and Cholesky/eig sign; tier 2 repeats the PSD test by exact $\mathbb Q$ LDL$^\top$/Bareiss.
**Why it breaks the bottleneck.** Diagonal equilibration cannot mix coordinates to isolate the dominant DC/common sector of moment Hankels.
Centred Hadamard congruence separates DC from oscillatory witness sectors with dyadic butterflies, while the crest gate avoids the proven lone-spike worsening ($0.0922\to0.1134$ rel-L2, $734\to861$ flips in V7).
**Immediate test.** $<150$ lines Python: exact harmonic moments via dyadic-scaled integer recurrence, $M_K$ for $K=8..48$, methods raw / $DMD$ / gated-$\mathcal H$+$DMD$, $200$ rational near-boundary $(E,m_2)$ trials per $K$, exact Bareiss/LDL$^\top$ ground truth.
**Kill gates.** Gated $\mathcal H$ must move the first $K$ with $>5\%$ flips at least $+4$ beyond $DMD$ ($40\to44$ harmonic) at $p_{\rm esc}\le10\%$, and improve the $\mu=-5$ frontier at $K=24,28$ over $DMD$; otherwise kill.
Any tube-exterior false-safe kills certification.
**Matched nulls.** (i) Random dyadic orthogonal congruence with the same butterfly count. (ii) Ungated Hadamard, which must worsen spike blocks if the V7 obstruction transfers.
## 3. Top-3 Next-Day Experiments by Payoff per Dollar
### E1. Local CPU: run Transfers A and B exactly as specified. Cost: $\$0$ HF, $\$0$ Brev, $<64$ MiB/job, $\le1$ CPU-day.
Hypotheses: Schur cuts false-safe $\ge80\%$ at $p_{\rm esc}\le5\%$; gated Hadamard extends the Hankel cliff $\ge+4$.
Kill gates: exactly the Transfer A/B gates above; failure of both stops all GPU work based on them.
Nulls: random-partition Schur and random orthogonal congruence at matched escalation/cost.
Stretch, only after Python passes: formalize Theorem A's interval-exclusion lemma for degree-2 $\Phi$ in Lean and check with `leanchecker --fresh`.
This ranks first by EV/\$ because marginal cost is zero and it gates all later spending.
### E2. Brev `sm_120a`: GPU-resident two-tier determinant/dot verifier. Budget cap: $\$4.00$ of $\$12.40$, stop at $3$ h or $\$4.00$, whichever comes first.
Hypothesis: FFMA tier 1 plus magnitude tube $\bar\rho\propto u(|ad|+|bc|)$ (resp. dot analogue), with tube lanes recomputed by a symmetrized Dekker-split, SASS-audited FMA-free path, gives $0/12000$ sign disagreements against the integer oracle and $0$ antisymmetry violations at $\le+10\%$ amortized latency at $V=151936$, $B=128$.
Kill: any tube-exterior flip, any tier-2 antisymmetry violation, FFMA found in the split path by SASS/`ncu`, or amortized latency $>+25\%$.
Nulls: default `-fmad=true` kernel (expected $\approx38.3\%$ FP32 / $31.9\%$ FP64 flips), no-FMA-without-splitting kernel, and random-lane escalation at the same rate.
This ranks second because Brev access is scarce and uniquely privileged, while the no-FMA control ($0/12000$) already proves the cliff is graph-fixable.
### E3. HF Cloud: test whether crest observes the upstream tube term. Budget cap: $\$18$ of $\sim\$30$; reserve $\$12$ unspent unless the gate passes.
Hypothesis (from Theorem A composition): joint observable $(\Delta(z),\text{crest},\text{block-norm drift proxy})$ beats margin alone because it estimates $\rho_{\rm up}$: AUROC $0.921$--$0.946\to\ge0.97$ and catch rate at $10\%$ escalation $58.1\%\to\ge75\%$ on the quantized 8B prover, scaled to $\approx160$k tokens within budget.
Kill: AUROC gain $<0.015$ or catch gain $<5$ pp at matched $10\%$ escalation; then do not spend the reserved $\$12$ on 35B scale-up.
Nulls: margin-only, entropy, crest shuffled across tokens (same marginals), and random $10\%$ escalation, all pre-registered before the run.
This ranks third because it is the most expensive per bit of information, but it is the only test of the upstream-drift ceiling at LLM scale; failure is still decisive evidence that $\rho_{\rm up}$ is not crest-observable.
**Decision rule across E1--E3:** spend only through gates; $0$ silent flips outside a certified tube is the non-negotiable invariant, and every claimed improvement must beat its matched null at matched escalation, latency, or budget.