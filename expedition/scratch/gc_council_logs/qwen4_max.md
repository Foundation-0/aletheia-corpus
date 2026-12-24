# Universal Wilkinson-Tube Sign-Stability, the Gauge Dichotomy, and Optimal Two-Tier Escalation

*Self-contained; all constants cited are from the dossier. No tools used, no files touched.*

---

## 1. The Theorem (Stage A → B)

**Setup (coordinate-free).** Let $V$ be a real inner-product space, $\Phi: V \to \mathbb{R}$ an exact functional (a determinant, a logit gap, a Schur-complement minor, a Hankel minor), $Z(\Phi) = \Phi^{-1}(0)$ its discriminant. A finite-precision realization $\widehat{\Phi}$ is *backward-stable at level $\varepsilon$* if $\widehat{\Phi}(x) = \Phi(x+\delta)$ for some $\|\delta\| \le \varepsilon\|x\|$ (componentwise/structured norms substituted where the algorithm warrants). Define the **exact local modulus**

$$\rho_\varepsilon(x) \;:=\; \sup_{\|\delta\|\le \varepsilon\|x\|} \bigl|\Phi(x+\delta)-\Phi(x)\bigr|.$$

**Theorem (Sign-Stability Tube; Gauge Dichotomy; Optimal Escalation).**

**(a) Tube law and drift composition.**
1. $|\widehat{\Phi}(x)| > \rho_\varepsilon(x) \;\Rightarrow\; \operatorname{sgn}\widehat{\Phi}(x) = \operatorname{sgn}\Phi(x)$.
   *Proof:* $|\widehat\Phi(x)-\Phi(x)|\le\rho_\varepsilon(x)<|\widehat\Phi(x)|$, so $\Phi(x)$ lies in an interval around $\widehat\Phi(x)$ excluding $0$. ∎
2. Geometric form (Wilkinson): sign is stable whenever $\operatorname{dist}(x, Z(\Phi)) > \varepsilon\|x\|$; define $\kappa_\Phi(x)^{-1} := \operatorname{dist}(x,Z(\Phi))/\|x\|$. For $\Phi=\det$ this is $\sigma_{\min}/\|A\|$ (Eckart–Young); for the logit gap $\Delta(z)=z_{(1)}-z_{(2)}$ it is the $\ell^\infty$ distance to the tie wall. Thus V5's margin AUROC $0.921$–$0.946$ is the empirical statement that $\Delta$ is a near-sufficient statistic for $\kappa_\Phi^{-1}$.
3. Explicit degree-$d$ bound: for $\Phi$ multilinear in $d$ blocks, $\rho_\varepsilon \le \gamma_d \sum_{\text{terms}} |\text{term}|$, $\gamma_d = d\varepsilon/(1-d\varepsilon)$. For $\Phi = ad-bc$: sign-certified iff $|ad-bc| > \gamma_2(|ad|+|bc|)$ — the exact predicate V7's FMA corruption violates ($766/2000$ FP32 flips; witness exact $+3 \mapsto -1$).
4. **Composition under upstream drift.** For a pipeline $x \mapsto h=F(x) \mapsto \Phi(h)$ with $\|\delta h\|\le\eta$, evaluated on $h+\delta h$:
$$\rho_{\mathrm{tot}}(h) \;=\; \rho_{\varepsilon}(h) \;+\; \omega_\Phi(h;\eta), \qquad \omega_\Phi(h;\eta)\le L_{\Phi\mid C}\,\eta \ \text{ on each smooth cell } C \text{ of } F,$$
   **valid only while $\eta < \operatorname{dist}(h, \partial C)$** (distance to the discontinuity walls of $F$). For an MoE router, $F$ is piecewise; the output margin $\Delta$ measures distance to the *logit-tie* wall, **not** the *routing* walls. When $\delta h$ crosses a routing wall, $\Phi$ jumps branches ($1.70\times$–$2.07\times$ L2 jumps, $3.90\times$ on 3+ swaps) and no finite output-margin tube certifies the sign. This is exactly H3/H5: exact-FP16 routers zero the router's $\rho_\varepsilon$ term but leave $L\,\eta$ untouched — hence $78$–$81\%$ upstream-origin flips and $54.5$–$76.9\%$ residual flips persist. The certified radius must be $\min$ over *both* wall families; the $2.8\times$ rise in false-safe rate at 3-bit MoE ($0.48\%\to1.34\%$) is $\eta$ growing while $\Delta$'s tube ignores it.

**(b) Structural dichotomy via group action.** Let $G$ act on *representations* $r$ (factorizations, gauges, scalings, evaluation trees, sign patterns) with $\Phi(g\cdot r) = \chi(g)\,\Phi(r)$ for a character $\chi: G \to \mathbb{R}_{>0}$ (invariance of the exact sign). The error modulus $\rho_\varepsilon(r)$ is **not** $G$-invariant: it is a property of the representation, not of $\Phi$. Define $R(g\cdot r) := \rho_\varepsilon(g\cdot r)/|\Phi(g\cdot r)|$.

- **Dichotomy.** Since $\chi>0$, membership $r\in Z(\Phi)$ is $G$-invariant. Hence exactly two cliff types:
  - **(I) Gauge-ejectable:** $r\notin Z$ and $\inf_{g\in G} R(g\cdot r) < 1$. An invariant-preserving $g$ certifies the sign at precision $\varepsilon$.
  - **(II) Intrinsic / escalation-required:** $r\in Z$ (then $R\equiv\infty$), or the obstruction admits a $G$-invariant dual certificate, or $\inf_g R \ge 1$ at this $\varepsilon$.
- **Type I instances (all one mechanism — shrink the representation's modulus, keep $\chi=1$):**
  - Sylvester congruence $M \mapsto DMD$, $G=GL_n$: inertia invariant (Sylvester's law); dyadic $D$ (powers of 2) makes the congruence *exact in binary*, dropping V6's $\log_{10}\kappa$ from $22.69 \to 12.59$, cliff $K{=}18 \to$ beyond $20$, $0/1000$ flips.
  - De Groote gauge $G = GL_m(\mathbb{F}_2)\times GL_n(\mathbb{F}_2)\times GL_p(\mathbb{F}_2)$: support-preserving sign-liftability is **not** a class function of the orbit — the pre-gauge 43-triple cert on $\langle3,4,4\rangle\,R{=}39$ evaporates under $g$, unlocking 6 schemes.
  - Mean-centering before FWHT: the DC component is a gauge-ejectable coordinate; ejecting it removes $100\%$ ($0/3000$) of DC-cliff failures and $92.0\%$ of NVFP4 perplexity loss.
  - FMA-free Kahan/Dekker evaluation: the rounded evaluation map fails $\chi$-equivariance under the row-swap $\sigma$ (antisymmetry $\det(a,b;c,d) = -\det(c,d;a,b)$ broken $90.25\%$ FP32); error-free transformations restore equivariance — a gauge fix on the evaluation tree, confirmed by $0/12{,}000$ strict no-FMA disagreements.
- **Type II instances (invariant obstruction — no $g$ helps; the exact tier must emit a dual):**
  - $\det Y_{II}=0$ with null vector $(5,-3)$; $\det H = -805306363/1073741820 < 0$; AC-PF nose $P_{\max}=(-61+65\sqrt{57})/128$ with $\det J = 0$: points *on* $Z$, and binary64's $+0.75$ / $-2^{-56}$ / phantom convergence are the tube law failing with $\rho \ge |\widehat\Phi|$.
  - Orbit-invariant mod-4 Farkas duals ($y^\top A\equiv 0$, $y^\top b\equiv 1 \bmod 2$) on $\langle4,4,4\rangle\,R{=}47$, $\langle4,4,5\rangle\,R{=}63$: the dual transports as $y\mapsto g^{-\top}y$, so the certificate survives the whole orbit — unrestricted $\mathbb{Z}/4$ liftability *is* a class function.
  - **New prediction (proved below in §2.1):** the 1-sparse zero-DC spike is Type II under the signed-permutation gauge group — its post-FWHT crest is orbit-invariant, which is *why* V7's honest obstruction exists and why the crest gate must bypass rather than transform.
  - Exact logit ties $z_{(1)}=z_{(2)}$; integer Farkas quantum-code impossibilities (`Rains_5_1_4` et al.); Delsarte sharpness $E_8=240$, Leech $=196560$ with residual $R=0$: exact-tier fixed points.

**(c) Optimal two-tier escalation.** Statistic $T=|\widehat\Phi|$ (or $\Delta$); fast tier cost $c_f$, exact tier $c_e$, missed-flip loss $C_m$. Expected cost
$$C(\tau) = c_f + c_e\,\Pr(T\le\tau) + C_m\,\Pr(\text{flip}\wedge T>\tau).$$
Setting $dC/d\tau=0$: **escalate iff the flip hazard $h(\tau):=\Pr(\text{flip}\mid T=\tau) \ge c_e/C_m$** (Neyman–Pearson form). Choosing $\tau=\rho_\varepsilon$ (the certified tube) zeroes the $C_m$ term by (a); this is optimal whenever $C_m \ge c_e/h(\rho)$, i.e. whenever a silent flip costs more than an escalation — true for sign verdicts feeding proofs, grids, or conjunction screens. Dossier consistency check: escalation rate $p=2.50\%$, overhead $+2.18\%$ ⇒ $c_e/c_f = 1 + 0.0218/0.025 \approx 1.87$, a plausible exact-tier ratio; $0/10{,}600$ flips and $0/2000$ false escalations confirm $\tau=\rho$ is both sound and tight. Interior controls never escalate because $\rho_\varepsilon \to 0$ relative to $|\Phi|$ as $\kappa_\Phi\to1$ (DC Laplacian M-matrices: $0/2000$). ∎

**Unification statement.** All five cliffs are one phenomenon: *the sign of an exact functional is a $G$-invariant, but its finite-precision modulus of continuity is a representation-dependent quantity; a cliff occurs precisely when $\rho_{\mathrm{tot}} \ge |\widehat\Phi|$, and it is removable iff a sign-preserving representation change shrinks the ratio below 1 — otherwise the point is on (or dual-certifiably beyond) the discriminant and only exact arithmetic can decide it.* V8's Popper Machine is the exact tier's universal interface: $54.13\%$ kill rate is the base rate of Type II points among conjectures.

---

## 2. Two Unbuilt Cross-Pillar Transfers (exact operators, not metaphors)

### 2.1 De Groote gauge descent → **Sign-Gauge FWHT** (V3 → V7/V5). *<150 lines, zero-float.*

**Operator.** The hyperoctahedral gauge $G = \{\pm1\}^{16}\rtimes S_{16}$ acts by $x \mapsto W S_\sigma P_\pi x$ ($W$ = integer Hadamard, entries $\pm1$). Quantization loss depends on the crest of $W S x$; the exact functional (reconstruction after dequant) is invariant under undoing $S$. **Algorithm:** greedy coordinate descent over sign flips $s_i\in\{\pm1\}$ minimizing the integer objective $\|W S x\|_\infty^2 \cdot 2^{2k}$ on $2^k$-scaled integer blocks — pure `int` arithmetic, one $16\times16$ integer FWHT per candidate flip, $\le 3$ sweeps ($\le 48$ transforms/block). Store $s$ as 16 bits ($0.0625$ bpw — same overhead as the crest gate, reuse its `__ballot_sync` path).

**Why it breaks a bottleneck.** MC-FWHT ejects only the DC gauge direction; the residual $8\%$ perplexity loss and the $56.3\%$-bypass mixed blocks live in the *sign* gauge directions centering cannot reach. **Sharp dichotomy prediction:** for 1-sparse $x$, every $S$ gives $|WSx|$ = flat (all entries $|x_i|$) — the crest is a **class function**, so descent provably cannot help: Type II, gate bypasses (matches V7's honest obstruction exactly, and mirrors the orbit-invariant mod-4 Farkas cert). For DC-cliff and mixed blocks the crest is not invariant: Type I, descent must help.

**Implementation & kill gate.** ~120 lines zero-float Python (integer FWHT + greedy descent + E2M1 quantizer as the exact dyadic set $\{0,\pm\tfrac12,\pm1,\pm\tfrac32,\pm2,\pm3,\pm4,\pm6\}$); C11 port trivial. Replay V7's 3,000 DC-cliff + 3,000 lone-spike + 50/50 mix blocks. **Kill if:** (i) rel-L2 improvement over `mcfwht16` on the mix $<5\%$; (ii) *any* improvement claimed on 1-sparse (would falsify the invariance proof — check by exhaustive $2^{16}$ enumeration on one spike, exact); (iii) descent ever worsens vs `mcfwht16` by $>1\%$. **Null:** 3-seed random sign gauges, matched transform count (48/block). Lean CI: state and prove the 1-sparse crest-invariance lemma (`leanchecker --fresh`).

### 2.2 Sylvester-exact dyadic congruence + Bareiss inertia → **universal certified middle tier** (V6 → V2/V4).

**Operator.** $D = \operatorname{diag}(2^{-\lfloor\log_2\|r_i\|\rfloor})$ from exponent fields (`frexp`, exact); congruence $H\mapsto DHD$ is *rounding-free in binary64* and preserves inertia (Sylvester). Then fraction-free **Bareiss** elimination over $\mathbb{Z}$ (after dyadic clearing) or $\mathbb{Z}[i]$ for the coupler: pivots $p_k = \det(\text{leading }k\text{-minor})$ exactly, inertia = sign pattern of $p_k/p_{k-1}$ — an integer Sylvester certificate, `__int128`-checked with overflow escalation to `Fraction`.

**Why it breaks a bottleneck.** V4's guard escalates $2.5\%$ straight to full rational; V2's Hermitian passivity ($\det H<0$ vs binary64 $+0.75$) and resonance ($\det Y_{II}=0$ vs $-2^{-56}$) currently need full $\mathbb{Q}[i]$ Schur complements. Dyadic congruence + Bareiss is a *certified* tier at $\sim2\times$ Cholesky cost: it decides inertia exactly whenever `__int128` suffices (V6 evidence: $\log_{10}\kappa_{\mathrm{eq}}\le12.59 \ll 38$ digits), escalating to `Fraction` only on overflow. Predicted: kills the unanimous 3/3 LAPACK $15.2\%$ blindspot and both V2 cliffs at $c_e/c_f \approx 2$ — matching the $\approx1.87$ implied by the observed overhead.

**Implementation & kill gate.** ~140 lines zero-float Python + C11 (`__int128` Bareiss with `__builtin_mul_overflow`). Run on: V2(B) $H$, V2(C) $Y_{II}$, the 152 V4 flip matrices, V6 $K\in\{18,20\}$ frontiers. **Kill if:** any inertia disagreement with the `Fraction` oracle, or $>1\%$ overflow-escalation rate on the equilibrated V4 corpus (would refute the middle-tier economics). **Null:** the same matrices *without* dyadic congruence — measure overflow rate and flip rate; also 2,000 interior M-matrix controls requiring 0 escalations.

*(Bonus one-liner: V7's division-free crest predicate transplants verbatim as an integer $2\times2$-minor prefilter $m_0m_4 \ge m_2^2$ ahead of V6's $K{=}20$ Hankel builds — same `&&`-of-two-integer-products shape, zero false prunes checkable against the exact oracle on all 7,984 boxes.)*

---

## 3. Top-3 Next-Day Experiments, ranked by verified payoff per dollar

**#1 — Local, \$0. Sign-gauge FWHT + dichotomy proof (§2.1).**
*Hypothesis:* crest is orbit-invariant on 1-sparse (Type II) and gauge-shrinkable on mixed blocks (Type I); greedy descent recovers $\ge5\%$ of the residual mixed-block L2 gap. *Budget:* local CPU only, $<64$ MiB RSS; Lean lemma in CI. *Kill gate:* §2.1 (i)–(iii), including exhaustive $2^{16}$ invariance check. *Null:* 3-seed random gauges, matched 48 transforms/block. *Payoff:* converts V7's honest obstruction from anecdote to theorem and generalizes the crest gate into a $G$-indexed decision procedure — the paper's keystone.

**#2 — Brev sm_120, ≤\$4.00 (~2–5 h). Equivariant-evaluation kernel + fused three-tier guard.**
*Hypothesis:* Dekker two-product / FMA-free determinant evaluation restores exact antisymmetry ($0/12{,}000$ violations, both precisions) at $\le+5\%$ latency; fusing sign-gauge bits + crest gate + top-2 margin into the V7 single-pass kernel keeps total overhead $\le+3.5\%$ at $\ge93\%$ DRAM SOL, 0 spills. *Kill gate:* any antisymmetry violation on the compensated path; latency $>+5\%$; any SASS `MUFU.RCP` leaking into certified paths (`ncu`/SASS privileged audit). *Null:* `-fmad=true` and `--use_fast_math` baselines on the identical 12,000-case corpus. *Payoff:* hardware-level proof that Type I FMA cliffs are ejectable at production cost — directly upgrades the $+2.72\%$ fused TubeGuard result.

**#3 — HF A100/H200, ≤\$15.00. Drift-aware TubeGuard on 3-bit 35B MoE.**
*Hypothesis:* augmenting the escalation radius to $\rho_{\mathrm{tot}} = \rho_\varepsilon + \hat L\,\|\delta h\|$ (per-layer activation-delta telemetry, $\hat L$ calibrated on held-out blocks) cuts the $1.34\%$ above-median false-safe rate to $\le0.3\%$ at escalation rate $\le15\%$, with AUROC $\ge0.90$ maintained. *Budget:* one 8–10 h run, ≤\$15; keep \$15 HF + \$8.40 Brev in reserve. *Kill gate:* false-safe $>0.3\%$ at $15\%$ escalation, or AUROC $<0.90$, or router-wall crossings uncorrelated with $\|\delta h\|$ (would falsify the composition law's cell-radius claim). *Null:* entropy-triggered and random escalation at matched $15\%$ budget (V5 already shows margin beats entropy by $+21.0$ pp; the drift term must beat *margin-only* by the predicted $\ge2.8\times$ false-safe reduction). *Payoff:* first empirical validation of part (a.4)'s two-wall radius — the H3/H5 obstruction becomes a certified, closable gap rather than a limitation.

**Ledger:** total committed ≤ \$19 of \$42.40; every experiment has an exact-arithmetic oracle, a sharp kill gate, and a matched null — the Popper Machine protocol (V8) applied to the program itself.