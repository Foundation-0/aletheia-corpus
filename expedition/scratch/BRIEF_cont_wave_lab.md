# Worker Brief: `cont-wave-lab` — `LPI-14` Empirical Continuum Pulsed-Wave Laboratory (`Foundation-0/continuum`)

## Profile & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (and `apros` skill `$HOME/.agents/skills/apros/SKILL.md` for PR prose).
- **STRICT `H4` (`0` Claude):** ZERO Claude CLIs/models.
- **HOST RAM GUARD:** Pure CPU NumPy/SciPy + exact `fractions.Fraction` cross-oracle (`< 1.5 GiB` RAM, `$0` cloud spend, `0` multi-GB model loads, `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__`).
- **SOP-11b (Build-in-Public PR-First):** Inspect `[REDACTED_SECRET:unix_home_path]/Projects/continuum` (branches, `PR #42`/`#43`, existing modules like `continuum_cayley_menger_moments`, `chiral_cross_cov`, tests, CI workflows) and branch cleanly off `main` (or cleanly compatible with open PRs) to ship a new PR to `Foundation-0/continuum` (`0` internal IDs like `LPI-14`/`Track S*`/`SOP-*`/`#7xxx` in public repo files, `0` `/home/<user>` paths, `0` secrets).

## Scientific Mission (`EXP-CONTINUUM-PULSED-WAVES`)
Test the hypothesis that **pulsing waves of our observed empirical mathematical transformations** across statistical/data continuums produces measurable, controllable phase regimes (strictly outperforming single-shot & commuted baselines in identifiable regimes while hitting sharp, verifiable obstructions in others).

### 1. Implement the 7 Observed Continuum Wave Operators ($\mathcal{T}_1 \dots \mathcal{T}_7$)
Working on empirical continuum clouds $X \in \mathbb{R}^{N \times d}$ (empirical measure $\mu = \frac{1}{N}\sum \delta_{x_i}$, moment operator $S = \frac{1}{N} X^\top X$):
1. `W_a` (**Wishart Möbius Whitening Pulse**, `pc-wsc#5`): $X \mapsto X (S + a I)^{-1/2}$ (test $a \in \{0.05, 0.15, 0.5, 1.0, 1.5\}$ to empirically verify the exact **transcritical bifurcation at $a_c = 1$**: alive equalization $\lambda_t \to 1-a$ for $a<1$, critical $1/t$ at $a=1$, extinction for $a>1$!).
2. `D` (**Heteroscedastic Diagonal Energy Scaling**): $X \mapsto X D$ (modeling spiked/heavy-tailed anisotropy).
3. `Q` (**Isometric Mixing Pulses**): rational Cayley $SO(d)$ (`(15/17, -8/17)` block/chained rotations, $\det Q = +1$), Hadamard $H_m$ ($\det = \pm 1$), and Conference-Weighting `CW` (`siliquant#146`).
4. `P_sphere` (**Hyperspheric `Caelis` Radial-Angular Lift**, `optifab#30`/`continuum#42`): $x_i \mapsto x_i / \max(\|x_i\|_2, \epsilon)$.
5. `Pi_perp` (**Inductive Background/Hub Orthoprojector**, `U-5`): $X \mapsto X (I - W^\top W)$ fit strictly on training/reference split (ZERO transductive leakage!).
6. `G_sinkhorn` (**Log-Mass Gauge / Symmetric Vande-Vate Sinkhorn Barycenter Pulse**, `silikernels#25`/`U-5`): doubly-stochastic row/column log-mass equalization on sample-feature or similarity kernel.
7. `A_asym` (**Asymmetric Sign-Preserving / Soft-Barrier Damping**, `U-1`): monotone heavy-tail barrier preserving zero/negative sign invariants.

### 2. Run Controlled Multi-Continuum Pulsed-Wave Experiments (With Matched Nulls & `SOP-25` Inversion!)
Compare **Single-Shot**, **Forward Pulse** $(\mathcal{T}_2 \circ \mathcal{T}_1)^t$, **Reversed Pulse** $(\mathcal{T}_1 \circ \mathcal{T}_2)^t$, **Symmetric Strang-Split Pulse** $(\mathcal{T}_1^{1/2} \circ \mathcal{T}_2 \circ \mathcal{T}_1^{1/2})^t$, **Multi-Operator Braided Wave Trains** (`A x B`, `A x B x C`, 4–5 op damped/chirped pulses over $t=0 \dots 32$), and **Random-Order / Scrambled-Input Matched Nulls (`B >= 200`, quotient-safe `SOP-25`)** across **5 diverse statistical continuums**:
- **C1 (Spiked Heavy-Tailed Wishart Continuum, $10^3\times$ $\kappa$):** Test Möbius phase transition ($a = 0.15$ vs $1.0$ vs $1.5$), condition-number contraction $\kappa_t$, effective rank $r_{\mathrm{eff}}(S_t)$, Thomson–Schur resolvent trace $\operatorname{tr}(I+\lambda S_t)^{-1}$, and **3-bit uniform quantization SQNR (dB)**.
- **C2 (Cross-Block vs Block-Local Correlated Spike Continuum):** Test non-commuting pulse orders `(X D) Q` vs `(X Q) D` and `CW` vs `Hadamard` braided with `W_a` on peak-to-average incoherence $\mu_{\mathrm{coh}}$ and 3-bit SQNR.
- **C3 (Chiral $SO(3)$ Multi-Cluster Manifold Continuum):** Track `Caelis` $S^{d-1}$ Cayley–Menger $\det G_{ijk}$, **chiral triple-product invariant $\det[x_1, x_2, x_3]$** ($SO(3)$ vs $O(3)$), and out-of-sample cluster separability under Cayley $SO(3)$ vs improper reflection ($\det = -1$) pulses!
- **C4 (REAL Data Continuum — Rebuilt `epistemic_rag.sqlite` Feature Matrix, strict train/test split!):** Pull real portal TF-IDF/operator vectors (`P001..P331` train, `P332..P548` held-out test, strict inductive `0` leakage) and test whether **pulsing waves** (e.g., alternating $\Pi_{W^\perp} \leftrightarrow \mathcal{P}_{S^{d-1}} \leftrightarrow \mathcal{W}_a \leftrightarrow \mathcal{G}_{\mathrm{VV}}$) improve out-of-sample Recall@5 / MRR / hub Gini / effective rank over single-shot baselines, OR whether they saturate/oscillate (honest Law-4 verdict!).
- **C5 (Dynamical Stability & Limit-Cycle / 2-Cycle Phase Diagram):** Explicitly scan for fixed points ($\|\mu_{t+1}-\mu_t\| < 10^{-8}$), **2-cycles / limit cycles** ($\|\mu_{t+2}-\mu_t\| \ll \|\mu_{t+1}-\mu_t\|$), Strang $O(\Delta t^2)$ vs Lie–Trotter $O(\Delta t)$ splitting error scaling, and destructive-interference kills (`SOP-22b`).

### 3. Verification & Shipping
- Include an independent zero-shared-code exact-$\mathbb{Q}$ (`fractions.Fraction`) spot-verifier confirming Möbius $\lambda_t = \lambda_0/(\dots)$ recurrence, Strang cancellation, `[Q, D] != 0` gap, and chirality sign-flip bit-exact.
- Run `3x` Python matrix (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s in core code/oracles) and `aletheia audit-check` PASS.
- Push feature branch & open Build-in-Public PR on `Foundation-0/continuum` with `apros` prose (`0` internal IDs, `0` host paths, `0` secrets, `PYCACHE=0`).
- Write compact `FINDINGS.md` (`<=30L`) in repo PR AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_LPI14_CONT_WAVE_LAB_DEC08.md` (`<=30L`: exact quantitative tables across C1–C5, wins, kills/obstructions, PR URL/SHA, `sha256`).
- Post `[done]` (`<=8L`, `<=1,500 B`) on the board + `swarm_wait` in the same final turn.
