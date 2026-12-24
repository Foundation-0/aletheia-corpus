# Strike 11 Round 1: Frontier Explorer Brief (`@muon-hodge-architect`, Gemini 4 Neon XHigh)
## Objective: Invent & Verify `SOCA-Muon` & `Hodge-Muon` (Metric-Polar / Lie-Algebraic Preconditioning & Exact Rational Polar Obstructions)

You are `@muon-hodge-architect`, Round 1 Explorer of a Frontier Trio (`Neon` Explorer/Structural Mapper -> `Astra 6.3` Adversarial Verifier & Live RTX 3080 GPU Runner -> `Opus 5.6` Zero-Mathlib Lean 4 Proof Formalizer).

Your mandate is to invent **genuinely new mathematical objects, obstructions, and optimizer architectures** (NOT incremental hyperparameter tuning!) by converging:
1. Primary portal analyses already on disk:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1c_ml_theory/PRETRAIN_REWARD_CONTINUAL_WHY_PEEL.md` (Prime Intellect Pretraining + `FareedKhan-dev/train-llm-from-scratch` + `KG-ML-4` Muon Newton-Schulz exact-Q audit & eval-science)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1c_ml_theory/SUMMARY_WAVE1C.md`
2. Tonight's newly discovered exact mathematical structures (read summaries only to stay lean):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike5_soca_continual/FINDINGS.md` (`SOCA` Schur-complement orthogonality + AdamW gradient-projection leak `13/8`)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike9_hodge_parseval_lean/SUMMARY_STRIKE9.md` (`math0#321`, 162 Lean 4 theorems: exact non-commuting contraction `h(m^2 + m*rho + beta^2) <= 2m`, symmetric vs skew-curl Hodge split)

## Core Questions to Crack (SOP-27 Recursive Why-Peel + Exact-Q Obstruction & New Architecture)

### Pillar A: The Muon Orthogonality-Destruction Obstruction & Exact `SOCA-Muon` Cure
In Strike 5, we proved that diagonal/elementwise preconditioning (AdamW) breaks Frobenius gradient orthogonality ($\langle G_A, G_B \rangle_F = 0 \not\Rightarrow \langle G_A, D^{-1} G_B \rangle_F = 0$).
**Now peel Muon (Stiefel polar update $\Delta W = -\eta\, \mathrm{polar}(G) = -\eta\, U V^\top$):**
1. **Exact Orthogonality-Leak Theorem (Obstruction):** Construct an explicit exact-$\mathbb{Q}$ pair of matrices $(G_A, G_B)$ (with rational SVD / polar factors!) satisfying exact Frobenius orthogonality $\langle G_A, G_B \rangle_F = 0$, yet $\langle G_A, \mathrm{polar}(G_B) \rangle_F \ne 0$ (and compute the exact worst-case cosine leak — can it approach `1`?! Derive the exact sharp supremum over all Frobenius-orthogonal pairs of rank $r$!).
2. **Exact Cure (`SOCA-Muon` / Subspace-Projected Polar Update):** Prove the exact necessary and sufficient condition under which a polar update preserves first-order zero interference $\langle G_A, \Delta W \rangle_F = 0$ across an entire preserved subspace $U_{\text{old}}$: specifically, prove that projecting onto the right/left orthogonal complement $P_\perp$ **BEFORE** computing the polar factor ($\mathrm{polar}(G P_\perp)$) **STAYS IN THE ORTHOGONAL COMPLEMENT** ($\mathrm{polar}(G P_\perp) (I - P_\perp) = 0$ identically! Why? Prove this exact algebraic identity for EVERY odd polynomial $p(G P_\perp)$ of $(G P_\perp)(G P_\perp)^\top$, including every finite Newton-Schulz iteration $X_k$!), **WHEREAS** projecting AFTER polar factorization ($(\mathrm{polar}(G)) P_\perp$) loses unit singular values (violates the Stiefel manifold!) AND AdamW on $G P_\perp$ breaks the right-nullspace!
   - **CHECK THIS INSIGHT!!** Is it REALLY true that for ANY odd polynomial $p(X) = X \sum_{j=0}^d c_j (X^\top X)^j$, if $X V = 0$ (right-nullspace constraint from previous task covariance $C_{\text{old}}$!), then $p(X) V = 0$ **EXACTLY AT EVERY SINGLE NEWTON-SCHULZ ITERATION**, while simultaneously achieving exact Stiefel norm $\|p(X)\|_2 = 1$ on the free subspace?!
   - Wait: what about **soft Schur preconditioning** $S_{\text{free}}(\alpha) = \alpha(C + \alpha I)^{-1}$ (`SOCA`) composed with Muon?! Prove the exact **Schur-Polar Drift Bound** for $\mathrm{polar}(G S_{\text{free}}(\alpha)^{1/2}) S_{\text{free}}(\alpha)^{1/2}$ vs bare Muon vs projected Muon!

### Pillar B: `Hodge-Muon` — Polar Factorization Destroys Skew-Symmetric / Lie-Algebraic Structure Unless Hodge-Split!
Consider optimizing a square operator $W \in \mathbb{R}^{n\times n}$ (attention projection, transition kernel, or residual map) decomposed into symmetric potential + skew curl: $W = S + K$ ($S^\top = S$, $K^\top = -K$).
1. **Exact Polar-Symmetry Preservation & Mixing Obstruction:**
   - Prove in exact-$\mathbb{Q}$ that for ANY odd polynomial $p(X)$ (hence exact polar factor & every Newton-Schulz iterate):
     - If $X^\top = X$ (symmetric), then $p(X)^\top = p(X)$ (stays symmetric!).
     - If $X^\top = -X$ (skew-symmetric, $\mathfrak{so}(n)$), then $p(X)^\top = -p(X)$ (stays skew-symmetric, and its polar factor $Q_K$ satisfies $Q_K^\top = -Q_K$ and $Q_K^2 = -P_{\mathrm{im}(K)}$ — an exact complex/symplectic structure $J$!).
     - **HOWEVER**, for a mixed gradient $G = G_S + G_K$, prove via an explicit exact-$\mathbb{Q}$ $2 \times 2$ / $3 \times 3$ witness that $\mathrm{polar}(G_S + G_K) \ne \mathrm{polar}(G_S) + \mathrm{polar}(G_K)$, AND quantify the exact **potential-to-curl leakage** (where a pure gradient step on $S$ induces unwanted curl rotation or vice versa when Muon is applied monolithically!).
2. **Exact Cayley-Polar Retraction (`Hodge-Muon`):**
   - Show that splitting $G = G_S + G_K$ and updating $S \leftarrow S - \eta_S\, \mathrm{NS}(G_S)$ (symmetric spectral-sign step) while updating the skew/orthogonal factor via **exact Cayley retraction** using $\mathrm{NS}(G_K) \in \mathfrak{so}(n)$ preserves exact orthogonality / exact contraction stability (`math0#321` bound $h(m^2 + m\rho + \beta^2) \le 2m$!) with **ZERO** cross-channel leakage!

### Pillar C: Exact-Q Newton-Schulz Fixed-Point & Oscillation Audit (`KG-ML-4`) + Spectral Eval-Leak Geometry
1. **Exact Rational Analysis of Muon's Quintic Iteration $f(x) = a x + b x^3 + c x^5$ (`a=34445/10000, b=-47750/10000, c=20315/10000` vs Exact Classical Newton-Schulz `f(x) = (3/2)x - (1/2)x^3` vs Exact Halley Rational `h(x) = x(3 + x^2)/(1 + 3 x^2)`):**
   - Compute in exact $\mathbb{Q}$ (`fractions.Fraction`):
     - Exact fixed points, stability derivative $f'(1)$, invariant oscillation band of Muon's `(3.4445, -4.7750, 2.0315)` coefficients (proving why Muon does NOT converge to $x = 1$ — it oscillates in an exact rational invariant band around $\approx 0.87$!),
     - Exact convergence rate comparison on small singular values $\sigma = 1/10, 1/100, 1/1000$: proving the exact cubic convergence order of Halley rational $h(x) = x(3+x^2)/(1+3x^2)$ vs quadratic classical NS vs Muon's fast-rise/oscillating quintic!
     - Exact **2-Step Hybrid (`Muon-Lift + Classical-NS/Halley Polish`)** that combines Muon's rapid small-$\sigma$ lift with exact convergence to `1.0000` (killing Muon's terminal oscillation band!).
2. **Pure-Math Lean 4 Blueprint (`ALETHEIA-SCOPE: pure-lean`):**
   - Isolate the 100% pure-math theorem bundle (odd-polynomial nullspace preservation $X V = 0 \implies p(X) V = 0$, symmetric/skew-symmetric invariance of odd matrix polynomials, exact `2x2` polar-mixing obstruction, exact Halley rational cubic convergence identity $1 - h(x) = \frac{(1-x)^3}{1 + 3x^2}$, and exact Muon quintic oscillation-band inequalities!) ready for a clean zero-Mathlib Lean 4 formalization!

## Mandatory Deliverables (ALL in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/`)
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/` and produce:
1. **`MUON_HODGE_THEORY_AND_WHY_PEEL.md`**: Dual-layer exposition (Plain-English First Principles first, then exact math + SOP-27 Why-Peel with T1-T4 sieve + Law-4 novelty tags `N0`/`N1`/`N2` + Pure-Math Lean 4 Blueprint + RTX 3080 GPU Kill Gates).
2. **`verify_muon_hodge_exact_q.py`**: Exact-$\mathbb{Q}$ R4 verifier (`fractions.Fraction`, `int`, stdlib only; ZERO floats, ZERO bare `assert`s, explicit planted-fault self-checks). Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) via `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` and verify bit-identical stdout SHA-256!
3. **`smoke_muon_hodge_cpu.py`** (CPU-ONLY fast PyTorch/NumPy smoke, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` — DO NOT touch GPU!):
   - Benchmark (a) **Continual 2-Task Matrix Regression**: Bare Muon vs AdamW vs Post-Projected Muon vs **`SOCA-Muon`** (measuring exact forgetting vs task-2 accuracy),
   - (b) **Hodge Potential-Curl Operator Learning**: Bare Muon vs **`Hodge-Muon`** (measuring cross-channel potential/curl leakage and stability),
   - (c) **Condition-Number Stress Test ($\kappa = 10^1, 10^2, 10^3$)**: Muon 5-step quintic vs Classical NS vs **Muon-Lift + Halley/NS Polish** (measuring singular-value spread & terminal error!).
   - Save `SMOKE_METRICS_STRIKE11.json`.
4. **`FINDINGS.md`** (`<= 30` lines): exact headline theorems, R4 SHA-256, smoke table, falsifiers, pure-math Lean blueprint, and GPU kill gates.

## Hard Rules
- **CPU-ONLY!** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`).
- ZERO em dashes (`—`), ZERO secrets, ZERO `/home/<user>` paths in prose, ZERO bare `assert`s.
- Post a concise `<= 8` line `[done]` message to the board with `FINDINGS.md` path, SHA-256, and key numbers, then call `swarm_wait`.
