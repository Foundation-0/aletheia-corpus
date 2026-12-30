# Task: `LPI-421` Track A — Pure Mathematical Derivation, Obstruction Resolution & SOP-27 Why-Peel of `Foundation-0/continuum#101`

## Scope & Strict Guardrails
- **100% PURE MATHEMATICS, MATHEMATICAL PHYSICS, STATISTICAL MECHANICS & DIFFERENTIAL GEOMETRY ONLY.**
- **DO NOT touch the GPU (`CUDA_VISIBLE_DEVICES=""`).**
- **DO NOT run `lake`, `lake build`, `lean`, or `leanchecker`** during this run (another heavy GPU job is active on the host; Lean compilation will happen in a dedicated follow-up once GPU is idle).
- **DO NOT modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/continuum/` or push/comment on GitHub.** Read-only inspection of `publish/continuum/` is allowed; write ALL outputs strictly under:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_a_opus56/`
- Keep `PYTHONDONTWRITEBYTECODE=1` (`python3 -I -B`), zero `__pycache__`, `WEIGHTS=0`, lightweight CPU-only symbolic checks (`SymPy` / `fractions.Fraction`, `<500 MiB` RAM).

## Core Research Question (`LPI-421`)
> "Universal laws and forces as derivative of the principle of equilibrium: entropy is a local artifact of equilibrium (local noise/chaos = zoomed-out uniformity) and limited resolution — at Laplace-demon resolution events are deterministic. Explored in `Foundation-0/continuum` PR `#101` (`Research intake: entropic Madelung equilibrium and rotating horizons`), which needs finishing and rigorous convergence with `continuum` theory."

## Required Primary T⁰ Inputs (Read Verbatim Before Writing Anything)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr101_files/studies/entropic-madelung-equilibrium/README.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr101_files/studies/entropic-madelung-equilibrium/sources/2026-12-29-google-ai-mode.md` (ALL 1,576 lines — including Turns 1–19 AND the 3 prompts at Turns 20, 21, 22 whose answers failed to generate!)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr101_meta.json` (contains the PR body and `orda-aska`'s exact PR comment listing the 3 algebraic obstructions!)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/PR101_T0_EXCAVATION_AND_INTERPOSE.md` (context on existing `continuum` / `definition` anchors `P11` and `V17`)
5. Inspect relevant read-only pure-math/physics files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/continuum/` (e.g., `expedition-double-slit-continuum/`, `studies/`) so every convergence claim is grounded in exact file/theorem citations (ZERO memory or hand-waving).

## Mandatory Deliverables (Inside `scratch/sprint_dec24/continuum_pr101_equilibrium/track_a_opus56/`)

### Deliverable 1: Exact Resolution of PR `#101`'s 3 Algebraic Obstructions & Completion of Turns 20–22
Perform every derivation rigorously from first principles and verify every algebraic/matrix/series identity with an independent exact symbolic Python script (`verify_pr101_math.py` using `SymPy` and `fractions.Fraction`, R4 3/3 clean):
1. **Obstruction 1 — Auxiliary Action & $\Lambda$ Prescription (`L_aux` vs $-\operatorname{Tr}\log(I+X)$):**
   - Check the exact variation of the transcript's auxiliary Lagrangian vs Bianconi's Gravity-from-Entropy (GfE) matrix-logarithm Legendre dual:
     - Prove exact substitution identity for $L_{\text{aux}}(H, X) = \operatorname{Tr}[\ln H - H + I - H X]$ (and compare against the transcript's printed signs/terms): solve $\delta L_{\text{aux}} / \delta H = 0 \implies H^{-1} = I + X$, evaluate on-shell $L_{\text{aux}}|_{H=(I+X)^{-1}} = -\operatorname{Tr}\ln(I+X)$ with ZERO leftover $\operatorname{Tr} X$, vs the transcript's mismatched sign/term that leaves an uncancelled linear $\operatorname{Tr} X$!
     - Test explicitly via expansion to $O(X^3)$ whether any local field redefinition absorbs the leftover $\operatorname{Tr} X$, OR whether an auxiliary scalar density + Lagrange multiplier (the $\Lambda$ prescription) is required.
2. **Obstruction 2 — Unified Variational Action & 4 Coupled Stationary Equations + Matrix-Log Domain:**
   - Derive all 4 coupled Euler–Lagrange stationary equations (metric/auxiliary field $H$, metric $g$, Madelung density $\rho$, phase $\theta$) from the repaired coordinate-free action; verify explicitly whether the Madelung continuity equation and quantum/entropic Hamilton–Jacobi equation follow from ONE consistent action (PR `#101` README acceptance criterion 1).
   - Establish the exact positive-definiteness boundary for $\ln \tilde{G}$: prove why $\det \tilde{G} > 0$ is strictly weaker than $\tilde{G} \succ 0$ (construct explicit $2\times 2$ / $4\times 4$ indefinite counterexamples with $\det \tilde{G} > 0$ and negative eigenvalues where real matrix $\ln \tilde{G}$ fails to exist!), and analyze the Lorentzian-signature vs Euclidean/Riemannian positive-definite cone obstruction cleanly (README acceptance criteria 2–3).
3. **Obstruction 3 — Rotating Horizon Ansatz, Wallstrom Seam & Inner Horizon Surface Gravity $\kappa_-$:**
   - Analyze the slow-rotation / Newman–Janis ansatz with Madelung phase $\theta = -Et + S_r(r,\vartheta) + n\hbar\varphi$ (Wallstrom quantization condition $\oint \nabla \theta \cdot dx = 2\pi\hbar n$).
   - Prove the exact Implicit Function Theorem theorem for a generic non-degenerate inner root $\Delta_0(r_0) = 0, \Delta_0'(r_0) \neq 0$: $r_-(a) = r_0 - a^2 \Delta_2(r_0)/\Delta_0'(r_0) + O(a^4)$ implies $\kappa_-(a) \neq 0$ generically! Classify precisely what additional degeneracy ($\Delta_0'(r_0) = 0$, extremal/double root) or Bonanno logarithmic-attractor condition is required for $\kappa_- = 0$ (README acceptance criteria 3–4).
4. **Honest Completion of Turns 20, 21, and 22:**
   - Read the exact user prompts at `## 20.`, `## 21.`, and `## 22.` of `2026-12-29-google-ai-mode.md` and answer each rigorously, separating proved theorems from failed/over-claimed heuristics in the transcript!

### Deliverable 2: Deep SOP-27 Recursive "Why?" Peel + T1–T4 False-Bedrock Sieve on `LPI-421`
Peel the core thesis (*universal laws & forces as derivative of equilibrium; entropy as local coarse-grained artifact of finite resolution over deterministic microscopic flow*) all the way to certified bedrock:
- **Layer 1 (Exact Finite-Resolution Coarse-Graining Identity):** Prove the exact theorem for any finite probability/measure space $(X, \mu_t)$ under invertible measure-preserving deterministic flow $\Phi_t$ and conditional-expectation / quotient coarse-graining $\Pi_\varepsilon$:
  - Fine-grained entropy is strictly invariant: $H(\mu_t) = H(\mu_0)$ (Laplace-demon determinism).
  - Coarse-grained entropy excess is identically the relative entropy (KL divergence) to the coarse-grained manifold:
    $$H(\Pi_\varepsilon \mu_t) - H(\mu_t) = D_{\mathrm{KL}}(\mu_t \,\|\, \Pi_\varepsilon \mu_t) \ge 0$$
    with equality iff $\mu_t = \Pi_\varepsilon \mu_t$ (microscopic state lies strictly on the resolved equilibrium/macro manifold!).
  - Connect this directly via exact typed algebra to `P11` ($\Pi \Phi_{\mathrm{micro}} = \Phi_{\mathrm{macro}} \Pi + R$, $T\|R\|_1$ defect telescope) and `V17` (Schnakenberg cycle entropy production $\Sigma_{\mathrm{alg}} = 0 \iff J = 0$, detailed balance iff zero cycle affinities!).
- **Layer 2 (Exact Obstruction to "Equilibrium Alone Gives Arrow of Time"):**
  - Peel honestly: deterministic measure-preserving $\Phi_t$ + fixed coarse-graining $\Pi_\varepsilon$ is **time-reversal symmetric** ($H(\Pi_\varepsilon \mu_{-t}) \ge H(\mu_0)$ just as $H(\Pi_\varepsilon \mu_{+t}) \ge H(\mu_0)$ when $\mu_0 = \Pi_\varepsilon \mu_0$!). Prove why a strictly monotone thermodynamic arrow requires an asymmetric boundary condition (low-entropy initial preparation / Past Hypothesis) or non-invertible semi-group / Mori–Zwanzig memory closure!
- **Layer 3 (Equilibrium-Derivative Forces vs Conservative/Reversible Dynamics — GENERIC / Metriplectic Structure):**
  - Peel honestly: purely entropic/gradient forces ($\dot{x} = M \nabla S$, dissipative relaxation to equilibrium) CANNOT generate oscillatory/Hamiltonian/inertial/Lorentz forces without a skew-symmetric symplectic/Poisson bracket $L \nabla E$ satisfying the GENERIC degeneracy identities $L \nabla S = 0, M \nabla E = 0$! Show exact conditions under which conservative forces emerge from an extended equilibrium principle (e.g., stationary action / Madelung Fisher-information quantum potential $Q = -\frac{\hbar^2}{2m} \frac{\nabla^2 \sqrt{\rho}}{\sqrt{\rho}}$ / maximum-caliber path equilibrium) vs where equilibrium-alone hits a genuine T4 obstruction!
- **Layer 4 (Squarefree $\mu^2(n)$ Deterministic Chaos & Bandlimited Continuum Seam):**
  - Verify the transcript's squarefree $\mu^2(n)$ positive topological entropy $(6/\pi^2)\log 2$ (Sarnak / Cellarosi–Sinai / Mirsky) claim cleanly (exact theorem, zero-measure-theoretic entropy vs positive topological entropy — distinguish Kolmogorov–Sinai measure-theoretic entropy from topological entropy!) and audit the double-slit Route A/B & Wallstrom seam against `publish/continuum/expedition-double-slit-continuum/`.
- Apply the **4-Test False-Bedrock Sieve (`T1` prototype/bug, `T2` basis/metric/ansatz swap, `T3` dual/quotient/inversion flip, `T4` explicit true-bedrock certificate)** to EVERY obstruction (Bianconi auxiliary mismatch, Lorentzian log cone, $\kappa_- = 0$, Arrow-of-Time symmetry, GENERIC conservative force necessity, Wallstrom phase quantization)!

### Deliverable 3: Exact Bare-Operator Map + Pure-`Init` Lean 4 Specification Ready for PR `#101`
1. State a **Stage A -> Stage B coordinate-free Bare-Operator Summary Table** (pure mathematics only, zero domain smuggling) capturing every proved theorem, exact identity, exact hypothesis, and exact obstruction.
2. Provide exact **Pure-`Init` Lean 4.36/4.37 theorem statements & proof sketches** (NO `lake build` yet — write them cleanly into `track_a_opus56/LEAN4_BLUEPRINT_PR101.md`) for the provable finite-state/algebraic core that can be formalized cleanly into `Foundation-0/continuum` PR `#101` (with zero `sorry`, standard axioms only, and passing Aletheia Invariant `I3` non-vacuous witnesses!):
   - Exact finite-space coarse-graining identity & KL non-negativity / deterministic invariance (`H_coarse - H_fine = D_KL`),
   - Exact `Π Φ_micro = Φ_macro Π + R` commutator-defect bound connecting to `P11`,
   - Exact `2×2` algebraic matrix-log cone counterexample ($\det > 0$ yet indefinite, proving `det > 0` insufficient),
   - Exact auxiliary action on-shell identity (`L_aux` repaired vs leftover `Tr X` obstruction),
   - Exact IFT slow-rotation inner-horizon perturbation expansion (`Δ₀'(r₀) ≠ 0 => κ₋ ≠ 0`).

## Required Output Report
Write your full report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_a_opus56/OPUS56_LPI421_TRACK_A_REPORT.md`
Start line 1 with `# VERDICT: TRACK_A_COMPLETE` (or `# VERDICT: BLOCKED`). Include:
- Exact symbolic verification results from `verify_pr101_math.py` (R4 3/3 PASS + SHA-256),
- Concise executive summary of all 3 obstruction resolutions + Turns 20–22 completion,
- Complete SOP-27 Why-Peel + T1–T4 False-Bedrock table,
- Exact typed bridges to `Foundation-0/continuum` (`expedition-double-slit-continuum`, `P11`, `V17`) and `LEAN4_BLUEPRINT_PR101.md` pointer,
- Pure mathematical Bare-Operator Handoff Table (exact objects, identities, and obstructions).
