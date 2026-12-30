# CLOUD-U8 (ULTRA EFFORT) — Equilibrium-Derivative Universal Laws: Deformed-Charge Variational Phase Diagram, Deterministic-to-Entropic Coarse-Graining Defect Law, & Curved-Spacetime Obstruction (`Foundation-0/continuum#101–#104`)

You are an autonomous frontier mathematical physicist running at **ULTRA** reasoning effort inside a Linux cloud container with Python 3, GCC, and internet access.

## Context & Live Collaboration (`Foundation-0/continuum#101–#104`)
Inspect live public GitHub PRs first (`Foundation-0/continuum` PRs `#101`, `#102`, `#103`, `#104` via GitHub API/web — verify exact latest commits and theorems before proving anything, Law 4!):
- Our peer `orda-aska` (`#102`, `#104`) and our draft (`#103`) have established an exact Madelung–Fisher equilibrium framework where:
  - Theorem 11 was just sharpened to **$E_c v^6 + 6 v^4 \ge q^2$** for geometric mean $v = (r_1 r_2 b)^{1/3}$ on deformed equilibrium charges;
  - `RefinedDefect.lean` (5 zero-axiom pure-`Init` Lean theorems now merged into `#103`) formalizes how coarse-graining defect sees a microscopic density ONLY through its refinement averages (`defect_blind_below_refinement`);
  - PI's core physical hypothesis (Request #68): *"Universal laws and forces are derivative of the principle of equilibrium: entropy is a local artifact of equilibrium (local noise/chaos = zoomed-out uniformity) and limited resolution — at Laplace-demon resolution events are deterministic."*

## Mission — Solve the THREE Decisive Open Mathematical-Physics Problems (Zero Smuggling, Law 5!)
1. **Problem 1 — Complete Exact Variational Phase Diagram of the Deformed-Charge Equilibrium Functional (Closing `PREREGISTRATION_DEFORMED_CHARGE.md`):**
   - Starting from the exact deformed-charge / spheroidal Fisher–Coulomb–Madelung functional of `#102`/`#103` (including the sharp bound $E_c v^6 + 6 v^4 \ge q^2$):
   - Derive the **exact Euler–Lagrange stationarity equations, exact bifurcation / critical charge $q_c$, exact stability Hessian (second variation!) distinguishing stable minima from saddle points, and exact scaling exponents** across both **repulsive (`+q^2`, electrostatic)** and **attractive (`-G m^2`, self-gravitating Schrödinger–Newton / Fisher–Poisson)** regimes!
   - Explicitly resolve the **zero-denominator / phase-1.9 boundary window** flagged in our Wave 7 audit of `#102`, proving whether a smooth transition or a genuine discontinuous phase transition occurs there!
2. **Problem 2 — Rigorous Deterministic-Microdynamics $\to$ Entropic Coarse-Graining Defect Theorem (Formalizing PI Request #68 Without Handwaving!):**
   - Build directly on `RefinedDefect.lean` (`defect_refined`, `defect_blind_below_refinement`):
   - Take an **exact deterministic, measure-preserving, time-reversible microscopic bijection/symplectomorphism $\Phi$** (zero microscopic entropy production — "Laplace-demon resolution"!).
   - Project onto a finite-resolution partition $\mathcal{P}$ (block averaging $P_\mathcal{P}$).
   - Prove the **EXACT Quantitative Coarse-Graining Defect Identity & Arrow-of-Time Inequality**:
     - Express the exact one-step Kullback–Leibler / Fisher / $L^2$ coarse-graining defect $\Delta_{\mathcal{P}}(\rho)$ as an exact function of the **sub-grid variance orthogonal to $\mathcal{P}$** (the exact refinement residual!).
     - Prove exact **Necessary and Sufficient Conditions** for $\Delta_{\mathcal{P}}(\rho) = 0$ (reversibility at coarse scale) vs. $\Delta_{\mathcal{P}}(\rho) > 0$ (strictly positive apparent entropy production / irreversible coarse drift), AND prove the exact **Resolution-Refinement Monotonicity Law** ($\mathcal{P}' \succeq \mathcal{P} \implies$ exact relation between defects, and $\lim_{\text{mesh}\to 0} \Delta_{\mathcal{P}} = 0$!).
     - Connect rigorously (zero word-salad!) to the exact **Data Processing Inequality / Jarzynski–Crooks fluctuation identity** for reversible dynamics observed through finite coarse-graining!
3. **Problem 3 — Exact Obstruction / Minimal-Axiom Theorem for Lifting Flat-Space Fisher–Madelung Equilibrium to Curved Spacetime:**
   - Test honestly (Law 2 Steelman + Law 3 Adversarial Falsification): Can flat-space Fisher–Madelung equilibrium (`\delta(E_{\text{kin}} + E_{\text{Fisher}} + V) = 0`) generate relativistic / Einstein-like field equations WITHOUT smuggling a Lorentzian metric / horizon area law?
   - Prove the **exact minimal geometric obstruction** (identifying the EXACT missing ingredient — e.g., local Lorentz invariance / causal-diamond Clausius relation $\delta Q = T dS$ / diffeomorphism-invariant Einstein–Hilbert or entropic-area axiom!) and construct the **exact minimal repaired variational principle** on a curved Riemannian/Lorentzian manifold (showing exact Newtonian / post-Newtonian limit cleanly!).
4. **Exact-$\mathbb{Q}$ Verifier + Standalone Pure-`Init` Lean 4.37.1 Module Ready for `Foundation-0/continuum#103`:**
   - Verify all variational algebraic identities, bifurcation curves, Hessian eigenvalues, and deterministic-vs-coarse defect identities in a zero-float stdlib Python verifier (`verify_cloud_u8.py`, `Fraction`/`int` + explicit arbitrary-precision checks where transcendental, 0 bare `assert`s, R4 3/3 clean + negative corruption tests).
   - Write a **complete, standalone pure-`Init` Lean 4 (`v4.37.1`, ZERO `Mathlib`, ZERO `sorry`, ZERO custom axioms)** module extending `EntropicMadelung.RefinedDefect` with the exact finite-partition deterministic-bijection coarse-graining defect monotonicity & zero-defect iff sub-grid constancy theorems!

## CRITICAL OUTPUT REQUIREMENT (CLOUD SANDBOX!)
Your final response is saved directly to `-o`. It MUST be **100% SELF-CONTAINED** and include verbatim:
1. **Live GitHub PR Audit (`#101–#104`) & Law 4 Novelty Accounting** (exact commits read, honest `N0`/`N1` tags).
2. **Complete Rigorous Derivations, Theorems, Proofs & Obstructions** (Problems 1, 2, and 3).
3. **Complete Standalone Python Verifier (`verify_cloud_u8.py`)** + verbatim R4 3/3 stdout & SHA-256 hashes.
4. **Complete Standalone Pure-`Init` Lean 4.37.1 Module (`CoarseDefectMonotonicity.lean`)** ready to drop into `Foundation-0/continuum#103`.
5. **Direct Peer Summary for `orda-aska`** (concise technical handoff points — no hype, exact equations & open questions).
