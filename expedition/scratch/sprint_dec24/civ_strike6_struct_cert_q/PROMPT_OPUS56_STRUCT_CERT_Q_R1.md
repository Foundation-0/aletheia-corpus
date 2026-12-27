# Civilization Strike 6 (Round 1): StructCert-Q — Exact-Rational Nonlinear Structural Buckling, Seismic Base-Isolation & Controlled Vertical Collapse Stability Certification

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike6_struct_cert_q`.
CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). Pure Python 3 stdlib ONLY (`fractions.Fraction`, `math`, `json`, `hashlib`, etc.; ZERO third-party packages; ZERO bare `assert`s — use explicit `if ...: raise ValueError(...)`).

## Civilization Problem & Engineering Motivation
Structural collapse during earthquakes, nonlinear P-Delta gravity buckling, aeroelastic bridge flutter, and uncontrolled lateral toppling during urban demolition cause catastrophic loss of life and trillion-dollar infrastructure damage because standard engineering design codes rely on:
1. Linear modal / response-spectrum approximations that miss **nonlinear stiffness degradation, hysteretic softening, and P-Delta destabilization**,
2. Uncertified floating-point time-history simulations tested only on a handful of nominal ground-motion records instead of **certifying an entire bounded uncertainty envelope** of seismic forcing, damping, stiffness degradation, and asymmetric imperfections, and
3. Lack of machine-checkable exact-rational stability / safety-barrier certificates separating provably safe structures from catastrophic collapse regimes.

## Your Deliverable (`deliverable/`)
Build **`StructCert-Q`**, a self-contained, fast (<30s total CPU runtime), exact-rational validated flow-tube & Lyapunov/barrier certificate engine for nonlinear civil & structural engineering safety, designed for independent zero-shared-code verification and Round 2 adversarial audit:

### 1. Exact-Rational Structural Safety Certificate Engine (`deliverable/struct_cert_engine.py`)
Use outward-rounded integer dyadic-ball and/or exact `fractions.Fraction` affine / Picard-Lindelof interval arithmetic (floats may ONLY propose candidate Lyapunov matrices, step sizes, or control parameters — NEVER certify!):
- **Model 1 — Nonlinear Seismic Base-Isolated Multi-Story Structure with P-Delta Softening (`seismic_base_iso`):**
  Coupled 2-DOF base-isolator + superstructure shear frame with nonlinear softening restoring force $f_b(u_b) = k_b u_b / (1 + \beta u_b^2)$ (or cubic softening $k_b u_b - \alpha u_b^3$ with P-Delta gravity term $-m g u / h$) under bounded seismic ground acceleration $a_g(t) \in [-\bar a, +\bar a]$:
  - **Certified Seismic Survival Certificate:** Prove via exact rational Lyapunov / invariant-ellipsoid & validated flow-tube that for ALL admissible ground accelerations $|a_g(t)| \le \bar a_{\text{safe}}$ and stiffness/damping uncertainties, both base displacement and inter-story drift remain strictly inside the collapse limit ($|u_b| \le u_{\max}, |u_s - u_b| \le \delta_{\text{collapse}}$) for all $t \ge 0$!
  - **Linear Modal Blindness Counterexample (CRITICAL!):** Construct an explicit, physically realistic building + ground-pulse case where standard **linearized modal analysis** predicts peak inter-story drift safely below $\delta_{\text{collapse}}$, YET exact nonlinear P-Delta + softening flow-tube certification PROVES **unavoidable nonlinear buckling / collapse beyond $\delta_{\text{collapse}}$**!
- **Model 2 — Controlled Vertical Structural Collapse & Zero-Lateral-Kick Stability (`vertical_collapse_pdelta`):**
  Coupled vertical-drop + rotational-tilt P-Delta rigid-column/frame collapse dynamics with asymmetric column-removal timing error $\epsilon_t$ and lateral stiffness/mass eccentricity $\epsilon_e$:
  - **Exact Rational Vertical-Fall Safety Cone:** Certify an explicit rational imperfection box $(|\epsilon_t| \le \tau_{\text{safe}}, |\epsilon_e| \le e_{\text{safe}})$ where exact validated flow tubes prove strictly vertical fall ($|\theta(t)| \le \theta_{\text{safe}}$ throughout the entire drop height $H$, guaranteeing ZERO lateral kick onto neighboring structures!).
  - **Lateral-Toppling Instability Witness:** Certify an explicit slightly larger asymmetry $(\tau_{\text{unsafe}}, e_{\text{unsafe}})$ where nonlinear gravitational torque $m g L \sin\theta$ drives irreversible lateral toppling exceeding $\theta_{\text{topple}}$ — producing a sharp two-sided certified tolerance bracket on safe vertical collapse!
- **Model 3 — Nonlinear Bridge Aeroelastic Flutter & Parametric Damping Barrier (`bridge_flutter_barrier`):**
  Coupled torsional-heaving nonlinear aeroelastic oscillator (cubic aerodynamic damping + wind-speed destabilization parameter $U$):
  - Certify exact rational **critical flutter wind-speed bracket** $U_{\text{safe}} < U_{\text{crit}} \le U_{\text{flutter}}$ (exact rational Lyapunov global/local damping certificate at $U_{\text{safe}}$ proving exponential decay of all perturbations in the certified domain, PLUS exact nonlinear limit-cycle / escape witness at $U_{\text{flutter}}$!).
  - **Tuned Mass Damper (TMD) Upgrade Certificate:** Prove with exact rational certificates that adding a tuned mass damper strictly raises the certified flutter-free wind-speed ceiling $U_{\text{safe}}^{\text{TMD}} > U_{\text{safe}}^{\text{bare}}$ by a concrete certified percentage!

### 2. Zero-Shared-Code Independent Verifier (`deliverable/check_struct_certificate.py`)
- MUST import **NOTHING** from `struct_cert_engine.py`!
- Uses completely independent exact integer / `fractions.Fraction` outward-rounded interval arithmetic (including certified rational $\sin/\cos$ Taylor remainder bounds for $\sin\theta$ in Model 2!) to verify:
  - Every Picard-Lindelof enclosure step $X_k + [0, h] \cdot f(B_k) \subseteq B_k$,
  - Every Lyapunov / invariant-ellipsoid boundary inequality $\dot{V}(x, a_g) < 0$ across ALL forcing and parameter corners (exact rational sum-of-squares / interval-corner certification!),
  - Every collapse / toppling / flutter escape witness!
- Strict JSON rational decoder rejecting floats, NaN/Inf, Python `bool`, and duplicate keys + cryptographic `statement_sha256` binding model physics, parameter uncertainty box, and safety thresholds.
- Explicit fail-closed status codes: `ACCEPT`, `MATH_REJECT`, `SCHEMA_REJECT`, `BINDING_MISMATCH`, `EXEC_ERROR`.

### 3. Adversarial Mutation Suite + 3x R4 Mode Parity (`deliverable/mutation_tests.py`)
- At least **16** distinct structural/mathematical adversarial mutations (weakened P-Delta gravity load, understated PGA bound $\bar a$, inflated collapse drift limit, forged Picard box, widened vertical-collapse imperfection tolerance into toppling zone, overstated flutter wind speed $U_{\text{safe}}$, swapped `statement_sha256`, float-injected JSON token, tampered Lyapunov matrix, flipped collapse witness, etc.).
- Verify: `100%` of valid certificates `ACCEPT`, `100%` of mutated certificates reject cleanly (`0` false accepts, `0` crashes counted as rejections!).
- Verify **byte-identical** JSON summary output across all 3 R4 modes:
  - `python3 -I -B deliverable/check_struct_certificate.py --all --json`
  - `python3 -I -O -B deliverable/check_struct_certificate.py --all --json`
  - `python3 -I -B -W error deliverable/check_struct_certificate.py --all --json`

### 4. Documentation, Scope & Seal
- Write `deliverable/THEOREMS.md` (exact nonlinear structural ODEs, rational enclosure/Lyapunov theorems, P-Delta & flutter proofs, exact engineering scope & limitations — mathematical verification framework, not a substitute for licensed PE/building-code sign-off), `deliverable/README.md` (clean public prose, ZERO em dashes U+2014, ZERO `/home/` paths, ZERO internal IDs), and seal `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` clean, `0` `__pycache__`).
- Write `deliverable/FINDINGS.md` (`<=38` lines) summarizing every certified safe/unsafe structural benchmark, linear modal blindness numbers, exact vertical-collapse safe/toppling bracket, bare vs TMD flutter wind-speed gain (%), independent checker verdict, mutation kill score (`K/K`), 3x R4 SHA-256, and `SHA256SUMS` count.

Keep runtime crisp (<30s total CPU) so you finish cleanly well inside the 1200s budget! Execute and verify every command on disk before finishing.
