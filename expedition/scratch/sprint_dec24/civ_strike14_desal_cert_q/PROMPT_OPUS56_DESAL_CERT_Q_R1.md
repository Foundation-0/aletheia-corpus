# Civilization Strike 14 — DesalCert-Q (Opus 5.6 Round 1)
# Zero-Float Exact-Q Verifier for Seawater Reverse-Osmosis Desalination:
# Nonlinear Concentration-Polarization / Gypsum-Scaling Runaway & Specific-Energy Optimization

You are designing and verifying **DesalCert-Q**, an end-to-end exact-rational (`fractions.Fraction`, ZERO IEEE-754 floats in any solver, bound, certificate, or verifier) safety and energy-efficiency verifier for multi-element seawater reverse-osmosis (SWRO) desalination trains with an isobaric pressure exchanger (PX).

## Why This Matters for Civilization
Over 300 million people rely on reverse-osmosis desalination. Two competing failures limit clean water cost and reliability:
1. **Tail-Element Scaling & Osmotic Pinch:** As permeate is extracted along a 6-to-8-element pressure vessel, brine concentration $c_k$ rises, hydraulic pressure drops along the spacer channel, and exponential boundary-layer concentration polarization $\beta_k = \exp(J_{w,k}/k_c)$ amplifies wall concentration $c_{w,k} = \beta_k c_k$. Linearized average-flux calculators miss the nonlinear feedback where modest feed-salinity/temperature/PX-leakage perturbations push tail elements past the gypsum/CaSO4 supersaturation ceiling ($c_{w,k} > c_{\text{scale}}$) or into zero-net-driving-pressure osmotic pinch ($P_k - \pi(c_{w,k}) \le 0$).
2. **Excess Electricity Consumption (`SEC`, kWh/m³):** Because operators lack certified bounds across feed-salinity, temperature, and PX-mixing uncertainty boxes, single-stage vessels are run either over-pressurized (wasting substantial electrical energy via brine throttling / excess feed head) or at low recovery (increasing intake pumping and brine discharge).

## Exact Mathematical & Engineering Specification (ALL EXACT `Fraction` / `int`, ZERO FLOATS!)
Work inside `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike14_desal_cert_q/deliverable/`.
1. **Exact Rational Coupled Multi-Element SWRO + Isobaric PX Physics (`desal_engine.py`):**
   - Model an $N$-element pressure vessel (e.g., $N=7$ or $N=8$ spiral-wound SWRO elements in series) coupled to a high-pressure feed pump (efficiency $\eta_p$), booster pump ($\eta_b$), and isobaric pressure exchanger (PX efficiency $\eta_{\text{px}}$ and brine-to-feed mixing leakage $\varepsilon_{\text{mix}}$).
   - At each element $k \in \{1,\dots,N\}$, solve the coupled exact-rational interval / monotone fixed-point inequalities for:
     - Permeate flux $J_{w,k}$ driven by net driving pressure $\text{NDP}_k = P_k - \Delta P_{\text{loss},k}/2 - \pi(c_{w,k})$, using certified rational enclosures of $\exp(x)$ (Taylor remainder bounds with proved monotone lower/upper rational polynomials on bounded $x \in [0, X_{\max}]$) so that concentration polarization $\beta_k = \exp(J_{w,k}/k_{c,k})$ is enclosed strictly with mathematical soundness (no float `math.exp` anywhere!).
     - Salt mass balance across the element + spacer-channel hydraulic pressure drop $\Delta P_k = \kappa_f Q_k^2$ (nonlinear quadratic flow drop) + temperature-dependent water permeability $A(T)$ and osmotic coefficient $\alpha_\pi(T)$.
     - Tail-element safety invariants:
       - Anti-scaling: $c_{w,k} \le c_{\text{scale}}(T)$ for every element $k$ (exact CaSO4/gypsum wall-concentration saturation limit),
       - Anti-pinch: $\text{NDP}_k \ge \text{NDP}_{\min} > 0$ (no dead/reverse-osmosis tail element),
       - Anti-telescoping: $\Delta P_k \le \Delta P_{\max}$ and element flux $J_{w,k} \le J_{\max}$ (no lead-element fouling/compaction).
     - Exact Specific Energy Consumption $\text{SEC}$ (exact rational kWh/m³ of permeate produced) including intake/HP-pump/PX-leakage/booster-pump power.
2. **Prove FOUR Concrete Quantitative Discoveries with Certified Rational Witness Boxes (`certs/*.json`):**
   - **Certificate 1 (Linearized / Uniform-Flux Blindness):** Construct a realistic SWRO operating point where textbook constant-CP / average-flux approximation declares the vessel SAFE (positive margin below scaling and above pinch), while exact nonlinear coupled enclosure proves tail-element gypsum scaling runaway ($c_{w,N} > c_{\text{scale}}$) and/or lead-element flux compaction violation!
   - **Certificate 2 (Feed Disturbance / PX-Leakage Cliff):** Prove an exact sharp operating cliff (relative parameter bracket width $\le 1/100$, ideally $\le 1/256$) between a certified SAFE nominal operating point and an UNSAFE disturbed point under realistic seawater salinity/temperature/PX-mixing excursion.
   - **Certificate 3 (Certified Energy-Optimal Two-Stage / Tapered-Permeability Upgrade vs Single-Stage Conservative Baseline):** Compare a standard conservative single-stage uniform-element baseline that satisfies ALL safety invariants across the FULL 3D uncertainty box (e.g. feed salinity $\pm 5\%$, seawater temperature $\pm 3^\circ\text{C}$, PX mixing leakage range, subdivided into exact rational cells) against a certified **internally staged design (ISD: low-$A$ lead elements + high-$A$ tail elements) and/or inter-stage booster schedule** delivering the SAME or HIGHER permeate recovery across the EXACT SAME full uncertainty box, proving a rigorously certified **exact-$\mathbb{Q}$ reduction in worst-case / nominal Specific Energy Consumption (`SEC`, kWh/m³) AND peak lead-element flux margin**!
   - **Certificate 4 (Tight Necessary Energy Obstruction — Thermodynamic Minimum + Non-Ideal Loss Floor):** Prove a sharp exact-$\mathbb{Q}$ lower bound on achievable SEC for any safe schedule at recovery $R$ (Gibbs/van 't Hoff osmotic work integral plus finite-flux resistance + PX/pump losses) and quantify the exact gap from our certified ISD/inter-stage design to the thermodynamic/irreversibility floor.
3. **Zero-Shared-Code Independent Verifier (`verify_desal_certs.py`):**
   - Independently parses `certs/*.json` (using ONLY `fractions.Fraction` / `int`, ZERO imports from `desal_engine.py`), verifies every cell enclosure, every exponential enclosure inequality, every mass/pressure/energy balance, every safety bound, and SHA-256 certificate digests!
4. **Hard Mutation & Negative-Control Suite (`mutation_tests.py`):**
   - At least `150` distinct pinned AND unpinned mutations (e.g. perturbing wall-concentration bounds, flipping $\exp$ enclosure signs, omitting PX mixing leakage, loosening osmotic pressure, shrinking uncertainty box, dropping a cell, altering SEC denominator, tampering digest, relaxing flux/scaling limits) — EVERY mutation MUST be KILLED (`100%` kill rate) by `verify_desal_certs.py`!
5. **Strict Hygiene & Parity:**
   - Zero `float`, zero `math.exp`, zero `assert` statements (`if not ...: raise ...` only!).
   - Verify 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on ALL scripts.
   - Generate `deliverable/SHA256SUMS` covering all deliverable files.
   - Write `deliverable/FINDINGS.md` (`<= 40` lines, exact rational numbers & percentages, zero em-dashes U+2014, zero `/home/` paths, zero internal IDs) and verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/FINDINGS.md --dupes --strict` passes `0/0`.

Go straight to design, implementation, and rigorous verification. Leave zero placeholders, zero floats, and zero skipped checks.
