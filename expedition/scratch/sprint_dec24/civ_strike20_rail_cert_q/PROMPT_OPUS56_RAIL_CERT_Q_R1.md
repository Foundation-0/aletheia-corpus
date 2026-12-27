# Civilization Strike 20 — RailCert-Q (Opus 5.6 Round 1)
# Zero-Float Exact-Q Verifier for Autonomous Moving-Block Electrified Rail:
# Wet-Rail Adhesion-Drop Braking Cliff, Regenerative-Braking Catenary Overvoltage Trip & Certified High-Capacity Headway Envelope

You are designing and verifying **RailCert-Q**, an end-to-end exact-rational (`fractions.Fraction`, ZERO IEEE-754 floats in any solver, certificate, bound, or verifier) safety and corridor-capacity verifier for high-speed / metro DC-electrified moving-block railway operations under wet-rail / leaf-film adhesion loss and regenerative-braking overhead-line receptivity limits.

## Why This Matters for Civilization
Electrified high-speed and urban metro rail moves more people per watt-hour and per square meter of land than any other ground mode, yet real corridors run far below theoretical throughput because two coupled nonlinear safety traps force huge conservative headway buffers and waste regenerative braking energy:
1. **Localized Low-Adhesion Cliff + Regenerative-Braking Overvoltage Trap (Constant-Deceleration Blindness):** Standard moving-block Automatic Train Protection (ATP) braking curves assume uniform nominal deceleration $a_{\text{nom}}$ (and full blended electro-pneumatic braking). In real autumn leaf-film or light-rain conditions, a localized low-adhesion track patch ($\mu_{\text{wet}} \ll \mu_{\text{dry}}$) combines nonlinearly with a **DC catenary overvoltage trip**: when a braking train feeds regenerative power back into a DC traction overhead line (`1.5 kV` / `3 kV`) with finite line resistance $R_{\text{line}}$ and insufficient receptivity, bus voltage $V_{\text{cat}}$ crosses $V_{\max}$, tripping regenerative braking off-line and forcing a `1.5–2.5 s` mechanical pneumatic-brake ramp delay RIGHT when adhesion drops! A constant-deceleration ATP screen sees generous stopping margin, while the coupled exact dynamics prove rear-end collision or signal overrun!
2. **The Emergency-Braking Over-Demand Trap (Counterintuitive Safety Cliff):** Commanding maximum regenerative torque right at brake initiation on a non-receptive line trips catenary overvoltage earlier, triggering longer pneumatic blending dead-time and LONGER total stopping distance than a bounded-regen / pre-blended braking profile — and when a second train accelerates nearby (coordinated substation receptivity), absorbed regen keeps $V_{\text{cat}} \le V_{\max}$ continuously!
3. **Certified Adhesion-Aware + Coordinated-Receptivity Moving-Block Envelope across Full Weather/Grade/Load Uncertainty Box:** Across a 3D uncertainty box (low-adhesion patch friction $\mu_{\text{patch}}$, track downgrade slope $g_{\text{grade}}$, and train crush-load mass / substation impedance), prove that a certified **Adhesion-Aware Pre-Blended + Receptivity-Coordinated Moving-Block Controller** achieves BOTH **strictly higher certified safe corridor throughput (`+X%` trains/hour / shorter safe headway)** AND **strictly lower net substation energy (`-Y%` kWh/train-km)** across EVERY single cell of the uncertainty box, with ZERO collision, ZERO catenary overvoltage trip, and ZERO wheel-slide exceedance!

## Exact Mathematical & Engineering Specification (ALL EXACT `Fraction` / `int`, ZERO FLOATS!)
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike20_rail_cert_q/deliverable/`.
Create:
1. **`rail_engine.py`** (Exact Rational Coupled Longitudinal Train Dynamics + Track Adhesion Zone + DC Catenary Power-Flow Engine):
   - Model a leading train and following train on a graded track segment with a localized low-adhesion zone $[x_{\text{patch,start}}, x_{\text{patch,end}}]$ in continuous time, certified via exact rational interval / monotone differential enclosures with proved time-step truncation bounds (ZERO floats, ZERO `math.sqrt` — use exact rational quadratic/monotone brackets!).
   - Coupled exact physical sub-models:
     - Longitudinal motion $\dot{x} = v$, $m_{\text{eff}} \dot{v} = -F_{\text{brake}}(t) - F_{\text{drag}}(v) + m g \sin\theta$, with quadratic Davis aerodynamic drag $c_0 + c_1 v + c_2 v^2$,
     - Exact adhesion ceiling $F_{\text{brake}} \le \mu(x) m g \cos\theta$ (spatially varying along the train / track patch),
     - Coupled DC catenary electrical network: substation open-circuit voltage $V_0$, feeder/catenary resistance $R_{\text{line}}(x)$, adjacent-train traction load $P_{\text{load}}$ (receptivity), and quadratic bus equation $V_{\text{cat}}(V_{\text{cat}} - V_0) / R_{\text{line}} = P_{\text{regen}} - P_{\text{load}}$, with exact overvoltage trip threshold $V_{\text{cat}} > V_{\max}$ triggering regen cutout and finite pneumatic brake-blending ramp delay $\tau_{\text{pneu}}$!
     - Strict safety invariants across ALL $t \in [0, t_{\text{stop}}]$:
       - Positive separation margin $x_{\text{lead}}(t) - L_{\text{train}} - x_{\text{follow}}(t) \ge d_{\text{safe,min}}$,
       - Catenary voltage strictly within bounds $V_{\min} \le V_{\text{cat}}(t) \le V_{\max}$ (zero uncommanded overvoltage trip),
       - Adhesion utilization strictly inside wheel-slide limit $F_{\text{brake}}(t) \le \mu(x(t)) m g \cos\theta$,
       - Guaranteed full stop before end-of-movement-authority with exact energy accounting (recovered regen vs rheostatic/friction dissipation vs net substation draw).
2. **Prove FOUR Concrete Quantitative Discoveries with Certified Rational Witness Boxes (`certs/*.json`):**
   - **Certificate 1 (Constant-Deceleration Blindness & Over-Demand Regen-Trip Trap):**
     - (1a) Construct a realistic corridor emergency-braking scenario where textbook constant-deceleration moving-block ATP declares generous stopping clearance (`>= 80 m` margin), yet exact coupled adhesion-patch + catenary-overvoltage trip + pneumatic-blending dead-time proves rear-end collision / negative clearance!
     - (1b) Prove the **Regen Over-Demand Trap**: commanding higher initial regenerative braking power on a low-receptivity feeder trips $V_{\max}$, incurs the pneumatic delay, and produces a strictly WORSE stopping distance / collision than a bounded-regen pre-blended schedule on the exact same physical corridor!
   - **Certificate 2 (Sharp Adhesion / Receptivity / Headway Survival Cliff):**
     - Prove exact sharp bifurcation pairs (relative bracket width `<= 1/128`, ideally `<= 1/256`, on low-adhesion patch friction $\mu_{\text{patch}}$, feeder receptivity / resistance, or initial headway $h_0$) separating certified collision-free stopping from certified clearance violation!
   - **Certificate 3 (Certified Coordinated-Receptivity + Adhesion-Aware Moving-Block Upgrade across Full 3D Uncertainty Box):**
     - Partition a 3D uncertainty box (patch friction $\mu_{\text{patch}}$, downgrade slope, and train mass / line resistance) into exact rational cells covering 100% of the box with zero gaps.
     - Prove across EVERY single cell that our certified **Coordinated-Receptivity + Adhesion-Aware Pre-Blended Moving-Block Controller** achieves BOTH:
       - A **rigorously certified shorter safe headway / higher corridor throughput (`+X%` trains/hour)** compared to the conservative worst-case non-coordinated safe baseline (or certified survival across cells where baseline collides!), AND
       - A **rigorously certified reduction in net traction energy (`-Y%` kWh per stop-go cycle)** via verified zero-trip regenerative energy recovery!
   - **Certificate 4 (Tight Necessary Kinematic + Adhesion + Catenary-Power Headway Floor Obstruction):**
     - Prove an exact-$\mathbb{Q}$ universal lower bound on minimum physically possible safe headway (and minimum net dissipation floor) for ANY causal braking controller respecting the adhesion ceiling $\mu(x) m g \cos\theta$, reaction/blending latency, and catenary voltage ceiling $V_{\max}$ — and certify the exact fraction of this physical throughput ceiling achieved by our Cert 3 controller!
3. **Zero-Shared-Code Independent Verifier (`verify_rail_certs.py`):**
   - ZERO imports from `rail_engine.py`. Independently recomputes and verifies EVERY physical differential inequality, quadratic catenary bus balance, spatial patch overlap, exact 3D uncertainty-box partition coverage (volume sum + zero gaps), universal headway obstruction, and SHA-256 digest!
4. **Hard Mutation & Sabotaged-Engine Suite (`mutation_tests.py`):**
   - At least `150` distinct mutations covering ALL 4 certs AND explicit sabotaged-engine / verifier-fault negative controls — verified in BOTH **pinned** AND **unpinned** (re-signed digest) modes with **100% kill rate**!
5. **Release Runner (`run_all.py`) + Hygiene + Docs:**
   - AST hygiene check banning bare `assert`, float/complex literals, `float`/`complex`/`round`, and inexact imports (`math`, `cmath`, `numpy`, `decimal`, `random`, `statistics`, `time`).
   - Three-mode parity check (`-I -B`, `-I -O -B`, `-I -B -W error`) + deterministic `SHA256SUMS` verification (`0` `__pycache__` left behind).
   - Write crisp `deliverable/FINDINGS.md` (`<= 35` lines with exact fractions & percentages) and reader-facing `deliverable/README.md` (ZERO internal IDs, ZERO `/home/` paths, ZERO em-dashes).
   - Keep full execution (`run_all.py`) fast (`15–60s`) so the complete Round 1 deliverable seals cleanly inside the 25-minute budget!
