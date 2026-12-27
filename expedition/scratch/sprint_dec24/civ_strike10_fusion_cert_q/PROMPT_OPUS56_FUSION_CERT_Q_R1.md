# Civilization Strike 10 — FusionCert-Q: Exact-Rational Tokamak Vertical Displacement Event (VDE) & PF-Coil Voltage-Saturated Stabilization Verifier

## Mission (Maximum Civilization Impact — Clean Fusion Energy Safety & Control)
Elongated tokamak plasmas (ITER, SPARC, DEMO) maximize fusion triple product $n T \tau_E$ at the cost of an open-loop **vertical instability** ($\dot z \approx \gamma z$ coupled to resistive vacuum-vessel eddy currents and Poloidal Field [PF] coil power supplies). Because PF-coil power supplies have a **hard voltage ceiling** $|u| \le u_{\max}$, vertical stabilization is fundamentally **nonlinear**: beyond a sharp separatrix (the null-controllable boundary), any control law saturates and the plasma hits the first wall in a damaging Vertical Displacement Event (VDE).

Build **`FusionCert-Q`** in `./deliverable/` — a self-contained, zero-shared-code, **100% exact-rational (`fractions.Fraction` ONLY, ZERO `float`, ZERO `math.*`)** continuous-time certificate generator, independent verifier, and adversarial mutation suite proving:

## Core Certified Theorems (All Exact Rational!)
1. **Theorem 1 — Linear-Control Blindness Under PF-Coil Voltage Saturation (VDE Disruption Witness):**
   - Model an elongated tokamak vertical displacement + resistive-wall eddy-current + PF-coil actuator system (2-state rigid plasma + vessel eddy current, or 3-state plasma + vessel + coil current with realistic unstable growth rate $\gamma$, resistive-wall time constant $\tau_w$, and hard coil voltage limit $|u| \le u_{\max}$).
   - Compare a standard **linear LQR/PD controller** (which is globally exponentially stable when unconstrained!) against its **actual voltage-saturated closed-loop dynamics** (`sat(u_LQR, u_max)`):
     - Certify that from a specific ELM/disturbance initial state $(z_0, \dots)$, the unconstrained linear model predicts smooth decay staying strictly inside `< 50%` of the vessel wall clearance $z_{\text{wall}}$,
     - While the exact saturated closed-loop dynamics cross the separatrix and hit the first wall (`|z| >= z_wall`) in finite certified time!
2. **Theorem 2 — Exact-Rational Certified Recovery Basin & Sharp VDE Separability Bracket:**
   - Certify an exact rational positively invariant recovery basin (Lyapunov ellipsoid / polyhedral barrier) for the saturated closed-loop system across a **parameter-uncertainty box** (plasma growth rate $\gamma \in [\gamma_{\min}, \gamma_{\max}]$, wall time constant $\tau_w \in [\tau_{\min}, \tau_{\max}]$, bounded persistent vertical disturbance $|d(t)| \le d_{\max}$).
   - Bracket the **exact critical vertical displacement / ELM impulse** $z_{\text{crit}}^*$ of the baseline saturated LQR controller to a tight rational interval `(z_safe, z_vde]` (width `<= 1–2%`!).
3. **Theorem 3 — Hardware-Identical Nonlinear Anti-Windup / Saturated Recovery Upgrade (`+40%+` Certified Basin Gain at IDENTICAL `u_max`!):**
   - Redesign the feedback law using **exact same hardware PF-coil voltage ceiling `u_max`** (e.g., high-gain saturated / switching-curve / unstable-mode projection / anti-windup nonlinear controller that immediately applies full restorative voltage along the unstable eigenmode instead of wasting voltage budget on stable modes!).
   - Prove with exact rational certificates:
     - **Identical local/small-signal footprint** or explicit comparison at identical `u_max`,
     - **Guaranteed certified VDE recovery margin expansion** (e.g., `z_safe_new / z_vde_base >= 1.40` or higher — quantify the exact rational guaranteed percentage gain over the baseline's certified escape threshold!) across the ENTIRE uncertainty box,
     - Certified survival of the EXACT ELM disturbance that drove the baseline saturated LQR into a first-wall VDE!

## Hard Verification & Engineering Standards
1. **Zero-Shared-Code, Zero-Float Independence:**
   - `fusion_cert_engine.py` generates certificates in `deliverable/certificates/*.json`.
   - `check_fusion_certificate.py` imports **NOTHING** from `fusion_cert_engine.py`, uses ONLY Python stdlib exact arithmetic (`int`, `fractions.Fraction`, `json`, `hashlib`, `re`). **ZERO `float(...)`, ZERO `math.*`, ZERO float literals, ZERO bare `assert`s** in BOTH engine AND checker!
2. **Hardened Statement-Bound Parser & Unpinned Mathematical Soundness:**
   - Reject unquoted JSON floats, exponents, `NaN`/`Infinity`, booleans, `null`, negative integer zero, duplicate JSON keys at any nesting depth (including escaped duplicates), Python-version-drift `Fraction` strings (`"1_1/2"`, `"1/ 2"`), oversized digits/exponents, and excessive nesting.
   - Verify EVERY mathematical & structural check STILL rejects tampered statements EVEN WITH digest pins disabled!
3. **Adversarial Mutation Suite (`mutation_tests.py`):**
   - `>= 60` distinct mutations (tested both pinned AND unpinned) covering: tampered parameters, tampered claims, Lyapunov/barrier violations, saturation-limit tampering (`u_max` inflation), escape-tube falsification, parser bypasses -> **100% killed, 0 false accepts, 0 crashes**.
4. **Mode Parity, Manifest & Clean Prose:**
   - Independent checker byte-identical across all 3 Python interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`), SHA-256 recorded.
   - Generate and verify `deliverable/SHA256SUMS` (`sha256sum -c`, excluding `SHA256SUMS` itself; `0` `__pycache__`).
   - Write crisp, honest, plain-English `deliverable/README.md`, `deliverable/FINDINGS.md` (`<=38` lines), and `deliverable/THEOREMS.md` (explicitly noting rigid-body plasma / reduced-order eddy-current caveats and Round 2 audit notes!).
   - Zero `/home/` paths, zero em-dashes (`—`), zero internal IDs (`R4`, `Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave-*`, `Round-*`), and pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0/0` PASS) and same on `deliverable/FINDINGS.md`.
   - Keep total verification CPU time under 30 seconds.
