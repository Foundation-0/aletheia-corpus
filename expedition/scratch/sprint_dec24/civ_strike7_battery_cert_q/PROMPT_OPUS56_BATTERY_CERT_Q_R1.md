# Civilization Strike 7 — BatteryCert-Q: Exact-Rational Grid-Scale BESS Thermal Runaway & Propagation Barrier Verifier

## Mission (Maximum Real-World Civilization Impact)
Grid-scale lithium-ion Battery Energy Storage Systems (BESS) are essential to 100%-renewable electrical grids (pairing directly with inverter-based grid stability), yet nonlinear Arrhenius thermal runaway and cell-to-cell fire propagation remain a primary physical safety barrier. Standard battery management thermal monitors rely on linearized thermal models or single-trajectory float simulations that miss the sharp Semenov / Frank-Kamenetskii saddle-node ignition threshold.

Build **`BatteryCert-Q`** in `./deliverable/` — a self-contained, zero-shared-code, exact-rational (`fractions.Fraction` ONLY) continuous-time certificate generator, independent verifier, and adversarial mutation suite for grid-scale BESS thermal runaway and passive fire-propagation barrier design.

## Core Certified Theorems to Prove & Verify (All Exact Rational!)
1. **Theorem 1 — Linear-Thermal Blindness Under Cooling Degradation / Abuse Pulse:**
   - Construct a physically grounded multi-reaction lithium-ion cell thermal ODE (e.g., SEI decomposition + anode/cathode Arrhenius exothermic self-heating `A_i * exp(-E_i / (R * T))` coupled to convective + radiative cooling `h * (T - T_amb)` and/or short-circuit heat pulse).
   - Prove with exact rational enclosures (strict rational Taylor/remainder brackets for `exp(-E / (R*T))`, ZERO `float` or `math.exp` in the checker!):
     - The linearized thermal model around nominal operating temperature predicts safe return strictly below the SEI onset threshold (e.g., `< 90°C` / `363 K`), calling the fault/pulse "safe".
     - The true nonlinear Arrhenius model crosses irreversible thermal runaway (`> 250°C` / `523 K`, with positive lower bound on `dT/dt` proving unstoppable escape) in finite certified time!
2. **Theorem 2 — Exact-Rational Safe Operating Basin & Critical Cooling-Outage Bracket (`t_outage*`):**
   - Certify a robust safe operating envelope over an interval box of ambient temperature `T_amb`, cooling coefficient `h`, and initial state / internal-short disturbance where `T(t)` stays strictly below SEI onset for ALL time `t >= 0` (exact Lyapunov/barrier invariant!).
   - Under a temporary cooling-system outage (or thermal abuse pulse) of duration `t_out`, bracket the **exact critical recovery time** `t_out*` to a tight rational interval `(t_safe, t_runaway]` (e.g., `<= 2–5%` width or `<= 5 s` bracket): prove recovery below `t_safe` and certified runaway above `t_runaway`.
3. **Theorem 3 — Multi-Cell Pack Propagation Barrier / Firewall Certification (4-Cell or 8-Cell Pack):**
   - Model a multi-cell BESS module (`N >= 4` thermally coupled cells) where Cell 1 undergoes full exothermic runaway.
   - **Baseline pack** (standard thin separator/gap thermal conductance `G_gap`): certify that Cell 2 crosses SEI onset and cascades into thermal runaway (propagation witness!).
   - **Redesigned passive thermal barrier** (aerogel / phase-change thermal firewall conductance `G_barrier < G_gap` + external cooling): certify for ALL time that Cell 2..N stay strictly below SEI onset (`< 85°C`) across the ENTIRE uncertainty box of Cell 1's peak heat release and ambient temperature — giving an exact rational guaranteed thermal-firewall margin!

## Hard Verification & Engineering Standards
1. **Zero-Shared-Code Independence:**
   - `battery_cert_engine.py` generates certificates in `deliverable/certificates/*.json`.
   - `check_battery_certificate.py` imports **NOTHING** from `battery_cert_engine.py` and uses ONLY Python stdlib exact arithmetic (`int`, `fractions.Fraction`, `json`, `hashlib`, `re`). **ZERO `float(...)`, ZERO `math.*`, ZERO bare `assert`s!**
   - Exact rational `exp(x)` enclosure inside `check_battery_certificate.py` verified via rigorous Taylor series + Lagrange/geometric remainder bounds in `Fraction` arithmetic (proven in `THEOREMS.md`).
2. **Hardened Statement-Bound Parser:**
   - Reject unquoted JSON floats (`1.5`), scientific notation (`1e-3`), `NaN`/`Infinity`, booleans (`true`/`false`), duplicate JSON keys at ANY nesting depth, Python-version-dependent `Fraction` strings (`"1_1/2"`, `"1/ 2"`), and exponent-DoS strings (`"1e999999999"`).
   - Verify mathematical soundness even when statement hashes are stripped/bypassed!
3. **Adversarial Mutation Suite (`mutation_tests.py`):**
   - At least `45` distinct mutations covering: tampered parameters, tampered claims (both with and without hash checks), step-enclosure violations, wrong `exp` bracket signs, parser bypasses (floats, duplicate keys, booleans, NaN, version-drift strings), barrier-conductance under-estimates, and swapped runaway/safe verdicts.
   - Target: **100% killed, 0 false accepts, 0 crashes**.
4. **R4 Parity, Manifest & Clean Writing:**
   - Run independent checker under all 3 modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` -> verify byte-identical JSON output + SHA-256.
   - Generate `deliverable/SHA256SUMS` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS`.
   - Write crisp, honest, plain-English `deliverable/README.md`, `deliverable/FINDINGS.md` (`<=38` lines), and `deliverable/THEOREMS.md` (explicitly noting illustrative thermal parameters, lumped-cell assumptions, and any Round 2 audit points!).
   - Zero `__pycache__`, zero `/home/` paths, zero em-dashes (`—`), zero internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `Wave-*`, `Round-*`), and pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0/0`).
   - Keep total verification CPU time under 30 seconds.
