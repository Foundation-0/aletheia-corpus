# Civilization Strike 15 — ColdChainCert-Q (Opus 5.6 Round 1)
# Zero-Float Exact-Q Verifier for Off-Grid Solar-PCM Vaccine Cold-Chain Refrigerators:
# Nonlinear Stefan Phase-Change Holdover, Radiative Freeze-Excursion Blindness & Certified Multi-Day Autonomy

You are designing and verifying **ColdChainCert-Q**, an end-to-end exact-rational (`fractions.Fraction`, ZERO IEEE-754 floats in any solver, certificate, bound, or verifier) safety and thermal-autonomy verifier for off-grid Solar-Direct-Drive (SDD) Phase-Change-Material (PCM) vaccine cold-chain refrigerators operating under the strict WHO PQS `2°C` to `8°C` double-sided safety envelope.

## Why This Matters for Civilization
Over 25%–50% of vaccine wastage globally in rural and off-grid clinics stems from cold-chain excursions — and **accidental freezing (`< 2°C`)** destroys aluminum-adjuvanted vaccines (DTP, HepB, IPV, HPV) just as permanently as overheating (`> 8°C`). Off-grid SDD clinics rely on a water/ice bank (`0°C`) or organic paraffin PCM bank (`~4°C–5°C`) separated from the vaccine payload by a thermal buffer wall and driven by intermittent solar PV compressor cycles.
Standard textbook steady-state UA-value / lumped-capacity holdover calculations fail in TWO dangerous, opposite directions:
1. **Lumped-Average Freeze/Heat Blindness:** Averaging cabinet temperature or ignoring the nonlinear two-phase Stefan enthalpy plateau ($H(T)$ discontinuous jump at phase-change temperature $T_m$, with separate solid/mushy/liquid thermal conductivities $k_s \ne k_l$) plus overnight ambient drop (`T_amb` swinging from `43°C` afternoon peak to `5°C` desert night) and door-opening latent/sensible heat pulses misses **both** (a) **cold-wall subcooling freeze excursions (`T_vac < 2°C`)** when a `0°C` ice bank couples too tightly after an aggressive sunny-day freeze charge and cold desert night, AND (b) **sudden melt-exhaustion cliff (`T_vac > 8°C`)** once PCM liquid fraction $f_L$ hits `1` during a multi-day monsoon cloud blackout!
2. **Oversized Battery/PV Penalty vs Certified Hybrid Buffer Architecture:** Clinics either spend 2×–3× on lead-acid/LiFePO4 battery packs (which fail in 43°C heat) or suffer uncertified vaccine spoilage during 3–5 day cloud events.

## Exact Mathematical & Engineering Specification (ALL EXACT `Fraction` / `int`, ZERO FLOATS!)
Work inside `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike15_coldchain_cert_q/deliverable/`.
1. **Exact Rational Coupled Multi-Node Nonlinear Enthalpy-PCM Thermal Network (`coldchain_engine.py`):**
   - Model a physically faithful 3-node (or 4-node) coupled thermal system in continuous time (certified via exact rational interval / monotone enclosure over time steps with proved truncation-error enclosure — zero Euler-cheat or float integration!):
     - Node 1: **Evaporator / Ice or PCM Bank** with exact piecewise-linear-in-enthalpy nonlinear phase-change map $T_p(H_p)$: solid ($H_p < 0$), isothermal mushy phase plateau ($0 \le H_p \le L_{\text{pcm}} m_{\text{pcm}}$, $T_p = T_m$), liquid ($H_p > L_{\text{pcm}} m_{\text{pcm}}$), plus phase-dependent thermal conductance $G_{pv}(f_L)$ (solid ice conducts ~`4x` faster than liquid water!).
     - Node 2: **Thermal Buffer / Guard Wall** (separating PCM bank from vaccine chamber).
     - Node 3: **Vaccine Payload Chamber** ($C_v$, temperature $T_v(t)$), subject to ambient heat leak $G_{\text{amb}}(T_{\text{amb}}(t) - T_v)$, diurnal solar-driven compressor cooling $Q_{\text{comp}}(t)$ (zero during night & cloud blackout), and scheduled clinic door-opening heat pulses $Q_{\text{door}}(t)$.
   - Strict double-sided safety invariants at ALL times $t \in [0, T_{\text{horizon}}]$:
     - **Anti-freeze:** $T_v(t) \ge 2^\circ\text{C}$ (exact rational `Fraction(2, 1)`),
     - **Anti-heat:** $T_v(t) \le 8^\circ\text{C}$ (exact rational `Fraction(8, 1)`),
     - **Non-depletion / Cyclic Recovery:** PCM liquid fraction stays bounded or recovers within the diurnal solar cycle without runaway drift.
2. **Prove FOUR Concrete Quantitative Discoveries with Certified Rational Witness Boxes (`certs/*.json`):**
   - **Certificate 1 (Steady-State / Lumped-Average Blindness to Dual-Failure — Freeze AND Melt Runaway):**
     - Part 1A (Ice-Bank Freeze Blindness): Construct a realistic `0°C` ice-bank SDD fridge whose steady-state daily-average temperature sits safely inside `[3.5°C, 6.5°C]`, yet exact continuous-time coupled enclosure proves an overnight cold-ambient + solid-ice high-conductance freeze excursion (`T_v < 2°C`) destroying freeze-sensitive vaccines!
     - Part 1B (Melt-Exhaustion Blindness): Construct a realistic 4-day cloud blackout where average-UA holdover math predicts `T_v <= 7.5°C`, yet nonlinear liquid-phase conductivity shift + door-opening pulses exhaust the PCM latent heat (`f_L = 1`) and drive `T_v > 8°C`!
   - **Certificate 2 (Sharp Multi-Day Cloud Holdover / Ambient Cliff):**
     - Prove an exact sharp survival cliff (relative parameter bracket width `<= 1/100`, ideally `<= 1/256`, on e.g. PCM mass, buffer conductance, or blackout duration / ambient peak) separating a certified SAFE schedule (`2°C <= T_v(t) <= 8°C` strictly) from a certified UNSAFE excursion (`T_v > 8°C` or `T_v < 2°C`).
   - **Certificate 3 (Certified Passive Dual-Stage PCM / Guarded-Buffer Architecture — Massive Certified Autonomy Gain at Zero Extra Battery!):**
     - Across a full 3D uncertainty box (e.g. ambient swing `±3°C`, insulation degradation `+15%` UA aging, door-opening heat load `±20%`, subdivided into exact rational cells), compare a standard single-stage `0°C` ice-bank SDD baseline against a certified **phase-tuned (`T_m = 4.5°C` or `5°C`) PCM + thermally-guarded buffer (or dual-PCM freeze-guard + cold-reserve) passive architecture** of the SAME external footprint/mass, proving a **rigorously certified exact-$\mathbb{Q}$ increase in zero-sun cloud-blackout holdover autonomy (e.g. `>= +40%` to `+100%` longer certified autonomy) with ZERO freeze excursions (`T_v >= 2°C`) and ZERO heat excursions (`T_v <= 8°C`) across EVERY cell in the uncertainty box!**
   - **Certificate 4 (Tight Necessary Thermodynamic Holdover Obstruction):**
     - Prove a sharp exact-$\mathbb{Q}$ upper bound on maximum achievable zero-sun holdover time for ANY passive cold-chain fridge of fixed total latent+sensible enthalpy budget $E_{\max}$ under worst-case ambient load & door pulses (First-Law energy conservation + Carnot/Fourier lower bound on minimum heat ingress), and show the exact rational efficiency ratio achieved by our certified design against that physical ceiling!
3. **Zero-Shared-Code Independent Verifier (`verify_coldchain_certs.py`):**
   - Independently verifies every certificate in `certs/*.json` using ONLY `fractions.Fraction` / `int` (ZERO imports from `coldchain_engine.py`), re-checking every interval enclosure step, every Stefan enthalpy-temperature phase relation, every uncertainty cell, every bound, and every SHA-256 digest!
4. **Hard Mutation & Negative-Control Suite (`mutation_tests.py`):**
   - At least `150` distinct pinned AND unpinned mutations (e.g. flipping freeze/heat guards, ignoring solid-vs-liquid conductivity jump, omitting door pulses, loosening truncation error, tampering PCM latent heat, shrinking uncertainty box, dropping a cell, tampering digests) — EVERY mutation MUST be KILLED (`100%` kill rate)!
5. **Strict Hygiene & Parity:**
   - Zero `float`, zero `assert` statements (`if not ...: raise ...` only!).
   - Verify 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on ALL scripts.
   - Generate `deliverable/SHA256SUMS` covering all deliverable files.
   - Write `deliverable/FINDINGS.md` (`<= 40` lines, exact rational numbers & percentages, zero em-dashes U+2014, zero `/home/` paths, zero internal IDs) and verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/FINDINGS.md --dupes --strict` passes `0/0`.

Go straight to rigorous design, implementation, and exact verification.
