# Civilization Strike 5 (Round 1): DoseCert-Q — Exact-Rational Nonlinear PK/PD & Narrow-Therapeutic-Index Dosing Safety Certification

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike5_dose_cert_q`.
CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). Pure Python 3 stdlib ONLY (`fractions.Fraction`, `math`, `json`, `hashlib`, etc.; ZERO third-party packages; ZERO bare `assert`s — use explicit `if ...: raise ValueError(...)`).

## Civilization Problem & Scientific Motivation
Narrow-therapeutic-index (NTI) drugs (phenytoin with saturable Michaelis-Menten elimination, vancomycin with renal-clearance uncertainty & nephrotoxicity ceiling, aminoglycosides, lithium, warfarin/anticoagulation, insulin-glucose minimal model) cause massive preventable clinical morbidity and mortality every year because standard bedside dosing calculators rely on:
1. Point-estimate linear clearance approximations that silently ignore **saturable Michaelis-Menten elimination** ($-V_{\max} C / (K_m + C)$) and multi-compartment tissue redistribution,
2. Uncertified floating-point ODE trajectories evaluated only at nominal parameters, missing worst-case corners of **patient-parameter uncertainty boxes** (renal clearance $Cl \in [Cl_{\min}, Cl_{\max}]$, volume of distribution $V_d \in [V_{\min}, V_{\max}]$, metabolic $V_{\max}$ polymorphism, and real-world dosing-time jitter $\Delta t \in [-\delta, +\delta]$), and
3. Presentation-level UI checkmarks with no machine-checkable mathematical derivation bound to the patient's physiological parameter box and dosing schedule.

## Your Deliverable (`deliverable/`)
Build **`DoseCert-Q`**, a self-contained, exact-rational validated flow-tube & barrier-certificate engine for nonlinear clinical PK/PD safety certification, cleanly architected for independent zero-shared-code verification and Round 2 adversarial audit:

### 1. Exact-Rational Validated PK/PD Flow-Tube & Invariant Engine (`deliverable/dose_cert_engine.py`)
Use outward-rounded integer dyadic-ball and/or exact `Fraction` affine/Picard-Lindelof interval arithmetic (zero trust in floating-point outputs; floats may ONLY propose candidate schedules or step sizes, NEVER certify!):
- **Model 1 — Phenytoin Saturable Michaelis-Menten Elimination (`phenytoin_mm`):**
  $$\frac{dC}{dt} = \frac{R_{\text{inf}}(t)}{V_d} - \frac{V_{\max}\, C}{K_m + C}, \quad C(t_k^+) = C(t_k^-) + \frac{D_k}{V_d}$$
  with bounded patient-parameter uncertainty box $(V_{\max}, K_m, V_d) \in [\underline{V}_{\max}, \overline{V}_{\max}] \times [\underline{K}_m, \overline{K}_m] \times [\underline{V}_d, \overline{V}_d]$ and therapeutic window $[C_{\text{eff}}, C_{\text{tox}}] = [10, 20]\ \text{mg/L}$ (standard clinical phenytoin therapeutic window!).
  - **Linear-PK Blindness Counterexample (CRITICAL!):** Construct an explicit, clinically realistic phenytoin dose-escalation case (e.g., increasing maintenance dose from $300\ \text{mg/day}$ to $400\ \text{mg/day}$ — the classic clinical phenytoin toxicity trap!) where a standard **linear-clearance proportional scaling calculator** predicts a SAFE steady-state concentration ($< 20\ \text{mg/L}$), YET exact nonlinear rational flow-tube certification PROVES **unavoidable toxic runaway exceeding $C_{\text{tox}} = 20\ \text{mg/L}$** (and quantify exact certified time-to-toxicity bracket)!
  - **Certified Safe Saturation-Aware Regimen:** Synthesize and certify a safe multi-dose schedule + exact invariant steady-state trapping interval $[C_{\text{lo}}, C_{\text{hi}}] \subset [10, 20]\ \text{mg/L}$ holding across ALL parameter corners AND bounded dosing-time jitter (e.g. $\pm 1\ \text{h}$ late/early dose)!
- **Model 2 — Vancomycin Two-Compartment Renal-Uncertainty Model (`vancomycin_2comp`):**
  $$\frac{dC_1}{dt} = -(k_{10} + k_{12}) C_1 + k_{21} C_2 + \frac{R_{\text{inf}}(t)}{V_1}, \qquad \frac{dC_2}{dt} = k_{12} C_1 - k_{21} C_2$$
  with bounded renal clearance uncertainty $k_{10} \in [\underline{k}_{10}, \overline{k}_{10}]$, certifying exact rational upper and lower enclosures on both **24-hour area under the curve** $\text{AUC}_{24} \in [\underline{\text{AUC}}, \overline{\text{AUC}}]$ (targeting the modern clinical guideline $\text{AUC}_{24}/\text{MIC} \in [400, 600]\ \text{mg}\cdot\text{h/L}$ to guarantee efficacy while preventing nephrotoxicity!) AND peak/trough envelopes — plus an explicit **point-estimate failure witness** where nominal renal clearance appears safe ($\text{AUC}_{24} < 600$) while a lower-box renal patient exceeds the nephrotoxicity ceiling!
- **Model 3 — Nonlinear Drug-Drug CYP450 Competitive Inhibition (`cyp_ddi_2drug`):**
  Two coupled drugs sharing saturable hepatic metabolism ($1 + C_1/K_{m1} + C_2/K_{m2}$ in the denominator): certify BOTH safe co-administration under reduced dosing AND an exact **unavoidable toxicity witness** when a standard single-drug dose is co-administered with an inhibitor!
- **Model 4 — Bergman-Style Nonlinear Glucose-Insulin Hypoglycemia Barrier (`glucose_insulin_barrier`):**
  Nonlinear glucose-insulin coupled dynamics with exogenous meal/bolus perturbation uncertainty, certifying a **strict hypoglycemia safety barrier** ($G(t) \ge G_{\min} = 70\ \text{mg/dL}$ across the entire post-bolus horizon) AND an exact **bolus-overdose hypoglycemia escape witness**!

### 2. Zero-Shared-Code Independent Verifier (`deliverable/check_dose_certificate.py`)
- MUST import **NOTHING** from `dose_cert_engine.py`!
- Uses completely independent exact `fractions.Fraction` outward-rounded interval arithmetic + Picard-Lindelof inclusion verification ($X_k + [0, h] \cdot f(B_k) \subseteq B_k$) + exact rational quadrature bounds for $\text{AUC}_{24}$ + periodic trapping / barrier-escape verification!
- Strict JSON rational decoder rejecting floats, NaN/Inf, booleans, and duplicate keys (`parse_float`, `parse_constant`, `object_pairs_hook`), and cryptographic statement binding (`statement_sha256` pinning drug model, patient parameter box, dosing schedule, safety bounds, and units!).
- Explicit fail-closed return codes: `ACCEPT`, `MATH_REJECT`, `SCHEMA_REJECT`, `BINDING_MISMATCH`, `EXEC_ERROR`.

### 3. Adversarial Mutation Suite + 3x R4 Mode Parity (`deliverable/mutation_tests.py`)
- At least **16** distinct clinical/mathematical adversarial mutations (widened/shrunk renal box, understated $C_{\text{tox}}$ breach, fake steady-state trapping interval, forged Picard box, dropped infusion impulse, tampered $\text{AUC}_{24}$ quadrature bound, omitted dosing jitter, swapped statement hash, float-injected JSON token, flipped toxicity witness, etc.).
- Verify: `100%` of valid certificates `ACCEPT`, `100%` of mutated certificates reject with expected mathematical/schema/binding code (`0` false accepts, `0` crashes counted as rejections!).
- Verify **byte-identical** JSON summary output across all 3 R4 modes:
  - `python3 -I -B deliverable/check_dose_certificate.py --all --json`
  - `python3 -I -O -B deliverable/check_dose_certificate.py --all --json`
  - `python3 -I -B -W error deliverable/check_dose_certificate.py --all --json`

### 4. Documentation, Safety Scope Disclaimer & Seal
- Write `deliverable/THEOREMS.md` (exact ODE models, rational enclosure theorems, Michaelis-Menten concavity/monotonicity lemmas, AUC quadrature bounds, exact scope & clinical disclaimer — mathematical verification framework, NOT medical advice or an FDA-cleared clinical device!), `deliverable/README.md` (clean public prose, ZERO em dashes U+2014, ZERO `/home/` paths, ZERO internal IDs), and seal `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` clean, `0` `__pycache__`).
- Write `deliverable/FINDINGS.md` (`<=38` lines) summarizing every certified safe/unsafe clinical case, exact linear-PK blindness counterexample numbers, exact $\text{AUC}_{24}$ bounds, independent checker verdict, mutation kill score (`K/K`), 3x R4 SHA-256, and `SHA256SUMS` count.

Keep runtime fast (<30s total CPU for certificate generation + verification + mutations) so you finish cleanly well within the 1200s budget! Execute and verify every command on disk before exiting.
