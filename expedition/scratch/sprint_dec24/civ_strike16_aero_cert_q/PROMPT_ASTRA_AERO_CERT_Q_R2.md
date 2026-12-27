# Civilization Strike 16 — AeroCert-Q (GPT-6.3-Astra Round 2 Adversarial Audit & Sealing)

You are performing an independent cross-family Round 2 adversarial audit, strengthening, and release sealing of **AeroCert-Q** (Exact-Q Verifier for Autonomous Medical/Cargo eVTOL Multi-Rotor Emergency Flight: Coupled Motor-Out + Battery Voltage-Sag Saturation Blindness, Vortex-Ring-State Trap & Certified Yaw-Relaxed Escape Envelope).

## Workspace
- Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike16_aero_cert_q/deliverable/`
- Original R1 specification: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike16_aero_cert_q/PROMPT_OPUS56_AERO_CERT_Q_R1.md`
- NOTE: `CUDA_VISIBLE_DEVICES=""` is set (CPU-only exact rational arithmetic via `fractions.Fraction` / `int`). Keep Python invocations clean (`python3 -I -B`, zero `__pycache__` left behind).

## Mandatory Adversarial Audit & Hardening Checklist
1. **Immediate Baseline Inspection & Execution:**
   - Remove any stale `__pycache__` in `deliverable/`.
   - Inspect `aero_engine.py`, `verify_aero_certs.py`, `mutation_tests.py`, `run_all.py`, and `certs/*.json`.
   - Run `python3 -I -B run_all.py` (and individual scripts) to record exact baseline behavior, runtime, and any failures or unfinished gaps from Round 1.
2. **Deep Physics, Mathematics & Anti-Circularity Audit:**
   - **Coupled Multi-Rotor Aerodynamics & Voltage Sag:** Verify that rotor allocation matrices (6-rotor healthy, 4-rotor yaw-locked motor-out, 5-rotor yaw-relaxed motor-out) strictly enforce roll/pitch torque balance, thrust ceiling $T_i \le k_T V_{\text{bus}}^2$, exact coupled quadratic bus equation $V_{\text{bus}} = V_{\text{oc}}(\text{SoC}) - I R_{\text{int}}$ with $P_{\text{elec}} = V_{\text{bus}} I = \sum_i P_{\text{rotor}}(T_i)/\eta_{\text{esc}}$, and exact discriminant collapse checks.
   - **Continuous-Time Enclosure Soundness:** Check EVERY differential inequality, time-step truncation/monotone enclosure, rational square-root bracket ($a^2 \le x \le b^2$), translational-lift induced-velocity formula, VRS forbidden cone exclusion (both vertical descent rate and horizontal airspeed escape), and ground-contact touchdown velocity/SoC check. Is there ANY point where an interval bracket rounds in the unsafe direction (e.g., underestimating power/current/voltage-drop or overestimating thrust ceiling/SoC)? Fix immediately if found!
   - **Zero-Shared-Code Independent Verifier (`verify_aero_certs.py`):** Confirm `verify_aero_certs.py` does NOT import `aero_engine.py` and does NOT trust precomputed intermediate quantities in `certs/*.json` without independently recomputing/checking them from raw parameters and cell corners/enclosures! If any circular trust exists, eliminate it and verify from first principles!
   - **Obstruction Sharpness (Cert 4):** Check that the necessary physical obstruction (maximum-power-transfer theorem $P_{\max} = V_{\text{oc}}^2/(4 R_{\text{int}})$ coupled to minimum induced/parasitic power floor for any pitch/roll-trimmed motor-out descent) is genuinely sound (holds for ALL admissible controllers, not just one fixed trajectory!) AND tightly quantified against Cert 3's certified yaw-relaxed controller!
   - **Cert 2 Survival Cliff & Cert 3 Full Uncertainty Box:** Verify Cert 2's sharp cliff relative width (`<= 1/100`, ideally `<= 1/256`) separates a genuine certified-safe witness from a genuine certified-collapse/crash witness, and verify Cert 3 covers EVERY cell of the 3D uncertainty box without gaps, overlaps-hiding-holes, or skipped corners, strictly proving the baseline fails / cannot certify while the yaw-relaxed + forward-translational-lift controller succeeds everywhere!
3. **Adversarial Mutation & Sabotaged-Engine Hardening:**
   - Verify `mutation_tests.py` tests BOTH **pinned** (digest-verified) AND **unpinned** (structural/recomputed physics checks with re-signed digests!) modes so an attacker cannot bypass the verifier by forging hashes.
   - Ensure `>= 150` distinct mutations PLUS explicit **sabotaged-engine / verifier-fault negative controls** (e.g., removing voltage sag, weakening VRS guard, allowing 5-rotor torque under yaw-lock, loosening square-root rounding direction, dropping an uncertainty-box cell, cheating obstruction proof) achieve **100% kill rate** in both pinned and unpinned modes!
4. **Hygiene, Three-Mode Parity & Deterministic Sealing:**
   - Zero bare `assert`s, zero float literals (`1.0`, `1e-3`, etc.), zero `float`/`complex`/`round` calls, zero banned imports (`math`, `cmath`, `numpy`, `decimal`, `random`, `statistics`, `time`).
   - Run full deterministic regeneration + verification across ALL three Python parity modes:
     - `python3 -I -B run_all.py`
     - `python3 -I -O -B run_all.py`
     - `python3 -I -B -W error run_all.py`
   - Ensure `SHA256SUMS` covers EVERY deliverable script, certificate JSON, `README.md`, and `FINDINGS.md`, and passes `sha256sum -c SHA256SUMS` cleanly! Ensure ZERO `__pycache__` directories or `.pyc` files remain!
5. **Deliverable Documentation (`FINDINGS.md`, `README.md`, `AUDIT_ROUND2.md`):**
   - Write `deliverable/FINDINGS.md` (`<= 35` lines): exact rational verdicts for Certs 1–4, exact percentages/fractions, total checks & mutation kills (pinned + unpinned), 3-mode parity status, and `SHA256SUMS` count.
   - Write `deliverable/README.md`: crisp, technical, reader-facing README explaining the physical problem, the 4 certified discoveries, how to reproduce everything in 3 commands (`python3 -I -B run_all.py`, `sha256sum -c SHA256SUMS`), and honest scope boundaries (model assumptions). Use ZERO internal IDs (no `Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Strike`, `Round`, `Wave`), ZERO `/home/` paths, and ZERO em-dashes (`—`).
   - Write `AUDIT_ROUND2.md` (in `civ_strike16_aero_cert_q/AUDIT_ROUND2.md`, outside `deliverable/`): concise independent audit ledger listing every check performed, every issue found & fixed (or confirmed sound), exact metrics, and an unambiguous final line: `VERDICT: PASS` (only if 100% of checks pass with zero open defects) or `VERDICT: FAIL`.
