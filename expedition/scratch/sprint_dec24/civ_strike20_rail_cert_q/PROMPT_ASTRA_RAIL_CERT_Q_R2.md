# Civilization Strike 20 — RailCert-Q (GPT-6.3-Astra Round 2 Adversarial Audit & Sealing)

You are performing an independent cross-family Round 2 adversarial audit, strengthening, and release sealing of **RailCert-Q** (Zero-Float Exact-Q Verifier for High-Speed DC Electric Rail Regenerative Braking: Low-Adhesion Patch Coupling, Substation Overvoltage Line-Trip Brake Gap, Adhesion-Aware Bounded Regen Control & Necessary Headway/Energy Floors).

## Workspace
- Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike20_rail_cert_q/deliverable/`
- Original R1 specification: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike20_rail_cert_q/PROMPT_OPUS56_RAIL_CERT_Q_R1.md`
- NOTE: `CUDA_VISIBLE_DEVICES=""` is set (CPU-only exact rational arithmetic via `fractions.Fraction` / `int`). Keep Python invocations clean (`python3 -I -B`, zero `__pycache__` left behind).

## Mandatory Adversarial Audit & Hardening Checklist
1. **Baseline Inspection & Execution:**
   - Remove any stale `__pycache__` in `deliverable/`.
   - Inspect `rail_engine.py`, `verify_rail_certs.py`, `mutation_tests.py`, `run_all.py`, and `certs/*.json`.
   - Run `python3 -I -B run_all.py` and verify deterministic regeneration, three-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`), AST hygiene, and `SHA256SUMS`. Record exact runtime and baseline behavior.
2. **Deep Traction-Physics, Circuit-Coupling & Anti-Circularity Audit:**
   - **Coupled DC Traction + Low-Adhesion Dynamics:** Verify the exact DC catenary/substation circuit equations (`V_bus = V_0 + R_f * I_regen`, overvoltage trip threshold, brake-blend/pneumatic transfer dead-time gap), wheel-rail adhesion cap on the 250 m low-adhesion patch, grade + Davis drag resistance, and lead-train clearance geometry.
   - **Independent Differential Formulation (`verify_rail_certs.py`):** Confirm `verify_rail_certs.py` does NOT import `rail_engine.py` and genuinely checks every safety, separation, trip, energy, headway, and optimality bound via an independent formulation (`v(x)` energy/space integration vs time-stepping) without circular trust in precomputed intermediates in `certs/*.json`. Fix ANY circularity or rounding slack!
   - **Cert 1–4 Soundness & Sharpness:**
     - Cert 1a (Constant-Deceleration Blindness vs Coupled Overvoltage Trip Collision) & Cert 1b (Unbounded Regen Over-Demand Trap vs Bounded Regen): verify both are exact physical consequences of the coupled equations, not hardcoded switches.
     - Cert 2 (Survival Threshold Cliffs): verify all 3 brackets (patch friction, initial gap, feeder resistance) have certified-fail vs certified-safe separation with relative width `<= 1/256`, and honestly distinguish smooth crossings from the discontinuous line-trip jump.
     - Cert 3 (128-Cell 4D Uncertainty Box): verify 100% gap-free exact partition volume & boundary coverage, zero trips, zero slide (`<= 9/10` adhesion), exact throughput gains against BOTH baselines, and exact net traction energy reduction.
     - Cert 4 (Necessary Headway & Energy Dissipation Floors): verify the headway ceiling (`25.70 s`–`29.73 s`) and kinetic energy dissipation lower bounds (without receptive neighbour vs coordinated) hold universally for ALL physically admissible controllers in the stated model, with zero hidden assumptions.
3. **Mutation & Sabotaged-Engine Audit (`mutation_tests.py`) + Release Runner (`run_all.py`):**
   - Verify every single mutation (`461`+ pinned AND unpinned, plus sabotaged engines and crippled verifiers) genuinely exercises independent verification logic and achieves 100% kill rate in BOTH pinned and unpinned modes. Add any missing adversarial mutations you uncover!
   - Confirm AST hygiene (zero bare `assert`, zero float/complex literals, zero `float`/`complex`/`round`, zero banned modules `math`, `cmath`, `numpy`, `decimal`, `random`, `statistics`, `time`), deterministic regeneration, three-mode Python parity, and fast CI runtime (`<= 45s`).
4. **Deliverable Documentation (`FINDINGS.md`, `README.md`, `AUDIT_ROUND2.md`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before editing or verifying prose.
   - Verify or polish `deliverable/FINDINGS.md` (`<= 35` lines) and `deliverable/README.md` (clean reader-facing docs + honest model scope boundaries).
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` exits `0` (`0/0` PASS!) on `README.md` and `FINDINGS.md`, with ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Strike`, `Round`, `Wave`), ZERO `/home/` paths, ZERO em-dashes (`—`).
   - Seal `deliverable/SHA256SUMS` covering EVERY deliverable file (clean any `__pycache__` first!) and verify `sha256sum -c SHA256SUMS` passes 100%.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike20_rail_cert_q/AUDIT_ROUND2.md` with exact audit table and final line `VERDICT: PASS` or `VERDICT: FAIL`.
