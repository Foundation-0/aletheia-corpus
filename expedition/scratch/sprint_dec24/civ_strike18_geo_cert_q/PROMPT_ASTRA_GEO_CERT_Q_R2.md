# Civilization Strike 18 — GeoCert-Q (GPT-6.3-Astra Round 2 Adversarial Audit & Sealing)

You are performing an independent cross-family Round 2 adversarial audit, strengthening, mutation-suite construction, and release sealing of **GeoCert-Q** (Zero-Float Exact-Q Verifier for Enhanced Geothermal Systems: Coupled Pore-Pressure + Thermoelastic Fault-Slip Blindness, Seismic Cliff & Certified Clean Baseload Power Extraction).

## Workspace
- Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike18_geo_cert_q/deliverable/`
- Original R1 specification: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike18_geo_cert_q/PROMPT_OPUS56_GEO_CERT_Q_R1.md`
- NOTE: `CUDA_VISIBLE_DEVICES=""` is set (CPU-only exact rational arithmetic via `fractions.Fraction` / `int`). Keep Python invocations clean (`python3 -I -B`, zero `__pycache__` left behind).

## Mandatory Adversarial Audit & Hardening Checklist
1. **Baseline Inspection & Execution:**
   - Remove any stale `__pycache__` in `deliverable/`.
   - Inspect `geo_engine.py`, `verify_geo_certs.py`, `dual_hints.json`, and `certs/cert{1,2,3,4}.json`.
   - Run `python3 -I -B verify_geo_certs.py` (and check whether `geo_engine.py` regenerates `certs/*.json` deterministically!) to record exact baseline behavior, runtime, and any defects or missing pieces from Round 1.
2. **Deep Poro-Thermo-Elastic Physics, Mathematics & Anti-Circularity Audit:**
   - **Coupled Dynamics & Viscosity Feedback:** Verify hydraulic pore-pressure balance ($p_{\text{inj}}, p_{\text{res}}, p_{\text{fault}}, p_{\text{prod}}$), temperature-dependent monotone viscosity $\eta(T)$, advective + conductive thermal rock drawdown ($T_{\text{frac}}, T_{\text{rock}}, T_{\text{prod}}$), and coupled Mohr-Coulomb Coulomb Failure Stress ($\text{CFS}(t)$) including thermoelastic normal-stress unloading $\Delta\sigma_{\text{th}} = \kappa_{\text{th}} \Delta T_{\text{rock}}$ and shear perturbation.
   - **Continuous-Time Enclosure Soundness:** Check EVERY differential inequality, time-step monotone/interval enclosure, viscosity ratio bound, pumping-power subtraction, thermal breakthrough check ($T_{\text{prod}} \ge T_{\text{cut}}$), hydro-fracture ceiling ($p_{\text{inj}} \le p_{\text{frac,max}}$), and fault-slip bound ($\text{CFS}(t) \le 0$). Ensure ZERO unsafe rounding directions anywhere!
   - **Zero-Shared-Code Independent Verifier (`verify_geo_certs.py`):** Confirm `verify_geo_certs.py` does NOT import `geo_engine.py` and does NOT trust precomputed intermediate numbers/hints (`dual_hints.json` or certificate summaries) without independently verifying EVERY inequality and dual/primal feasibility condition from raw parameters! Eliminate ANY circular trust!
   - **Cert 2 Sharpness, Cert 3 Full Box Coverage & Cert 4 Necessary Obstruction:**
     - Confirm Cert 2 cliff relative width is `<= 1/128` (ideally `<= 1/256`) separating certified safe operation from certified fault-slip / fracture / thermal-breakthrough failure.
     - Confirm Cert 3 partitions 100% of the 3D/multi-D uncertainty box cleanly (exact cell volume sum + boundary coverage, zero gaps!) and rigorously proves net deliverable clean power / multi-year energy gain over the baseline across EVERY cell with zero safety violations!
     - Confirm Cert 4's necessary extraction ceiling / seismic obstruction holds universally over ALL admissible injection schedules (not just one fixed policy!) and cleanly quantifies Cert 3's attainment fraction of the physical ceiling!
3. **Hard Mutation & Sabotaged-Engine Suite (`mutation_tests.py`) + Release Runner (`run_all.py`):**
   - Build (or harden if already started) `mutation_tests.py` with `>= 180` distinct mutations covering ALL 4 certs PLUS explicit **sabotaged-engine / verifier-fault negative controls** (e.g., removing thermoelastic unloading $\Delta\sigma_{\text{th}}$, freezing viscosity $\eta(T)$, weakening Mohr-Coulomb friction/cohesion, dropping a box cell, cheating the obstruction dual, tampering digests) — verified in BOTH **pinned** AND **unpinned** (re-signed digest) modes with **100% kill rate**!
   - Build `run_all.py` enforcing AST hygiene (zero bare `assert`, zero float/complex literals, zero `float`/`complex`/`round`, zero banned modules `math`, `cmath`, `numpy`, `decimal`, `random`, `statistics`, `time`), deterministic regeneration, three-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and `SHA256SUMS` validation! Keep CI-facing verification fast (`<= 45s`).
4. **Deliverable Documentation (`FINDINGS.md`, `METHODS.md`, `README.md`, `AUDIT_ROUND2.md`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing prose.
   - Write `deliverable/FINDINGS.md` (`<= 35` lines: exact rational results for Certs 1–4, percentages, check counts, mutation kill counts pinned & unpinned, 3-mode parity, `SHA256SUMS` count) and `deliverable/README.md` (clean reader-facing docs + honest scope boundaries).
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md` and `FINDINGS.md` (`0/0` PASS!), ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Strike`, `Round`, `Wave`), ZERO `/home/` paths, ZERO em-dashes (`—`).
   - Seal `deliverable/SHA256SUMS` covering EVERY deliverable file (clean any `__pycache__` first!) and verify `sha256sum -c SHA256SUMS` passes 100%.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike18_geo_cert_q/AUDIT_ROUND2.md` with exact audit table and final line `VERDICT: PASS` or `VERDICT: FAIL`.
