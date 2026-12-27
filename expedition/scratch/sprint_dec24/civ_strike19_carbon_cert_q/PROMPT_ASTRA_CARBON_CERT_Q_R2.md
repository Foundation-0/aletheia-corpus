# Civilization Strike 19 — CarbonCert-Q (GPT-6.3-Astra Round 2 Adversarial Audit & Sealing)

You are performing an independent cross-family Round 2 adversarial audit, strengthening, mutation-suite expansion, and release sealing of **CarbonCert-Q** (Zero-Float Exact-Q Verifier for Solid-Sorbent Direct Air Capture TVSA: Amine Oxidation Hotspot Runaway, Air-Cool Quench Trap, Humid-Air Water Co-Adsorption Penalty & Certified Minimum-Energy Cycle Envelope).

## Workspace
- Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike19_carbon_cert_q/deliverable/`
- Original R1 specification: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike19_carbon_cert_q/PROMPT_OPUS56_CARBON_CERT_Q_R1.md`
- NOTE: `CUDA_VISIBLE_DEVICES=""` is set (CPU-only exact rational arithmetic via `fractions.Fraction` / `int`). Keep Python invocations clean (`python3 -I -B`, zero `__pycache__` left behind).

## Mandatory Adversarial Audit & Hardening Checklist
1. **Baseline Inspection & Execution:**
   - Remove any stale `__pycache__` in `deliverable/`.
   - Inspect `carbon_engine.py`, `verify_carbon_certs.py`, `mutation_tests.py`, and `certs/*.json`.
   - Run `python3 -I -B verify_carbon_certs.py` and `python3 -I -B mutation_tests.py` (and check deterministic regeneration via `carbon_engine.py`) to record exact baseline behavior, runtime, and any defects or unfinished items from Round 1.
2. **Deep Thermodynamic, Chemical-Kinetics & Anti-Circularity Audit:**
   - **Coupled Multi-Zone Axial TVSA Dynamics:** Verify inter-zone thermal conduction, boundary wall cooling, competitive $\mathrm{CO}_2$ and $\mathrm{H}_2\mathrm{O}$ adsorption/desorption isotherms, oxygen evacuation & air-ingress leak balance, superlinear/Arrhenius-enveloped exothermic amine oxidation rate $r_{\text{ox}}(T_j, p_{\mathrm{O}_2,j})$ feeding back into $\dot{T}_j$, and cumulative oxidative capacity loss $D_j(t)$.
   - **Continuous-Time Enclosure Soundness:** Check EVERY differential inequality, rational exponential/isotherm lower & upper remainder bracket, sensible + latent + desorption enthalpy accounting, heat-recovery fraction, purity lower bound, and axial hotspot temperature ceiling. Ensure ZERO unsafe rounding directions anywhere!
   - **Zero-Shared-Code Independent Verifier (`verify_carbon_certs.py`):** Confirm `verify_carbon_certs.py` does NOT import `carbon_engine.py` and does NOT trust precomputed intermediate numbers in `certs/*.json` without independently checking EVERY differential inequality, isotherm bound, box partition volume/coverage, and thermodynamic floor inequality from raw parameters! Eliminate ANY circular trust!
   - **Cert 1–4 Sharpness & Universality:**
     - Cert 1a (Mean-Temperature Blindness) & Cert 1b (Air-Cool Quench Trap vs Inert/Steam Quench): verify both effects are genuine physical consequences of the coupled equations, not hardcoded flags.
     - Cert 2 (Oxidation Ignition Cliff): verify relative bracket width `<= 1/128` (ideally `<= 1/256`) separating certified multi-year safe operation from certified thermal/oxidative runaway.
     - Cert 3 (Full 3D Climate Uncertainty Box): verify 100% gap-free exact partition coverage (exact volume sum + boundary adjacency), and strictly prove exact-$\mathbb{Q}$ thermal energy reduction (`GJ_th/tCO₂`) + zero hotspot/degradation violations across EVERY cell!
     - Cert 4 (Necessary Thermodynamic Energy Floor): verify the lower bound (Second-Law minimum separation work + $\Delta H_{\mathrm{CO}_2}$ + unavoidable co-adsorbed water latent heat + sensible swing bound) holds universally for ALL physically admissible cycles in the stated model, and cleanly quantifies Cert 3's proximity to that floor!
3. **Hard Mutation & Sabotaged-Engine Suite (`mutation_tests.py`) + Release Runner (`run_all.py`):**
   - Expand/harden `mutation_tests.py` so `>= 180` distinct mutations covering ALL 4 certs PLUS explicit **sabotaged-engine / verifier-fault negative controls** (e.g., removing exothermic oxidation feedback, flattening axial zones to 1-zone mean, disabling water co-adsorption latent heat, dropping an uncertainty-box cell, flipping Arrhenius bracket direction, weakening thermodynamic floor, tampering digests) achieve **100% kill rate** in BOTH **pinned** AND **unpinned** (re-signed digest) modes!
   - Build `run_all.py` enforcing AST hygiene (zero bare `assert`, zero float/complex literals, zero `float`/`complex`/`round`, zero banned modules `math`, `cmath`, `numpy`, `decimal`, `random`, `statistics`, `time`), deterministic regeneration, three-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and `SHA256SUMS` verification! Keep full CI verification fast (`<= 45s`).
4. **Deliverable Documentation (`FINDINGS.md`, `README.md`, `AUDIT_ROUND2.md`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing prose.
   - Write `deliverable/FINDINGS.md` (`<= 35` lines: exact rational results for Certs 1–4, exact percentages, check counts, pinned & unpinned mutation kills, 3-mode parity, `SHA256SUMS` count) and `deliverable/README.md` (clean reader-facing docs + honest model scope boundaries).
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` exits `0` (`0/0` PASS!) on `README.md` and `FINDINGS.md`, with ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Strike`, `Round`, `Wave`), ZERO `/home/` paths, ZERO em-dashes (`—`).
   - Seal `deliverable/SHA256SUMS` covering EVERY deliverable file (clean any `__pycache__` first!) and verify `sha256sum -c SHA256SUMS` passes 100%.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike19_carbon_cert_q/AUDIT_ROUND2.md` with exact audit table and final line `VERDICT: PASS` or `VERDICT: FAIL`.
