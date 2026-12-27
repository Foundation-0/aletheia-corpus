# Civilization Strike 14 — DesalCert-Q (Round 2 Cross-Family Continuation, Adversarial Audit & Sealing)

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike14_desal_cert_q/`

Round 1 built a 30 KB exact-rational SWRO + isobaric PX engine (`deliverable/desal_engine.py`) and hit its wall-clock cap before emitting `deliverable/certs/*.json`, `verify_desal_certs.py`, `mutation_tests.py`, `FINDINGS.md`, and `SHA256SUMS`.

## Your Mission (Audit R1 Engine + Finish All 4 Certificates + Independent Verifier + 150+ Mutations + Seal)
1. **Read `PROMPT_OPUS56_DESAL_CERT_Q_R1.md` and Adversarially Audit `deliverable/desal_engine.py`:**
   - Check EVERY equation, rational $\exp(x)$ Taylor/monotone enclosure bound, concentration polarization $\beta_k = \exp(J_{w,k}/k_{c,k})$, van 't Hoff / salinity osmotic pressure $\pi(c_{w,k})$, quadratic spacer pressure drop, isobaric PX efficiency + mixing leakage $\varepsilon_{\text{mix}}$, and SEC formula (`kWh/m^3`).
   - Fix ANY subtle physics bug, enclosure gap, slow rational denominator blowup (use exact rational rounding-outward enclosure tightening where needed so certificates stay fast AND mathematically airtight!), or float/bare-`assert` violation!
2. **Generate All 4 Certified Rational Witness Boxes (`deliverable/certs/*.json`):**
   - **Cert 1:** Textbook linearized/uniform-flux blindness (declares SAFE while exact nonlinear coupled enclosure proves tail-element gypsum scaling runaway and/or lead-element flux compaction violation).
   - **Cert 2:** Sharp feed-salinity / temperature / PX-leakage survival cliff (relative bracket width `<= 1/100`, ideally `<= 1/256`).
   - **Cert 3:** Certified internally-staged design (ISD) / inter-stage booster upgrade vs conservative uniform single-stage baseline across the EXACT SAME full 3D uncertainty box (feed salinity, temperature, PX leakage, subdivided into exact rational cells), proving a rigorously certified exact-$\mathbb{Q}$ SEC reduction AND/OR higher safe recovery with zero scaling/pinch/compaction violations in EVERY cell!
   - **Cert 4:** Tight necessary thermodynamic minimum + non-ideal loss floor (exact-$\mathbb{Q}$ SEC lower bound and exact gap to our certified design).
3. **Zero-Shared-Code Independent Verifier (`deliverable/verify_desal_certs.py`) + Hard Mutation Suite (`deliverable/mutation_tests.py`):**
   - `verify_desal_certs.py` MUST NOT import from `desal_engine.py`, uses ONLY `fractions.Fraction` / `int`, verifies every inequality, every cell, and every SHA-256 digest!
   - `mutation_tests.py`: at least `150` distinct pinned AND unpinned mutations (100% kill rate for the exact expected reason in BOTH pinned and unpinned modes!) + negative/positive controls.
   - Verify 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on ALL Python scripts in `deliverable/` (confirm zero `float`, zero `math.exp`, zero bare `assert`s!).
4. **Seal Deliverable:**
   - Write `deliverable/FINDINGS.md` (`<= 40` lines, exact rational numbers, honest limitations, zero em-dashes U+2014, zero `/home/` paths, zero internal IDs) and `deliverable/README.md` (`<= 40` lines).
   - Verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/FINDINGS.md --dupes --strict` AND `deliverable/README.md` BOTH pass `0/0`!
   - Generate `deliverable/SHA256SUMS` covering all deliverable files (excluding `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` exits `0`.
   - Write a `<= 20` line receipt to `ASTRA_R2_AUDIT_RECEIPT.md`.
