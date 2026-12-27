You are conducting a frontier formal-verification & mathematical-physics unification strike (NON-ML / NON-RL, 100% formal math, physics safety barriers, and compiler IR abstract interpretation).

Create and write all final artifacts into:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/deliverable/`

### Mission: Grand Unification of Verified Physical-Safety Certificates under `V6 UniversalCert` + `Blood` IR Cross-Verification (`BR-2`)
Across this expedition we have independently proved and verified eight distinct high-impact physical/engineering barrier & dynamical theorems across domains:
1. **V6 Metatheory (`UniversalCert`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/`
2. **V1 Grid-Forming Inverter Stability:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v1_gfm_grid_theorem/`
3. **V5 Metamaterials Bounds:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v5_metamaterials/`
4. **V7 Desalination / ZLD:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/`
5. **V8-R3 Solid-State Battery Dendrite Tightening:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/r3_deliverable/`
6. **V9 Dynamic Catalysis:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v9_dynamic_catalysis/`
7. **V10 Tokamak Fusion Divertor Stability Wall:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/deliverable/`
8. **Physics Axiom-Deletion GENERIC Metriplectic Characterization:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_physics_axiom_deletion/deliverable/`
9. **Blood IR Continuum Verifier:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_blood_ir_continuum_verifier/` (and raw portal `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_anomalyco_blood/` if needed).

### Core Objectives (Zero Hand-Waving — Exact Typed Instantiations & Certified Obstructions!)
1. **Inspect Existing `V6 UniversalCert` + Each Domain Deliverable + `Blood` IR Verifier:**
   - Read the actual Lean 4 definitions in `frontier_v6_universal_cert_metatheory` and the actual verified theorems/witnesses in `V1`, `V5`, `V7`, `V8-R3`, `V9`, `V10`, and `lpi378_physics_axiom_deletion` (plus `opus56_blood_ir_continuum_verifier`).
   - Do NOT invent new physics claims from scratch without citing the exact already-verified equations/witnesses from those directories!
2. **Formal Unification in Lean 4 (`deliverable/lean/UniversalCertUnification.lean`):**
   - Build a clean, self-contained Lean 4 formalization (zero `sorry`, zero `axiom`, zero `admit`, zero `native_decide`, zero `unsafe`; verified with `lake build` AND `$HOME/.local/bin/leanchecker --fresh` exit 0!) that:
     - Defines the clean minimal **`UniversalCert` abstract barrier/envelope & metriplectic certificate interface** (extending `V6` cleanly without bloating axioms — keep at most standard `{propext, Quot.sound}` or `{propext, Classical.choice, Quot.sound}`!).
     - Proves **explicit, non-vacuous, typed Lean 4 instantiations** showing how EACH of `V1`, `V5`, `V7`, `V8-R3`, `V9`, `V10`, AND the **Axiom-Deletion GENERIC theorem** (`F = J e + M s` iff `F·e = 0 ∧ (F·s > 0 ∨ F = 0 ∨ (F·s = 0 ∧ e ∦ s))`) instantiates `UniversalCert` (or where a domain requires a **strictly stronger structural extension** — e.g., non-monotone / two-species convex-hull obstruction in `V10`, reverse-pulse sign-switching in `V8-R3`, or non-dissipative skew-reversible boundary in GENERIC — PROVE that exact extension/separation theorem formally!).
     - Proves at least **three genuine cross-domain metatheorems** that are NOT obvious from any single domain alone:
       - **Metatheorem A (Universal Composition & Margin Transfer):** When two certified subsystems share a coupling budget (e.g., thermal/power or dissipative/reversible split), exact rational interval/barrier certificates compose with an explicit sharp margin loss formula and zero hidden slack.
       - **Metatheorem B (Exact Obstruction Lifting):** Why a single-parameter monotone barrier ALWAYS fails on multi-species convex-hull / sign-reversing / skew-reversible boundary regimes (unifying `V10`'s two-species impurity convex-hull obstruction, `V8-R3`'s bending/reverse-pulse crossover, and Axiom-Deletion's `v × b ≠ -M H v` rotation obstruction under ONE exact algebraic obstruction theorem!).
       - **Metatheorem C (Soundness of Abstract-Interpretation Extraction / `Blood` IR Soundness Bridge):** Formally prove in Lean 4 that the exact rational interval / affine-envelope abstract-interpretation semantics used by our `Blood` IR continuum verifier is **sound** with respect to the real/rational semantic barrier predicate of `UniversalCert` (i.e., if the IR abstract interpreter certifies `Safe(cert, box)`, then every concrete state in the concretization `γ(box)` satisfies the exact barrier certificate, and any tampered witness violating the invariant is guaranteed rejected!).
3. **Executable `Blood` IR Cross-Verification Harness (`deliverable/verify_universal_unification.py`):**
   - Bridge our actual `opus56_blood_ir_continuum_verifier` (or clean exact-rational interval/affine IR abstract interpreter implementing its exact IR rules without silent float rounding!) across representative certified witnesses AND adversarial tampered witnesses from ALL 7 domains (`V1`, `V5`, `V7`, `V8-R3`, `V9`, `V10`, `GENERIC`).
   - Run 100% exact arithmetic (`fractions.Fraction` / `int`) with **ZERO bare `assert` statements** (use explicit `require(...)` raising `RuntimeError`/`AssertionError`), verified byte-identical across all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Verify 100% of genuine domain certificates PASS and 100% of domain-specific tampered controls (at least 3 adversarial tampers per domain = 21+ tampered controls) FAIL with the exact predicted obstruction tag!
4. **SOP-27 Why-Peel of Universal Safety Certification:**
   - Why do grid stability (`V1`), metamaterial bounds (`V5`), desalination (`V7`), dendrite cracking (`V8-R3`), dynamic catalysis (`V9`), fusion divertor detachment (`V10`), and GENERIC thermodynamics all collapse onto the same small set of algebraic certificate skeletons — and where does that unity HIT BEDROCK and break apart? Apply T1–T4 false-bedrock sieve honestly!

### Deliverable Requirements (Audit-Ready & Public-Safe!)
Write into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/deliverable/`:
- `FINDINGS.md` (`<= 30` lines executive summary: exact claims, theorem count, axiom footprint, witness/tamper counts, Law-4 novelty tag `N0/N1/N2`, file anchors)
- `UNIVERSAL_CERT_UNIFICATION_REPORT.md` (clear, rigorous technical monograph + SOP-27 Why-Peel; clean external prose: ZERO em-dashes U+2014, ZERO `/home/` paths, ZERO internal IDs like `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `V1..V10` internal tags replaced cleanly by domain names or explicitly introduced as clean study names, passing `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict`)
- `README.md` (clean public repo study overview passing `verify_apros_gate.py --dupes --strict`)
- `lean/UniversalCertUnification.lean` + `lean/lakefile.lean` + `lean/lean-toolchain` + `lean/check.sh` (verified via `lake build` AND `$HOME/.local/bin/leanchecker --fresh` exit 0!)
- `verify_universal_unification.py` (0 bare asserts, 3-mode Python parity verified!)
- `receipt.json`
- `SHA256SUMS` (covering every file in `deliverable/`, verified `sha256sum -c SHA256SUMS` exit 0!)

Cap threads (`OMP_NUM_THREADS=4`). Verify `SHA256SUMS`, `leanchecker --fresh`, 3-mode Python parity, 0 bare asserts, and `verify_apros_gate.py --dupes --strict` before finishing cleanly!
