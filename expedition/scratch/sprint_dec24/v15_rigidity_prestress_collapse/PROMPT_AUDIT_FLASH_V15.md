# Blinded Independent Verification Audit

You are an independent, adversarial verifier auditing a sealed pure-mathematics and formal-verification deliverable. Do NOT modify any file inside the source deliverable directory.

## Source Deliverable (READ-ONLY)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/deliverable/`

## Isolated Working Snapshot
Use SSD directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v15_rigidity_collapse/` (NEVER `/tmp`). Remove any stale copy first, copy the entire source deliverable into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v15_rigidity_collapse/pkg/`, set `TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v15_rigidity_collapse/tmp` (create it first), and run EVERY build, replay, and check strictly inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v15_rigidity_collapse/pkg/`.

## Environment Constraints
- Export on every command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4 TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v15_rigidity_collapse/tmp`
- NEVER run `pkill`, `killall`, or `leanchecker --help`.
- Use system `python3` if pure stdlib; if scientific packages are imported, use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.

## Required 7-Point Verification Checklist
1. **Pre-Audit Checksums & Cleanliness:**
   - Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v15_rigidity_collapse/pkg/`, verify `sha256sum -c SHA256SUMS` (every line `OK`, zero failures; claimed 34/34 OK).
   - Confirm zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist in source or snapshot prior to building.
2. **Static Hygiene & Leak Scan:**
   - AST-scan every `.py` file: confirm total `ast.Assert` count = `0`.
   - Scan all files in `pkg/`: confirm zero absolute home paths (`/home/`), zero usernames, zero em-dashes (U+2014 `—`), zero internal tracking codes (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20` word-boundary), zero model/vendor/CLI names.
3. **3-Mode Python Parity & Certificate Replay:**
   - Run `verify_rigidity_collapse.py` (and `rigidity_collapse_cert_checker.py` as applicable) in all 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
   - Confirm all 3 modes exit `0`, produce 0 bytes stderr, produce identical stdout hashes across modes, and match `receipt.json`.
   - Verify exact counts match `FINDINGS.md` and `receipt.json` (claimed: 52 genuine accepted, 68 tampered rejected with identical fault lists from Python and Lean, 22 malformed refused by Python; 142 test inputs total).
4. **Formal Verification (`Init`-only Lean 4, Fresh Kernel, Independent Axiom Audit):**
   - Confirm every `.lean` file in `lean/` uses `Init`-only imports (zero Mathlib, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`).
   - Run `bash lean/check.sh` once inside `pkg/` and verify exit code `0`, zero warnings, and fresh-kernel replay pass.
   - Write and run your OWN independent `#print axioms` audit script (do not rely solely on `check.sh`!): parse every `theorem` declaration across ALL `.lean` files in `lean/` (all 22 modules), generate an independent `.lean` file printing `#print axioms` for every declared theorem, run `lake env lean` on it, verify exact theorem count (`claimed: 543`), zero missing, zero `sorryAx`, zero custom axioms (only subset of `{propext, Classical.choice, Quot.sound}`).
5. **Independent Zero-Shared-Code Mathematical Spot-Audit:**
   - Write a standalone stdlib Python script importing NOTHING from `pkg/` that independently recomputes and checks EVERY headline mathematical claim and counterexample in `FINDINGS.md` and `RIGIDITY_PRESTRESS_COLLAPSE_REPORT.md`:
     - Maxwell-Calladine & Double Banana in $\mathbb{R}^3$: check `d V - E - d(d+1)/2 = 0` yet 1 flex and 1 self-stress.
     - `K(3,3)` Bolker-Roth conic criterion: verify general-position witness gives `(0, 0)` and unit-circle witness gives `(1, 1)` (self-stress exists iff all 6 joints lie on a conic).
     - Connelly prestress stability vs sign-reversal collapse: verify collinear 3-joint witness with forces `(2, 2, -1)` is stabilizing and negated forces `(-2, -2, 1)` destabilize; check square of cables `1` with crossing struts `-1` global-rigidity stress matrix ranks.
     - Discrete Euler buckling: verify `k = 3, L = 2` critical load is `3` for 2 links and `3/2` for 3 links.
     - Cusp potential `4 a^3 > 27 b^2`: verify `a = 3` gives 3 equilibria at `b = 1.99`, 1 at `b = 2.01`, fold release `27/4` and jump `3` at `a = 3, b = 2`, AND verify counterexample `a = 3, b = 4` has 1 equilibrium yet `V'` is NOT monotone!
     - Zero-lateral-drift vertical collapse & 3 other falsified usual phrasings: verify two-bay truss falls `12/25` with zero lateral drift; asymmetric cut moment `180 >= 100`, uniform beam release support drop to `M g / 4`; least counter-cut `10` for columns at `-1, 1, 3` with force `10`; symmetric cuts width spread `2 -> 4`; and non-level-base counterexample.
     - Verify every Lean line-number anchor cited in `FINDINGS.md` actually matches the named theorem in the corresponding `.lean` file!
     - Confirm honest scope/boundaries (point-mass/rigid-link models, not a demolition guide) and `N0`/`N1` attribution with zero `N2` claims.
6. **External Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `RIGIDITY_PRESTRESS_COLLAPSE_REPORT.md`. Require `0 failures, 0 warnings`.
7. **Post-Audit Cleanup & Source Integrity:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v15_rigidity_collapse/` completely after saving your report.
   - Verify `sha256sum -c SHA256SUMS` inside the read-only source deliverable still passes `34/34 OK` untouched.

## Output Report
Write a concise, evidence-backed audit verdict (`<= 90 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/AUDIT_FLASH_VERDICT.md`

Start line 1 with `VERDICT: PASS` or `VERDICT: FAIL` (or `VERDICT: PASS_WITH_FIXES`), include a 7-row pass/fail summary table with exact counts/exit codes, list any defect with exact `file:line`, and finish with a 1-line ship recommendation.
