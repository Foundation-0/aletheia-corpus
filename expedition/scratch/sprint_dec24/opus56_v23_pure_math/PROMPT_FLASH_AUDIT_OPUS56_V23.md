You are an independent blinded technical auditor and SOP-27 Why-Peel analyst.
Do NOT mention any model, vendor, CLI, or agent names anywhere in your outputs.

Target directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math

You have TWO required deliverables in that directory:

### Deliverable 1: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math/SOP27_WHY_PEEL_OPUS56_V23.md`
Apply SOP-25 + SOP-27 recursive "Why?" peeling and the mandatory 4-test false-bedrock sieve (T1 prototype/capacity/bug split, T2 basis/metric/representation swap, T3 dual/quotient/inversion flip, T4 explicit true-bedrock certificate or `FALSE_BEDROCK_SUSPECT`) to BOTH surprises in `OPUS56_V23_PURE_MATH_FRONTIER_REPORT.md`:
1. **Surprise A (Sec. 2.4 non-abelian affine quotient gap):** Why did the monochromatic triangle argument fail to yield `A_j^* A_j = 0`? Strip to bare algebraic operators (left vs right coset quotients in non-abelian `Aff(1, F)` vs abelian group rings; fixed-point-free involution obstruction). Test T1-T4 cleanly: is there a basis/representation swap (e.g. conjugacy/left-action switch) that repairs Sec. 2.4, or is it a genuine obstruction without an extra hypothesis? State exact falsifiable check.
2. **Surprise B (`w=8, d <= 24` wall escape to `4x10` ceiling `40` + `P=127` cofactor `36`):** Why did `J_{3x8}` hit `24` while pair-deleted `4x10` hits `40` and `4x11` drops back to `24`? Strip to bare combinatorial operators (permanent of `(m)x(m)` submatrices of `(m)x(m+1)` column subsets, zero-pair matching structure, non-cofactor syzygy vulnerability). Apply T1-T4: tag cofactor ceiling `40` strictly as an UPPER BOUND (not yet true distance) and identify the exact falsifier (minimum weight of non-cofactor logicals / 2-row or 3-row quasi-cyclic combinations).
3. **Cross-Pillar Exact-Operator Check (Law 5, 0 smuggling):** Map only exact mathematical operators (pair-deleted monomial supports, permanent ceilings, non-abelian left/right quotient asymmetry) to existing pure-math studies in `Foundation-0/math0` without vocabulary smuggling.

### Deliverable 2: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math/AUDIT_FLASH_OPUS56_V23_VERDICT.md`
Run a strict 7-Gate Blinded Audit:
- **Gate 1 (Hygiene & Privacy):** Check EVERY file in `deliverable/` (and top-level report) for `/home/<user>` paths, secrets, internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LPI-*`, `CLOUD17`, `V22`, `V23`, `OPUS56`), and model/vendor/CLI names. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (must be 0 failures, 0 warnings). Note any internal IDs in `deliverable/` that must be scrubbed before PR!
- **Gate 2 (SHA256SUMS Integrity):** Run `sha256sum -c SHA256SUMS` inside the target directory and check if `deliverable/` has its own `SHA256SUMS` or needs one.
- **Gate 3 (Lean 4.37.1 Fresh Verification):** Check all `.lean` files for `sorry`, `admit`, custom `axiom`, `native_decide`, or Mathlib imports. Run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` on every compiled module (NEVER run Mathlib builds; `Init`-only!). Record exact theorem count and exit codes.
- **Gate 4 (Python R4 Parity & Zero Bare Asserts):** Scan all `.py` files in the directory and `deliverable/` for bare `assert` statements (`ast` check!). Run fast probes (`a1_ramsey_probe.py`, `b0_support_ceiling_probe.py`, and a quick check of `b2_escape_search.py` / `qc_core.py`, each capped with `timeout 60`) under `-I -B`, `-I -O -B`, and `-I -B -W error` (skip `--full` long runs). Confirm exact numbers match the report (`210` sets none, `1331` `4x10` supports max `40` unique, `P=61` cofactor `24/24`, `P=127` cofactor `36/36`).
- **Gate 5 (Mathematical & Novelty Honesty, Law 4):** Independently check `cramer_3x4`, `wall_3x8`, `ceiling_4x10`, the `4x10` pair-deleted orthogonality equations, and the Sec. 2.4 non-abelian gap claim. Confirm `N0`/`N1` tags and scope disclaimers are accurate (cofactor ceiling != true minimum distance!).
- **Gate 6 (Code & Build Hygiene):** Check if any C/C++ files exist; if so, check for integer-overflow / CodeQL `cpp/int-overflow` hazards.
- **Gate 7 (PR-Readiness Checklist for `Foundation-0/math0`):** List exact file list and any tiny hygiene scrubs required in the PR copy so a shipping worker can open a 100% CI-green PR cleanly.

Rules:
- NO `sleep` loops. Cap every subprocess with `timeout 90`.
- `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`, `CUDA_VISIBLE_DEVICES=""`.
- Start `AUDIT_FLASH_OPUS56_V23_VERDICT.md` with a clear `VERDICT: PASS` / `PASS_WITH_PR_COPY_FIXES` / `FAIL` line and concise Gate 1-7 table.
