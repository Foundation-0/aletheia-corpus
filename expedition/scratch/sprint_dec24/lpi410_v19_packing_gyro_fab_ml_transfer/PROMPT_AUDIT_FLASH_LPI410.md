# Blinded Independent Verification Audit: Packing, Golden-Ratio, Gyroscope & Fabrication ML Transfer Study

You are an independent blinded auditor verifying the deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi410_v19_packing_gyro_fab_ml_transfer/deliverable`

## Strict Rules
- **Blinded review:** Do not reference any generator model, vendor, CLI, or tier names anywhere in your verdict.
- **Work in SSD temp dir:** Copy the deliverable into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi410` (`export TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi410/tmp`, `mkdir -p "$TMPDIR"`) and run ALL verification inside that copy so you NEVER modify the source deliverable. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi410` (`chmod -R u+w` then `rm -rf`) before writing your final verdict!
- **Hygiene:** Use `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, and `python3 -I -B` (never mix `PYTHONPATH` with `-I`). NEVER run `pkill`, `killall`, or `leanchecker --help`. Cap threads `<= 4`.

## 7 Mandatory Independent Verification Checks
Execute all 7 checks from scratch inside the SSD copy:

1. **Manifest & File Hygiene (`SHA256SUMS` + clean tree):**
   - Run `sha256sum -c SHA256SUMS` in both source and SSD copy -> confirm `49/49 OK`, 0 failures, total files = 50 (`49` tracked + `SHA256SUMS`).
   - Confirm 0 `.lake/`, 0 `.html`, 0 `__pycache__/`, 0 `.pyc`, 0 `/home/` host paths, 0 em-dashes (U+2014), 0 internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`).

2. **Fresh Lean 4.37.1 Build, `leanchecker --fresh` & Independent Axiom Audit:**
   - Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi410/deliverable/lean`, run `bash check.sh` (`rc=0`), confirming `16/16` companion source module digests match `lean/companion.sha256`, `lake build` (`--wfail`, `rc=0`), and `$HOME/.local/bin/leanchecker --fresh` (`rc=0`).
   - Independently verify `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/`opaque` in all `.lean` source files.
   - Independently inspect environment axioms across ALL theorems and confirm exact theorem totals (`489` named theorems = `454` companion + `35` new) and ONLY standard `Init` axioms (`propext`, `Quot.sound`, `Classical.choice` or empty).

3. **3-Mode Python Determinism & Zero-Bare-Assert Check:**
   - Run `./replay.py` (or `check_modes.py` + `verify_exact_oracle.py`) and explicitly verify all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming `rc=0`, 0 bare `assert`s in production scripts (AST check), and byte-identical outputs across all 3 modes and against the sealed CSVs / `mode_checks.json`.

4. **Independent Exact Stdlib Statistical & Holm-Bonferroni Re-Verification:**
   - Write a small standalone stdlib Python script (`fractions.Fraction`, `math.comb`, zero shared code with deliverable!) in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi410/tmp/` that parses `PREREGISTRATION.json` and `pairs.csv`, recomputes EVERY left/right/tie count across all 20 contrasts x 16 paired seeds (`202` left / `102` right / `16` tie), exact two-sided sign-test p-values, and Holm-Bonferroni adjusted p-values (`18/20` rejections at `1/20`; `12` left / `6` right; FCC vs BCC `12/16` adjusted `p = 2517/16384`), confirming 0 mismatches against `contrasts.csv`, `FINDINGS.md`, and `PACKING_GYRO_FAB_ML_TRANSFER_REPORT.md`!

5. **Claim-to-Artifact & `file:line` Anchor Verification:**
   - Verify every numerical claim, theorem citation, and Law-4 novelty/scope statement (`N0`/`N1`, synthetic CPU limits) in `README.md`, `FINDINGS.md`, and `PACKING_GYRO_FAB_ML_TRANSFER_REPORT.md` matches the checked Lean modules and exact CSV/JSON outputs.

6. **External Writing (`apros`) Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `PACKING_GYRO_FAB_ML_TRANSFER_REPORT.md` -> confirm `0` failures, `0` warnings each.

7. **Cross-References & Cleanup:**
   - Confirm `[REDACTED_SECRET:private_org_ref]#59` link in `README.md` and all relative links resolve cleanly.
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi410` (`chmod -R u+w` then `rm -rf`) and confirm absent. Re-confirm source deliverable untouched (`sha256sum -c SHA256SUMS` `49/49 OK`).

## Output Verdict
Write a crisp verdict (`<= 42` lines, `<= 2800` bytes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi410_v19_packing_gyro_fab_ml_transfer/AUDIT_FLASH_LPI410_VERDICT.md`
stating exact `PASS` or `FAIL`, 7/7 check table with exact counts, any defects found (`0` if clean), and exact cleanup confirmation.
