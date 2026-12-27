# Resume & Finish Blinded Independent Verification Audit: Mechanism & Consensus ML Transfer Study

You are resuming the blinded independent verification audit of:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi409_v18_mechanism_consensus_ml_transfer/deliverable`

## Reuse Preserved SSD Build Cache (DO NOT `lake clean`!)
The previous audit pass hit its wall-clock deadline while finishing `lake build` inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi409/deliverable` (29 `.olean` files are already built!).
- **Do NOT run `lake clean` or delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi409` until ALL 7 checks pass!**
- Set `export TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi409/tmp`, `mkdir -p "$TMPDIR"`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`.
- **Blinded review:** Do not reference any generator model, vendor, CLI, or tier names anywhere in your verdict.
- NEVER run `pkill`, `killall`, or `leanchecker --help`. Never mix `PYTHONPATH` with `-I`. Cap threads `<= 4`.

## Complete All 7 Independent Checks
1. **Manifest & File Hygiene:**
   - Verify `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi409_v18_mechanism_consensus_ml_transfer/deliverable && sha256sum -c SHA256SUMS` (`N/N OK`, 0 failures) AND verify the snapshot's tracked files match `SHA256SUMS` byte-for-byte.
   - Verify 0 `.html`, 0 `.lake/` in source deliverable, 0 `__pycache__/`, 0 `/home/` host paths, 0 em-dashes (U+2014), 0 internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`).
2. **Finish Lean Build, `leanchecker --fresh` & Independent Axiom Audit:**
   - Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi409/deliverable/lean`, run `lake build` (finishes remaining modules fast using the 29 already-built `.olean`s; confirm `rc=0`).
   - Run `$HOME/.local/bin/leanchecker --fresh` on the root library (`rc=0`).
   - Run an independent `lean` script (zero shared audit code) that enumerates EVERY `theorem`/`lemma` in the environment, verifies `0` `sorry`/`admit`/`axiom` in all `.lean` source files, and checks `CollectAxioms` / `#print axioms` on every theorem confirming ONLY standard `Init` axioms (`propext`, `Quot.sound`, `Classical.choice` or empty). Record exact source + new theorem counts and environment theorem-constant count.
3. **3-Mode Python Determinism & Zero-Bare-Assert Check:**
   - Run the deliverable's simulation/verification scripts inside the snapshot under all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming `rc=0`, 0 bare `assert`s in production scripts, and exact byte-for-byte identity of all generated CSV/JSON outputs across all 3 modes and against the source deliverable.
4. **Independent Exact Stdlib Statistical & Holm-Bonferroni Re-Verification:**
   - Run a standalone stdlib Python script (`fractions.Fraction`, `math.comb`, zero shared code with deliverable) in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi409/tmp/` that parses `PREREGISTRATION.json` and raw seed CSVs, recomputes EVERY win/tie/reversal count, exact two-sided sign-test p-value, and Holm-Bonferroni adjusted p-value across all 20 contrasts / 16 paired seeds, and confirms exact agreement with `contrasts.csv`, `FINDINGS.md`, and `MECHANISM_CONSENSUS_ML_TRANSFER_REPORT.md`.
5. **Claim-to-Artifact & `file:line` Anchor Verification:**
   - Confirm every numerical claim, theorem citation, and Law-4 novelty/scope statement (`N0`/`N1`) in `README.md`, `FINDINGS.md`, and `MECHANISM_CONSENSUS_ML_TRANSFER_REPORT.md` matches the checked Lean modules and exact CSV/JSON outputs.
6. **External Writing (`apros`) Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `MECHANISM_CONSENSUS_ML_TRANSFER_REPORT.md` -> confirm `0` failures and `0` warnings each!
7. **Cross-Ref & Mandatory Cleanup:**
   - Verify all relative links and the reference to `[REDACTED_SECRET:private_org_ref]#58` resolve cleanly.
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi409` (`chmod -R u+w` then `rm -rf`) and confirm absent. Re-confirm source deliverable untouched (`sha256sum -c SHA256SUMS` clean).

## Output Verdict
Write a crisp verdict (`<= 42` lines, `<= 2800` bytes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi409_v18_mechanism_consensus_ml_transfer/AUDIT_FLASH_LPI409_VERDICT.md`
stating exact `PASS` or `FAIL`, 7/7 check table with exact counts, any defects found (0 if clean), and exact cleanup confirmation.
