# Blinded Independent Verification Audit: Mechanism & Consensus ML Transfer Study

You are an independent blinded auditor verifying the deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi409_v18_mechanism_consensus_ml_transfer/deliverable`

## Strict Rules
- **Blinded review:** Do not reference any generator model, vendor, CLI, or tier names anywhere in your verdict.
- **Work in SSD temp dir:** Copy the deliverable into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi409` (`export TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi409/tmp`, `mkdir -p "$TMPDIR"`) and run ALL verification inside that copy so you NEVER pollute the source deliverable. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi409` (`chmod -R u+w` then `rm -rf`) before writing your final verdict!
- **Hygiene:** Use `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, and `python3 -I -B` (never mix `PYTHONPATH` with `-I`). NEVER run `pkill`, `killall`, or `leanchecker --help`. Cap threads `<= 4`.

## 7 Mandatory Independent Verification Checks
Execute all 7 checks from scratch inside the SSD copy:

1. **Manifest & File Hygiene (`SHA256SUMS` + clean tree):**
   - Run `sha256sum -c SHA256SUMS` and record exact `N/N OK` count (0 failures).
   - Confirm ZERO `.html`, `.lake/`, `__pycache__/`, `.pyc`, `/home/` host paths, em-dashes (U+2014), or internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`).
   - Confirm all deliverable files are accounted for cleanly.

2. **Fresh Lean 4.37.1 Build, `leanchecker --fresh` & Independent Axiom Audit:**
   - Inside `<copy>/lean/`, run `lake clean` (if needed) and `lake build` from scratch (`rc=0`).
   - Run `$HOME/.local/bin/leanchecker --fresh` on the root library / every module (`rc=0`).
   - Run an independent `lean` script (zero shared audit code) that enumerates EVERY `theorem` / `lemma` in the environment (both source and new transfer modules), counts exact theorem totals, verifies `0` `sorry` / `admit` / `axiom` declarations in source `.lean` files, and runs `#print axioms` (or inspects `CollectAxioms`) confirming every theorem depends ONLY on standard Lean `Init` axioms (`propext`, `Quot.sound`, `Classical.choice` or empty). Record exact source + new theorem counts and environment theorem-constant count!

3. **Zero-Shared-Code Independent Python Oracle & 3-Mode Determinism Parity:**
   - Run the deliverable's simulation/verification scripts under ALL 3 Python execution modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm `rc=0`, zero bare `assert`s in production scripts, and exact byte-for-byte identity of all generated CSV/JSON outputs across all 3 modes AND against the sealed deliverable copies!

4. **Independent Exact Statistical & Holm-Bonferroni Re-Verification:**
   - Write a small standalone stdlib Python script (`fractions.Fraction`, `math.comb`) in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi409/tmp/` (zero shared code with the deliverable!) that independently parses `PREREGISTRATION.json` and the raw seed-level CSVs, recomputes EVERY win/tie/reversal count, exact two-sided sign-test p-values, and Holm-Bonferroni adjusted p-values across all 20 contrasts / 16 paired seeds, and verifies exact agreement with `contrasts.csv`, `FINDINGS.md`, and `MECHANISM_CONSENSUS_ML_TRANSFER_REPORT.md`!

5. **Claim-to-Artifact & `file:line` Anchor Verification:**
   - Verify every single numerical claim, theorem citation, and count in `FINDINGS.md`, `README.md`, and `MECHANISM_CONSENSUS_ML_TRANSFER_REPORT.md` matches the checked Lean modules and exact CSV/JSON outputs (zero rounding/inflation/omitted reversals or ties). Verify Law-4 novelty/scope tags (`N0`/`N1`, explicit scope limits) are honest.

6. **External Writing (`apros`) Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `MECHANISM_CONSENSUS_ML_TRANSFER_REPORT.md` — confirm `0` failures and `0` warnings on every file!

7. **Cross-Reference & Cleanup Integrity:**
   - Verify the reference to the companion pure-math study (`[REDACTED_SECRET:private_org_ref]#58`) and all relative links in `README.md` / `FINDINGS.md` / report resolve cleanly.
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi409` (`chmod -R u+w` then `rm -rf`) and confirm absent. Confirm the original deliverable directory was NOT modified (`sha256sum -c SHA256SUMS` clean).

## Output Verdict
Write a crisp verdict (`<= 42` lines, `<= 2800` bytes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi409_v18_mechanism_consensus_ml_transfer/AUDIT_FLASH_LPI409_VERDICT.md`
stating exact `PASS` or `FAIL`, 7/7 check table with exact counts, any defects found (0 if clean), and exact cleanup confirmation.
