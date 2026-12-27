# Blinded Independent Verification Audit: Packing, Golden-Ratio Diophantine, Gyroscopes & Fabrication Study

You are an independent blinded auditor verifying the deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v19_packing_gyro_fabrication/deliverable`

## Strict Rules
- **Blinded review:** Do not reference any generator model, vendor, CLI, or tier names anywhere in your verdict.
- **Work in SSD temp dir:** Copy the deliverable into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v19` (`export TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v19/tmp`, `mkdir -p "$TMPDIR"`) and run ALL verification inside that copy so you NEVER modify the source deliverable. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v19` (`chmod -R u+w` then `rm -rf`) before writing your final verdict!
- **Hygiene:** Use `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, and `python3 -I -B` (never mix `PYTHONPATH` with `-I`). NEVER run `pkill`, `killall`, or `leanchecker --help`. Cap threads `<= 4`.

## 7 Mandatory Independent Verification Checks
Execute all 7 checks from scratch inside the SSD copy:

1. **Manifest & File Hygiene (`SHA256SUMS` + clean tree):**
   - Run `sha256sum -c SHA256SUMS` in both source and SSD copy -> confirm `34/34 OK`, 0 failures, total files = 35 (`34` tracked + `SHA256SUMS`).
   - Confirm 0 `.lake/`, 0 `.html`, 0 `__pycache__/`, 0 `.pyc`, 0 `/home/` host paths, 0 em-dashes (U+2014), 0 internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`).

2. **Fresh Lean 4.37.1 Build, `leanchecker --fresh` & Independent Axiom Audit:**
   - Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v19/deliverable/lean`, run `lake build` (`rc=0`) and `$HOME/.local/bin/leanchecker --fresh` (`rc=0`), and also run `bash check.sh` (`rc=0`).
   - Independently verify `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/`opaque` in all `.lean` files.
   - Independently inspect environment axioms across ALL theorems and confirm exact theorem totals (`706` total: `454` theory + `252` certificate suite, `58` axiom-free, `107` without `Classical.choice`, `4,794` constants audited) and ONLY standard `Init` axioms (`propext`, `Quot.sound`, `Classical.choice` or empty).

3. **3-Mode Python Determinism & Zero-Bare-Assert Check:**
   - Run `python/test_packing_gyro_fab.py` (and `check_packing_gyro_fab.py`) under ALL 3 Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming `rc=0`, 0 bare `assert`s in production code (AST check), and byte-identical outputs across all 3 modes and against `python/receipt.json`.

4. **Zero-Shared-Code Independent Exact Mathematical Spot-Checks:**
   - Write a small standalone stdlib Python script (`fractions.Fraction`, `math.isqrt`, zero shared code with the deliverable!) in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v19/tmp/` independently re-verifying the headline exact formulas across all 4 pillars:
     - Golden-ratio `Z[phi]` norm/Cassini identities, Steinhaus three-distance gaps, Hurwitz/badly-approximable advantage;
     - Lattice packing density ratios (`A_2/Z^2 = 4/3`, `FCC/BCC = 32/27`, `D_4` kissing 24) & ball-bearing epicyclic clearance ratios;
     - Euler rigid-body invariants (`2T`, `L^2`), Dzhanibekov intermediate-axis instability sign condition, Explorer-1 major-axis minimum-energy law;
     - Exact additive-vs-reductive fabrication geometric obstructions & non-containment witness matrices/voxels.

5. **Claim-to-Artifact & `file:line` Anchor Verification:**
   - Verify EVERY numerical claim, theorem citation, and count in `README.md`, `FINDINGS.md`, and `PACKING_GYRO_FABRICATION_REPORT.md` matches the checked Lean modules and exact Python oracle receipts. Confirm honest Law-4 novelty/scope accounting (`N0`/`N1`).

6. **External Writing (`apros`) Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `PACKING_GYRO_FABRICATION_REPORT.md` -> confirm `0` failures, `0` warnings each.

7. **Cross-References & Cleanup:**
   - Verify all relative links in `README.md`, `FINDINGS.md`, and the report resolve cleanly.
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v19` (`chmod -R u+w` then `rm -rf`) and confirm absent. Re-confirm source deliverable untouched (`sha256sum -c SHA256SUMS` `34/34 OK`).

## Output Verdict
Write a crisp verdict (`<= 42` lines, `<= 2800` bytes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v19_packing_gyro_fabrication/AUDIT_FLASH_V19_VERDICT.md`
stating exact `PASS` or `FAIL`, 7/7 check table with exact counts, any defects found (`0` if clean), and exact cleanup confirmation.
