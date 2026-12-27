# Independent Blinded Technical & Formal Verification Audit

You are performing a strict, independent, blinded verification audit of the pure-mathematics & statistical-physics formalisation deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/deliverable`

Write your final verdict report (`<= 45` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/AUDIT_FLASH_V17_VERDICT.md`

## Mandatory Isolation & Hygiene Rules
- **DO NOT** modify anything inside the source `deliverable/` directory.
- Copy the entire `deliverable/` directory (excluding `.lake/` and `__pycache__/`) to an isolated SSD work directory:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v17`
  with `export TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v17/tmp` (NEVER use `/tmp`).
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.
- NEVER run `leanchecker --help`, `pkill`, or `killall`.
- At the end of the audit (after writing the verdict file), remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v17` cleanly (`chmod -R u+w ... && rm -rf ...`).

## 7 Required Verification Gates (ALL MUST PASS FOR `PASS` VERDICT)
1. **Manifest & Artifact Integrity:**
   - Run `(cd <work>/deliverable && sha256sum -c SHA256SUMS)` — confirm 100% `OK` and exact file count.
   - Confirm zero `.html` files, zero `__pycache__`, and zero `/home/` paths anywhere in shipped deliverable files.
2. **Clean-Room Lean 4 Build, `leanchecker --fresh` & Independent Axiom Audit:**
   - Inside `<work>/deliverable/lean`, run `lake build` (RC=0, zero warnings/errors) and run `./check.sh` (or `$HOME/.local/bin/leanchecker --fresh` on the library modules — NEVER pass `--help` to `leanchecker`!).
   - Run an independent `#print axioms` check over all named theorems/lemmas across `EqTransport.lean` and `EqTransport/**/*.lean`, confirming ZERO `sorry`, ZERO `admit`, ZERO `sorryAx`, ZERO custom axioms (only standard kernel axioms; report exact total theorem count, theory vs certificate count, and axiom-free count, verifying against `FINDINGS.md` and `lean_replay.txt`).
3. **Independent Zero-Shared-Code Mathematical & Certificate Recomputation (R4 Parity):**
   - Run `python/test_eq_transport.py` / `python/check_eq_transport.py` across all three Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), verifying RC=0, zero warnings, zero bare `assert` statements in production/check scripts, and byte-identical `receipt.json` / output vs shipped `python/receipt.json`.
   - Write your OWN independent short Python script (`<work>/indep_math_check.py`, using only stdlib `json`, `fractions.Fraction`, `math`) to spot-check and independently recompute key exact rational identities and counterexamples quoted in `FINDINGS.md` and `EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md` (e.g., transport cost `17/10`, `17/24`, greedy `10` vs `2`, split `12` vs `2`, squared-distance `4` vs `2`, driven ring `J=1/3`, `S=2/3`, entropy `173/250 < sigma < 719/1000`, Hodge `24 = 6 + 18`, Euler `L=3` at `3/5`, `2/3`, `7/10`, implicit `-x^2/2` step 3 energy `-2 -> -1/2`, TUR `2` vs `6` vs discrete-step `<= 9/5`, driven ring reciprocity `-1/3` vs `-2/3` and 2-terminal `-7/9` both ways; plus independently verify genuine/tampered/malformed counts in `certificates.json` and `receipt.json`).
4. **Claim-to-Evidence & Line-Anchor Audit:**
   - Check EVERY theorem name and `file:line` anchor cited in `FINDINGS.md`, `EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md`, and `README.md` against the actual `.lean` files in `<work>/deliverable/lean/EqTransport/`.
   - Check every numerical claim, fault count, and directional statement against `lean_replay.txt` and `python/receipt.json`. Flag ANY mismatch or off-by-one line anchor with exact `file:line`!
5. **External Prose & Hygiene Gate (`apros`):**
   - Run:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/FINDINGS.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/README.md --dupes --strict
     ```
   - Confirm `0` failures and `0` warnings on all three files.
   - Scan all deliverable files for zero internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero em-dashes (U+2014), and zero `/home/` paths.
6. **Honest Scope, Novelty (`N0`/`N1`) & Limits Accounting:**
   - Confirm that `FINDINGS.md`, `EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md`, and `README.md` accurately tag known classical theorems as `N0` and the unified exact-rational certificate synthesis as `N1` without overclaiming, and explicitly state finite-state / Euclidean-prox / short-time variance / unverified-Python limits.
7. **Cleanup & Verdict:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v17` cleanly.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/AUDIT_FLASH_V17_VERDICT.md` (`<= 45` lines) with:
     - Top line: `VERDICT: PASS` (only if 7/7 gates pass with 0 defects) or `VERDICT: FAIL` (with exact defect list & `file:line`).
     - Concise 7-row gate summary table with exact counts (SHA256 count, Lean theorem/module/axiom counts, standalone math/anchor check counts, 3-mode Python parity, `apros` fail/warn counts, hygiene grep counts).
