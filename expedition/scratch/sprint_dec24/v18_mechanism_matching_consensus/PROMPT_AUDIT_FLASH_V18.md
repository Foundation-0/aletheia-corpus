# Independent Blinded Technical & Formal Verification Audit

You are performing a strict, independent, blinded verification audit of the pure-mathematics, mechanism-design, matching, and distributed-consensus formalisation deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/deliverable`

Write your final verdict report (`<= 45` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/AUDIT_FLASH_V18_VERDICT.md`

## Mandatory Isolation & Hygiene Rules
- **DO NOT** modify anything inside the source `deliverable/` directory.
- Copy the entire `deliverable/` directory (excluding `.lake/` and `__pycache__/`) to an isolated SSD work directory:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v18`
  with `export TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v18/tmp` (NEVER use `/tmp`).
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.
- NEVER run `leanchecker --help`, `pkill`, or `killall`.
- At the end of the audit (after writing the verdict file), remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v18` cleanly (`chmod -R u+w ... && rm -rf ...`).

## 7 Required Verification Gates (ALL MUST PASS FOR `PASS` VERDICT)
1. **Manifest & Artifact Integrity:**
   - Run `(cd <work>/deliverable && sha256sum -c SHA256SUMS)` — confirm 100% `OK` and exact file count (`35` or listed exact count).
   - Confirm zero `.html` files, zero `__pycache__`, and zero `/home/` paths anywhere in shipped deliverable files.
2. **Clean-Room Lean 4 Build, `leanchecker --fresh` & Independent Axiom Audit:**
   - Inside `<work>/deliverable/lean`, run `lake build --wfail` (RC=0, zero warnings/errors) and run `./check.sh` (or `$HOME/.local/bin/leanchecker --fresh` on library modules — NEVER pass `--help` to `leanchecker`!).
   - Run an independent `#print axioms` check across all named theorems/lemmas in `MechanismConsensus.lean` and `MechanismConsensus/**/*.lean`, confirming ZERO `sorry`, ZERO `admit`, ZERO `sorryAx`, ZERO custom axioms (standard kernel axioms only; verify exact total theorem count `560`, axiom-free count `9`, and verdict-theorem breakdown `62/103/60` vs `FINDINGS.md` and `lean_replay.txt`).
3. **Independent Zero-Shared-Code Mathematical & Certificate Recomputation (R4 Parity):**
   - Run `verify_mechanism_consensus.py` / `mechanism_consensus_cert_checker.py` across all three Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming RC=0, zero stderr warnings, zero bare `assert` statements in production/check scripts, and byte-identical `receipt.json` / outputs vs shipped `receipt.json`.
   - Write your OWN independent short Python script (`<work>/indep_check.py`, stdlib `json`/`fractions`/`math` only) to independently verify key exact mathematical claims & counterexamples quoted in `FINDINGS.md` and `MECHANISM_MATCHING_CONSENSUS_REPORT.md` (e.g., trade deficit `1/6` for costs `1/4, 2/3` and values `1/2, 1`; equal rebate gain `1/2` for values `4, 2` loser bidding `3`; third bidder cutting Clarke revenue `5 -> 0`; two losers raising `2 -> 6`; small auction balance `{1,3}` vs `{2,4}` and failure on `{0,2,4}` vs `{1,3,5}`; `n=5, f=1` quorum `q=3` double-vote witness vs `2q > n+f`; genuine/tampered/malformed counts in `certificates.json` and `receipt.json`).
4. **Claim-to-Evidence & Line-Anchor Audit:**
   - Check EVERY theorem name and `file:line` anchor cited in `FINDINGS.md`, `MECHANISM_MATCHING_CONSENSUS_REPORT.md`, and `README.md` against the actual `.lean` files in `<work>/deliverable/lean/MechanismConsensus/`.
   - Check every numerical claim, fault count, and directional statement against `lean_replay.txt` and `receipt.json`. Flag ANY discrepancy or line-number mismatch with exact `file:line`!
5. **External Prose & Hygiene Gate (`apros`):**
   - Run:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/FINDINGS.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/MECHANISM_MATCHING_CONSENSUS_REPORT.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <work>/deliverable/README.md --dupes --strict
     ```
   - Confirm `0` failures and `0` warnings on all three files.
   - Scan all deliverable files for zero internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero em-dashes (U+2014), and zero `/home/` paths.
6. **Honest Scope, Novelty (`N0`/`N1`) & Limits Accounting:**
   - Confirm accurate `N0`/`N1` novelty tags and explicit limits (one-to-one matching, deterministic synchronous rounds, unmodeled signatures, tested-not-verified Python checker).
7. **Cleanup & Verdict:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_v18` cleanly.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/AUDIT_FLASH_V18_VERDICT.md` (`<= 45` lines) with top line `VERDICT: PASS` (only if 7/7 pass with 0 defects) or `VERDICT: FAIL` (with exact defect list & `file:line`), plus a concise 7-row gate table with exact counts.
