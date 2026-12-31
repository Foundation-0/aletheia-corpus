# SOL-09 · Close ALL 12 Blinded R1 Audit Findings (P0:1, P1:8, P2:3) in `quantum_d4_and_a18_6_records/`

## Mandatory Inputs (Read In Full First!)
1. Full blinded R1 audit report (`21 KB`, close EVERY SINGLE FINDING — P0:1, P1:1..8, P2:1..3):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_ASTRA102_QUANTUM_D4_R1_VERDICT.md`
2. Target bundle directory to fix & re-seal:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quantum_d4_and_a18_6_records/`
3. External writing discipline (MANDATORY for all `.md` files):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Core Repair Requirements (Close Every Single Finding Thoroughly)
1. **P0-1 (Complete the central quantum implication in the self-contained proof):**
   - Supply the complete, rigorous, self-contained mathematical proof of the central quantum implication directly inside `MANUSCRIPT.md` (and bind every computational step in the verifiers with zero gaps or unproved bridges!).
   - Follow the exact mathematical repair prescribed in `AUDIT_ASTRA102_QUANTUM_D4_R1_VERDICT.md` under `## P0`.
2. **Close ALL 8 P1s verbatim from the audit report:**
   - **P1-1:** Rewrite the independent oracle so it genuinely satisfies zero-shared-logic / genuinely distinct algorithms (no shared code, no imported helpers, distinct exact mathematical verification path for Gram PSD, dual slacks, Terwilliger/Delsarte algebra, and bounds).
   - **P1-2:** Fix the demonstrably false length-25 method-limit claim (re-verify the exact mathematical behavior at length 25 as flagged in the audit report and state the exact true theorem/scope honestly!).
   - **P1-3:** Complete classical theorem binding and full certificate validation (every constraint, normalization, dual slack, symmetry, and objective bound checked from scratch with zero skipped fields).
   - **P1-4:** Harden receipt validation so materially false/tampered receipts cannot pass after local resealing (recompute and verify canonical receipt fields against live verification outputs).
   - **P1-5:** Fix mutation crash accounting: unexpected `ValueError` (and all other unexpected exceptions) MUST NEVER count as semantic kills! Use explicit structured verification failure codes / distinct domain-failure exceptions vs unexpected runtime errors, enforce dynamically computed `crash_as_kill == 0`, and add explicit injected-exception (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`) crash-classifier controls!
   - **P1-6:** Ensure the mutation suite CANNOT pass with zero oracle kills — explicitly assert and report live kills by BOTH the primary verifier AND the independent oracle (100% kill rate on mathematical/certificate mutants across both paths!).
   - **P1-7:** Make read-only purity unconditional (zero conditional writes or side effects in `--check` / default mode, even under `chmod -R a-w` `0444/0555`!).
   - **P1-8:** Correct and complete the quantum literature attribution accurately and honestly (check exact citations/prior bounds flagged in the audit report).
3. **Close ALL 3 P2s:**
   - **P2-1:** Add explicit normalization and symmetry definitions to the classical proof.
   - **P2-2:** Align every prose description strictly with what the executable tests actually establish (zero overstatements).
   - **P2-3:** Widen the hygiene scanner & refusal probes (host paths `/home/`, `/Users/`, `/tmp/`, drive/UNC paths; internal IDs; unlisted files/dirs/symlinks; temp-copy `chmod u+w` when invoked from a `0444` RO tree).

## Mandatory Verification Before Writing Receipt (Under `PYTHONDONTWRITEBYTECODE=1`)
1. `apros` gate on ALL `.md` files in `quantum_d4_and_a18_6_records/`:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict *.md`
   MUST exit 0 with **`0` failure(s), `0` warning(s)**!
2. Fresh seal & 3-mode R4 parity:
   - Run `python3 -I -B run_r4.py --write` -> exit 0.
   - Run `run_r4.py --check` under `-I -B`, `-I -O -B`, and `-I -B -W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` (`0444/0555`) read-only temp copy (then `chmod -R u+w && rm -rf` the temp copy!).
   - Run `sha256sum -c SHA256SUMS.txt` -> 100% OK covering EVERY file in the directory except `SHA256SUMS.txt` itself.
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - NEVER run `leanchecker --help`.
   - Do NOT push branches or open a PR yet (blinded R2 audit comes next).
3. Write a concise `<= 25`-line receipt mapping every single finding (`P0-1`, `P1-1..8`, `P2-1..3`) to its exact fix + exact 3-mode R4 stdout SHA256, `SHA256SUMS.txt` count, `apros` result, and `PYCACHE=0` to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL09_FIX_QUANTUM_D4_R1_RECEIPT.md`
