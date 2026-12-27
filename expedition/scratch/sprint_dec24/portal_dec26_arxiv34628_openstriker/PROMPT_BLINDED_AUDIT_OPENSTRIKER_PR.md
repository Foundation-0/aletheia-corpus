# Independent Blinded Code, Math & PR Audit (Upstream Contribution)

You are performing a strict, independent, read-only audit of a staged third-party open-source pull request bundle located in your current working directory (`r1/`).

## Audit Scope
Inspect ALL files in this snapshot:
- `01_decimal_gate_bypass.patch`
- `02_playbook07_enclosures_and_watchdog.patch`
- `PR_DRAFT.md`
- `repo_copy/` (including `CONTRIBUTING.md` if present, license, modified files, and test suite)
- `logs/` (verification logs)

## Required Checks (Be Adversarial & Exact)
1. **Patch Correctness & Edge Cases (Patch 1 — `verify_dual.py` JSON/rational gate):**
   - Does the patch truly reject JSON floats (`15.5000000000000001`), scientific notation, `NaN`/`Infinity`, booleans (`true`/`false`), duplicate JSON keys, Python-version-dependent `Fraction` strings (`"1_1/2"`, `"1/ 2"`), and exponent-DoS strings (`"1e999999999"`)?
   - Are there ANY remaining bypasses (e.g., nested duplicate keys, negative zero / `-0/1`, `"0/0"`, leading/trailing whitespace, non-ASCII digits like Arabic-Indic `١`, huge integers, invalid UTF-8, etc.)?
   - Does it falsely reject any valid integer or exact rational certificate already in the repository?
2. **Mathematical & Documentation Correctness (Patch 2 — Playbook 07 & `gates/README.md`):**
   - Check the interval product formula, the `log(1+t)` alternating/signed tail bound, the PSD vs PD leading-principal-minors fix, and the `lean_memwatch.sh` `--once` removal against the actual scripts in `repo_copy/`.
   - Verify EVERY mathematical claim in `02_playbook07_enclosures_and_watchdog.patch` and `PR_DRAFT.md` with exact algebra!
3. **Upstream Hygiene & Style Gate:**
   - Check `CONTRIBUTING.md`, `LICENSE`, commit hygiene, and `PR_DRAFT.md` for:
     - ZERO leaked local host paths (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`)
     - ZERO internal project/tracking jargon, IDs, or self-referential labels
     - ZERO em-dashes (`—`), ZERO stock filler, clean concise technical tone
     - Honest, exact claim scoping (no exaggeration)
     - Presence of the subtle disclosure footer if appropriate (or verify whether `PR_DRAFT.md` has it).

## Output Format
Write a concise structured verdict directly in your final response (do NOT attempt to write files — you are in read-only mode):
- **VERDICT:** `PASS` or `FAIL`
- **BLOCKING DEFECTS (P0/P1):** numbered list with exact file:line & minimal reproducer (or `NONE`)
- **NON-BLOCKING NOTES (P2):** brief list (or `NONE`)
- **EXACT CHECK TABLE:** concise pass/fail per check (1-3 above).
