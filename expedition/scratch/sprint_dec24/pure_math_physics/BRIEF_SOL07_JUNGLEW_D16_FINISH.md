# SOL-07 · Complete & Seal Jung-Lew Rigidity (#3657) Through d=16 + All-d Triple Theorem Bundle

## Context
Continue cleanly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/junglew_d16_rigidity_upgrade/`, where `verify_junglew_d16.py` (`40 KB`) and `junglew_d16_certificates.json` (`2.3 KB`) are already drafted.
Primary reference (read Section 13 + relevant oracle code directly; do NOT launch open-ended searches in `/tmp`!):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md` (Section 13: Jung-Lew rigidity through `d=16` + all-`d` triple theorem)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/verify_batch4_secondlook.py`

## Mission (Enforce ALL 5 Hardened R4 Rules From Step 1!)
1. **Audit & finalize `verify_junglew_d16.py`:** Exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY; zero floats, zero bare `assert`s, zero external dependencies). Strictly READ-ONLY in default / `--check` mode (NEVER writes/touches certificates unless `--write` is passed; rejects `{}`/`null`/tampered certificates!). Ensure runtime is crisp (seconds, not minutes).
2. **Write `independent_oracle.py`:** Genuinely independent zero-shared-code exact verifier independently recomputing the Jung-Lew rigidity bounds through `d=16` and the all-`d` triple theorem algebraic identities from scratch (no copying helpers from `verify_junglew_d16.py`, no trusting precomputed fields).
3. **Write `mutate_junglew_d16.py`:** `>= 25` genuine semantic mathematical/logic mutations (NEVER editing assertions! Every mutant must alter underlying mathematical coefficients, dimensions, Gale/primal linear algebra, or certificate entries) + explicit crash-classifier controls confirming unexpected exceptions (`RuntimeError`, `TypeError`, `KeyError`, `ZeroDivisionError`, etc.) NEVER count as semantic kills (`crash_as_kill` computed dynamically = `0`!).
4. **Write `run_r4.py`** supporting `--write` and `--check`:
   - **`--check` MUST be 100% READ-ONLY** (zero mtime/SHA changes to any file, certificate, receipt, or `SHA256SUMS.txt`; works cleanly on a genuine `chmod -R a-w` `0444/0555` read-only tree!).
   - Enforces byte-identical stdout and empty stderr across `-I -B`, `-I -O -B`, and `-I -B -W error` on primary verifier, independent oracle, and mutation suite.
   - Enforces COMPLETE file inventory coverage in `SHA256SUMS.txt` (every file in the directory except `SHA256SUMS.txt` itself) + strict canonical non-null `R4_RECEIPT.json`.
   - Includes a real host-path (`/home/`, `/Users/`, `/tmp/`, drive/UNC paths) and internal-ID (`LPI-`, `ASTRA-`, `OPUS-`, `VIBE-`, `SOL-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) hygiene scanner + refusal tests (making temp copies writable if invoked from a `0444` tree!).
5. **Write `README.md` & `STUDY_REPORT.md`:** Concise, honest mathematical prose following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions, honest scope separating finite `d <= 16` verifications from the all-`d` theorem). Confirm:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md STUDY_REPORT.md`
   exits 0 with **`0` failures, `0` warnings**!
6. **Seal & Verify (Under `PYTHONDONTWRITEBYTECODE=1`):**
   - `python3 -I -B run_r4.py --write` -> exit 0
   - `python3 -I -B run_r4.py --check`, `-O -B`, `-W error` -> ALL exit 0, byte-identical stdout, empty stderr, ZERO file/mtime/SHA changes!
   - Test `--check` on a real `chmod -R a-w` read-only temp copy (then `chmod -R u+w && rm -rf` the temp copy!).
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK.
   - `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - Do NOT push branches or open a PR yet (blinded cross-family audit comes next).
7. Write a concise `<= 22`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/JUNGLEW_D16_PKG_RECEIPT.md`.
