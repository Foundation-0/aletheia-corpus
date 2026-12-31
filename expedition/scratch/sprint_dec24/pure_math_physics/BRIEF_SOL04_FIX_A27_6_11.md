# SOL-04 · Complete Hardening of a27_6_11_exact_record Against Blinded Audit (P0:1, P1:8, P2:4)

## Primary Audit Report (Read Every Single Line Before Editing)
Read:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_A27_6_11_VERDICT.md`

## Working Tree
All edits happen directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/a27_6_11_exact_record/`.

## Mission
Resolve EVERY SINGLE finding in `AUDIT_A27_6_11_VERDICT.md` (`P0.1`, all 8 P1s `P1.1..P1.8`, and all 4 P2s) cleanly and structurally, keeping all 7 verified mathematical and Lean strengths intact:
1. **P0.1 (Strictly read-only `--check`):** Make certificate generation a pure function returning canonical bytes. In default and `--check` modes, NEVER write/open `a27_6_11_certificates.json` with `"wb"` — compare recomputed canonical bytes strictly against the pre-existing file on disk and fail if corrupted or missing! Only `--write` creates/updates the certificate, receipt, and `SHA256SUMS.txt`. Add an explicit test/probe confirming corrupted `{}` certificate causes `--check` to FAIL without repairing it!
2. **P1.1 .. P1.8 (All 8 material defects):**
   - `P1.1`: Either add genuine exact machine verification of the target Johnson PSD reduction in `verify_a27_6_11.py` (and `independent_checks.py`), OR scope the prose strictly to what is machine-verified (prefer adding the exact rational PSD / Gram / Hahn verification!).
   - `P1.2`: Make `independent_checks.py` genuinely independent and state its exact scope/independence honestly.
   - `P1.3` & `P1.4`: Replace the 18 assertion-editing mutations in `mutate_a27_6_11.py` with genuine mathematical/logic mutations, AND ensure unexpected exceptions (`ZeroDivisionError`, `TypeError`, `KeyError`, `RuntimeError`, etc.) are NEVER classified as semantic kills (`0` crash-as-kill!).
   - `P1.5`: Enforce complete bundle file-inventory coverage in `SHA256SUMS.txt` (including every file in the directory except `SHA256SUMS.txt` itself) and strict canonical receipt verification (`isinstance(data, dict)` + canonical field/hash validation).
   - `P1.6`: Add a real host-path (`/home/`, `/Users/`) and internal-ID (`LPI-`, `ASTRA-`, `OPUS-`, `SOL-`, `VIBE-`, `SOP-`, `EXP-Q`, `Track S`) rejection gate in `run_r4.py` + refusal tests for it.
   - `P1.7`: Fix the prior-art comparison and historical attribution in `MANUSCRIPT.md` and `README.md` with 100% factual accuracy (follow Law 4 honest novelty accounting — zero unsupported attribution!).
   - `P1.8`: Bind all certificate parameters strictly to the verified theorem statements and checks (reject tampered parameter values in `a27_6_11_certificates.json`).
3. **P2.1 .. P2.4:** Fix all 4 minor defects cleanly.
4. **Preserve Lean 4 integrity:** Keep `A27_6_11.lean` 100% zero-Mathlib, zero-`sorry`, zero-`axiom`, zero-`native_decide`, kernel-checked cleanly (`lean A27_6_11.lean` RC=0 + fresh `Lean.Replay` clean).

## Final Sealing & Quality Gates (ALL Mandatory Under `PYTHONDONTWRITEBYTECODE=1`)
1. `python3 -I -B run_r4.py --write` -> exit 0
2. `python3 -I -B run_r4.py --check` -> exit 0 (verify mtime/SHA of certificate & receipt unchanged!)
3. `python3 -I -O -B run_r4.py --check` -> exit 0
4. `python3 -I -B -W error run_r4.py --check` -> exit 0
   (Confirm byte-identical stdout across all 3 modes and empty stderr!)
5. `sha256sum -c SHA256SUMS.txt` -> 100% OK covering complete inventory.
6. `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict MANUSCRIPT.md README.md` -> **`0` failures, `0` warnings**! (Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions).
7. Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
8. Do NOT push to GitHub or open a PR yet (blinded R2 audit comes next).
9. Write a concise `<= 30`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL04_FIX_A27_6_11_RECEIPT.md` mapping P0.1, P1.1..P1.8, and P2.1..P2.4 to exact `file:line`, plus exact R4 summary, Lean kernel check status, mutation kill counts, `SHA256SUMS.txt` count/digest, `apros 0/0`, and `PYCACHE=0`.
