# VIBE-PKG-JUNGLEW-D16-FINISH · Complete & Seal Jung-Lew Rigidity (#3657) Through d=16 + All-d Triple Theorem Bundle

## Context
You are continuing inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/junglew_d16_rigidity_upgrade/`, where `verify_junglew_d16.py` (36 KB) has already been drafted.
Primary reference (read relevant Section 13 & verifier if needed):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md` (Section 13)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/verify_batch4_secondlook.py`

## Mission
1. Verify and test the existing `verify_junglew_d16.py` under all three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) — ensure zero floats, zero bare `assert`s, zero circular checks, and strictly read-only default/`--check` execution (NEVER overwrite certificates unless explicit `--write` is passed!).
2. Write **`independent_oracle.py`** — genuinely independent zero-shared-code exact integer/rational oracle (orthogonal elimination/Gale/primal computation, zero floats, zero bare `assert`s) confirming every theorem in the `d<=16` classification and the all-`d` triple theorem.
3. Write **`mutate_junglew_d16.py`** — `>= 25` genuine semantic mathematical/logic mutations (NEVER editing assertions! Every mutant must alter underlying mathematical logic, bounds, signs, ranks, or certificate bindings). Strictly exclude unexpected exceptions (`RuntimeError`, `TypeError`, `KeyError`, `ZeroDivisionError`, `AttributeError`, `NameError`, `SyntaxError`) from counting as semantic kills (`0` crash-as-kill!).
4. Write **`run_r4.py`** supporting `--write` and `--check`:
   - `--check` MUST be 100% READ-ONLY (never write/modify certificates, receipts, or `SHA256SUMS.txt` during `--check`; fail cleanly if any certificate or receipt is corrupted or `null`!).
   - Enforces byte-identical stdout and empty stderr across `-I -B`, `-I -O -B`, `-I -B -W error` for primary verifier, independent oracle, and mutation suite.
   - Enforces COMPLETE bundle file inventory coverage in `SHA256SUMS.txt` (every file in the directory except `SHA256SUMS.txt` itself) and strict non-null canonical `R4_RECEIPT.json` validation.
   - Includes a real host-path (`/home/`, `/Users/`) and internal-ID (`LPI-`, `ASTRA-`, `OPUS-`, `VIBE-`, `SOL-`, `SOP-`, `EXP-Q`) cleanliness scanner + refusal tests.
5. Write **`README.md` & `STUDY_REPORT.md`** — concise, mathematically exact, following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Raz's voice, zero em/en dashes or spaced `--`, zero internal IDs, zero `/home/` paths, zero `@`-mentions, exact scope honesty matching code 100%).
   Run: `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md STUDY_REPORT.md` -> **`0` failures, `0` warnings**!
6. Seal and verify:
   - `python3 -I -B run_r4.py --write` -> exit 0
   - `python3 -I -B run_r4.py --check` -> exit 0 (verify cert/receipt mtimes unchanged!)
   - `python3 -I -O -B run_r4.py --check` -> exit 0
   - `python3 -I -B -W error run_r4.py --check` -> exit 0
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK
   - Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
   - Do NOT push branches or open any GitHub PR yet.
7. Write a concise `<= 25`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/JUNGLEW_D16_PKG_RECEIPT.md`.
