# VIBE-PKG-JUNGLEW-D16-UPGRADE: Exact R4 PR-Ready Upgrade Package for Jung-Lew Rigidity (#3657) Through d=16 + All-d Triple Theorem

## Primary Sources (Read Before Writing Any Code)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/ASTRA94_BATCH4_FULL_REPORT.md` (Section 13: Jung-Lew rigidity classification through d=16 + all-d triple theorem).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/verify_batch4_secondlook.py` (exact verification logic for Jung-Lew).
3. Inspect the current state of `Foundation-0/math0` PR #518 (or the corresponding study directory on `Foundation-0/math0` `main` via `gh pr view 518 --repo Foundation-0/math0` and `gh api` / shallow clone to `/dev/shm/math0_ref_518` so we know exact directory layout and conventions, NEVER pushing or opening a PR yet — this step builds the clean local R4 bundle for blinded audit first!).

## Mission
Build a complete, self-contained, PR-ready R4 verification bundle inside your working directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/junglew_d16_rigidity_upgrade/` containing:
1. **`verify_junglew_d16.py`** — Primary exact-arithmetic verifier (`int`, `fractions.Fraction`, `math.isqrt` ONLY — zero floats, zero bare `assert`s, zero external dependencies) proving every claim in the d<=16 classification AND the all-d triple theorem (including both primal and Gale formulations, exact rank witnesses, boundary/non-degeneracy checks, and explicit small-d counterexamples/obstructions where applicable).
2. **`independent_oracle.py`** — Zero-shared-code independent exact verifier recomputing the exact algebraic/rank/combinatorial certificates from scratch via an orthogonal mathematical route (e.g. direct Gram/determinant/exact-Gauss elimination or dual Gale-diagram verification, independent of `verify_junglew_d16.py`) and cross-checking full agreement.
3. **`mutate_junglew_d16.py`** — Semantic mutation test suite (`>= 25` genuine semantic mutants targeting rank bounds, boundary indices, Gale signs, triple-theorem conditions, and witness bindings) verifying 100% semantic kills (0 survivors, 0 crash-as-kill).
4. **`run_r4.py`** — Full R4 sealing runner supporting `--write` and `--check`:
   - 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on primary verifier, independent oracle, and mutation suite (byte-identical stdout, empty stderr).
   - Host-path hygiene scanner (0 `/home/` or `/Users/` paths, 0 internal track/ticket/model/CLI IDs).
   - Complete `SHA256SUMS.txt` generation and verification covering all bundle files (excluding `SHA256SUMS.txt` itself) + `R4_RECEIPT.json`.
5. **`README.md` & `STUDY_REPORT.md`** — Rigorous, publication-grade mathematical writeup (following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: Raz's voice, concise paragraphs, zero em/en dashes or spaced `--`, zero internal IDs like `LPI-*`/`ASTRA-*`/`OPUS-*`/`SOP-*`, zero host paths, zero `@`-mentions). Run:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md STUDY_REPORT.md`
   and confirm `0/0` failures!

## Hard Quality Gates
- Clean up any temporary clone in `/dev/shm/math0_ref_518` when done.
- Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
- Confirm `python3 -I -B run_r4.py --write` and `python3 -I -B run_r4.py --check` both exit `0`, and `sha256sum -c SHA256SUMS.txt` passes `100%`.
- Do NOT push branches or open a GitHub PR yet (blinded audit comes next).
- Write a concise `<= 25`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/JUNGLEW_D16_PKG_RECEIPT.md` summarizing: exact theorems proved, `d<=16` table/triple theorem digest, verifier & oracle pass counts, mutation kill score, `SHA256SUMS.txt` count & digest, `apros 0/0` status, `PYCACHE=0`, and recommended target path in `Foundation-0/math0`.
