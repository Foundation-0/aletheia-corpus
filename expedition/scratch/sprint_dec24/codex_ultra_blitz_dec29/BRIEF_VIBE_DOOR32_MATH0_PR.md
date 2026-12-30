# Vibe Task — Ship Door 32 Quantum Clifford+T Circuit World Records & Algebraic Certificates PR to `Foundation-0/math0`

**Model:** `vibe mistral-5-0-flash`
**Target repo:** `Foundation-0/math0` (local checkout `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0` — use a clean temporary `git worktree` under `/tmp/math0-tcount-records` and REMOVE it cleanly afterward!)
**Target receipt:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door32_quantum_tcount_records/MATH0_DOOR32_TCOUNT_PR_RECEIPT.md`

## Mission
Open a clean, build-in-public PR on `Foundation-0/math0` under `studies/clifford-t-original-width/` shipping our verified original-width Clifford+T circuits (8 improvements over comparable public counts on `meamy/feynman` benchmarks, highlighted by `adder_8` 153 -> 79 T [-48.4%], `qcla_adder_10` 131 -> 79 T [-39.7%], `qcla_com_7` 86 -> 67 T [-22.1%], `qcla_mod_7` 202 -> 187 T, plus `ham15-med`, `ham15-low`, `csla_mux_3`, `mod_mult_55`), algebraic lower-bound / CCZ cycle certificates, and both independent exact unitary verifiers.

## Required Procedure & Hygiene
1. First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`!
2. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door32_quantum_tcount_records/` (`DOOR32_QUANTUM_TCOUNT_RECORDS_REPORT.md`, `PRIOR_ART.md`, `ARTIFACTS.md`, `verify_door32_tcount.py`, `synthesize.py`, `independent.py`, `pathcheck.py`, `circuits/`, `other/`, `field/`, `hwb/`, `algebra/`, `reference/`, `literature/`).
3. Copy all source code, circuits, algebraic certificates, reference benchmark snapshots, and prior-art tables into `/tmp/math0-tcount-records/studies/clifford-t-original-width/` (exclude logs `*.log`, `__pycache__`, and large downloaded PDFs if any — keep text/TSV/code/QASM/QC/JSON!).
4. **Clean ALL internal IDs & host paths:** ZERO `Door 32`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `CLOUD-U*`, `EXP-Q*`, or `/home/<user>` paths anywhere in committed filenames, comments, prose, README, or PR body! Rename `verify_door32_tcount.py` -> `verify_tcount.py` cleanly if needed and update imports/docs.
5. **Re-run R4 3/3 verification INSIDE `/tmp/math0-tcount-records/studies/clifford-t-original-width/`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` using `CUDA_VISIBLE_DEVICES=""`) and confirm 3/3 PASS with byte-identical outputs!
6. Write a fresh, crisp `README.md` (and clean `PRIOR_ART.md` if needed) in Raz's voice (`apros`) and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md` and the PR body — MUST return `0` failures and `0` warnings!
7. Push branch `feat/clifford-t-original-width-records` and open the PR on `Foundation-0/math0`.
8. Cleanly remove `/tmp/math0-tcount-records` (`git worktree remove --force /tmp/math0-tcount-records`) and verify `git worktree list` is clean.
9. Write compact receipt `MATH0_DOOR32_TCOUNT_PR_RECEIPT.md` with PR URL, commit SHA, R4 3/3 re-verification results, `apros` 0/0 results, hygiene check, and clean worktree confirmation.
