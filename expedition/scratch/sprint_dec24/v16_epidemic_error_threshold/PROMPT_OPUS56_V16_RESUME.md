# Resume and Seal: Epidemic Spectral Thresholds, Quasispecies Error Catastrophe, and Autocatalytic Compartmentalization

A previous session already built almost the entire deliverable inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v16_epidemic_error_threshold/deliverable/`:
- `deliverable/lean/BioThreshold.lean`, `deliverable/lean/BioThreshold/{Basic,Bracket,Checker,Hypercycle,Immunize,Quasispecies,RAF,Shell,SIR,SIS,Spectral}.lean`, and `deliverable/lean/BioThreshold/Suite/{Contact,Cooperation,Epidemic,Selection}.lean` (plus `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`).
- `deliverable/bio_threshold_cert_checker.py`, `deliverable/verify_bio_threshold.py`, `deliverable/certificates.json`, and `deliverable/receipt.json` (3-mode parity already green with 20,581 exhaustive checks, 51 genuine accepted, 63 fault tags).

**CRITICAL: DO NOT rewrite or discard existing working files!** Inspect what is already built and finish only the remaining verification, prose, cleanup, and sealing steps.

## Environment Constraints
- Export on every shell command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4`
- NEVER run `pkill`, `killall`, or `leanchecker --help`.

## Remaining Steps to Complete & Seal
1. **Complete & Verify Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Check `deliverable/lean/` (including `Suite/*.lean` and `BioThreshold.lean` / `lakefile.lean`) to make sure all modules compile cleanly with zero warnings, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`.
   - Ensure `deliverable/lean/check.sh` exists and runs:
     - `lake build`
     - `leanchecker --fresh` (NEVER `--help`!) on the compiled modules
     - an exhaustive `#print axioms` check on EVERY declared `theorem` across `BioThreshold/*.lean` and `BioThreshold/Suite/*.lean`, confirming only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
   - Run `bash deliverable/lean/check.sh` once and save its full output to `deliverable/lean_replay.txt`. Verify exit code `0`, zero warnings, and record exact theorem counts (theory theorems vs certificate suite theorems).
2. **Confirm 3-Mode Python Parity & Hygiene:**
   - Confirm `verify_bio_threshold.py` and `bio_threshold_cert_checker.py` have `0` `ast.Assert` nodes, pure stdlib only, and pass all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) byte-identically with `0` bytes stderr, keeping `deliverable/receipt.json` up to date.
   - Confirm zero `.html` files exist anywhere in `deliverable/`.
3. **Write External Prose (`apros` Gate — Mandatory):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Write `deliverable/FINDINGS.md` (`<= 35` lines, crisp summary with exact theorem counts, Lean file/line anchors, exact rational witness numbers from `receipt.json`, honest boundaries, and `N0`/`N1` tags), `deliverable/README.md`, and `deliverable/EPIDEMIC_ERROR_THRESHOLD_REPORT.md`.
   - Enforce strict hygiene across ALL files in `deliverable/`: zero `/home/` paths, zero usernames, zero em-dashes (U+2014 `—`), zero internal tracking IDs (`V1`..`V20` word-boundary, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero model/vendor/CLI names, and honest `N0`/`N1` attribution (zero `N2` claims).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `EPIDEMIC_ERROR_THRESHOLD_REPORT.md` until ALL THREE pass with `0 failures, 0 warnings`.
4. **Clean & Seal `SHA256SUMS`:**
   - Remove `deliverable/lean/.lake/` and any `__pycache__/` or `.pyc` files from `deliverable/`.
   - Generate `deliverable/SHA256SUMS` covering every file inside `deliverable/` (sorted, relative paths, excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes 100% OK.
   - Output a brief final receipt with exact theorem counts, certificate counts, checksum count, and `apros` gate status.
