# Task: Blinded Independent Technical & Prose Audit of `LOCAL44` MatMul + Bronze Dial Compute Multipliers Deliverable

You are an independent, adversarial technical auditor. Audit the candidate deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local44_compute_multipliers_matmul_dial/deliverable/`

## Strict Rules
- **READ-ONLY on source tree** — NEVER modify any file inside `local44_compute_multipliers_matmul_dial/deliverable/`. Copy to an isolated temp workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local44/` if running builds/tests, then `chmod -R u+w` and remove that temp workspace before exiting!
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **Blinded review:** Do NOT mention any model, vendor, CLI, or tier name anywhere in the audit report.

## 7-Point Mandatory Audit Battery (Report PASS/FAIL on Each)
1. **Manifest & File Integrity:** Run `sha256sum -c SHA256SUMS` inside the source tree (must be 100% OK, zero extra/unverified files, zero `__pycache__`, zero `/home/` paths or secrets).
2. **Clean Rebuild & Exact Tensor/Schedule Reproduction:** In `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local44/`, rebuild C++17 (if present) and run the full verification suite from scratch. Independently verify ALL exact bilinear MatMul circuits (`3x3` int 23/55, `2x4x4` int 26/81, `3x4x4` int 38/122, `4x4` int 49/155, `4x4` dyadic 48/200+4 halvings, `4x4` F2 47/177 & 47/166) AND all Bronze Dial / phyllotaxis bank-conflict simulator claims!
3. **Adversarial Tamper & Negative Tests:** Verify corrupting any factor tensor entry, sign, addition gate, or bank schedule triggers explicit verification failure (no vacuous passes, no bare `assert` under `-O`).
4. **Lean 4.37.1 Fresh Replay & Axiom Audit:** Run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` for EVERY Lean module; verify `import Init` only, zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib.
5. **Mathematical & Claims Honesty Check:** Compare every headline claim in `README.md` and docs against verified code/theorems (confirm novelty/scope honesty — clearly separating reproduced literature circuits vs newly improved addition counts/schedules, no overclaiming!).
6. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on ALL markdown files in `deliverable/` (`0` failures, `0` warnings; zero internal IDs, zero `/home/` paths, zero em dashes, zero `.html` links). Also grep for any lowercase internal study slugs (`local44`, `lpi`, `sprint_dec24`, `scratch/`).
7. **Ship-Readiness & Target Repo Recommendation:** Confirm exact canonical target repo/folder (e.g. `Moissanite-Labs/silikernels` or `Foundation-0/math0`) and list any blocker/advisory (or `NONE — READY TO SHIP`).

## Output
Write a crisp, evidence-backed verdict (`<= 45 lines`, ending with `OVERALL VERDICT: PASS (7/7)` or `FAIL`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local44_compute_multipliers_matmul_dial/AUDIT_FLASH_LOCAL44_VERDICT.md`
