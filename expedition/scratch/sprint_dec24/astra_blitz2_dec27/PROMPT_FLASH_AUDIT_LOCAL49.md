# Task: Blinded Independent Technical & Prose Audit of `LOCAL49` FMM Oblique & Fast Matrix Multiplication Deliverable

You are an independent, adversarial technical auditor. Audit the candidate deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/deliverable/`

## Strict Rules
- **READ-ONLY on source tree** — NEVER modify any file inside `local49_fast_ultra_fmm_oblique_cross/deliverable/`. Copy to an isolated temp workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local49/` before building/running/testing, and clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local49/` (`chmod -R u+w` + `rm -rf`) after finishing.
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **Blinded review:** Do NOT mention any model, vendor, CLI, or tier name anywhere in the audit report.

## 7-Point Mandatory Audit Battery (Report PASS/FAIL on Each)
1. **Manifest & File Integrity:** Run `sha256sum -c SHA256SUMS` inside the source tree (must be 166/166 OK, zero extra/unverified files, zero `__pycache__`, zero `.o`/binaries). Run an explicit grep for `/home/`, `sprint_dec`, `local49`, `LOCAL49`, `LPI-`, `EXP-Q`, `SOP-`, `CS-`, `Track S`, `.html`, and `Co-Authored-By` across all staged files — report EVERY match (including lowercase internal workspace paths!).
2. **Clean Rebuild & Exact Identity Verification:** In `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local49/`, run the full test and exact verification suite from scratch across `-I -B`, `-I -O -B`, and `-I -B -W error`. Confirm all 8 exact improvements (Sym 4x4 rank 32 Z: 126 sums, F2: 118 XORs; Sym 4x4 rank 30 dyadic: 157 sums; Skew 4x4 rank 22 height 1; Binary 4x4x5 rank 60: 206 XORs; Int 2x6x8: 301 sums; Int 3x8x8: 485 sums; Oblique 9x11x11 max denom 16), all 58 oblique identities, all 117 reduced schedules, and the 7 mod-4 lifting obstructions reproduce cleanly.
3. **Adversarial Tamper & Negative Tests:** Verify corrupting a single coefficient or XOR term in the improved schemes triggers explicit exact-arithmetic verification failure (no vacuous passes, no bare `assert`s).
4. **Lean 4.37.1 Fresh Replay & Axiom Audit:** In the temp copy, run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` for EVERY Lean module (4 modules, 90 theorems); confirm 0 `sorry`, 0 `axiom`, 0 Mathlib dependencies, exact theorem count, and clean `#print axioms`.
5. **Mathematical & Claims Honesty Check:** Compare every headline claim in `README.md` and docs against verified code and Lean proofs (including honest citation of upstream Issue #37 and noting no general small-shape rank breakthrough was claimed).
6. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on ALL markdown files in the deliverable. Report exact `0 failures, 0 warnings` or list every violation.
7. **Ship-Readiness & Target Repo Recommendation:** Confirm exact canonical target repo/folder (e.g., `Foundation-0/math0` or `Moissanite-Labs/kernels`) and confirm whether the two staged upstream reader fixes should be logged in `UPSTREAM_PR_QUEUE.md` awaiting PI approval (`SOP-23`).

## Output
Write a crisp, evidence-backed verdict (`<= 45 lines`, ending with `OVERALL VERDICT: PASS (7/7)` or `FAIL`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/AUDIT_FLASH_LOCAL49_VERDICT.md`
