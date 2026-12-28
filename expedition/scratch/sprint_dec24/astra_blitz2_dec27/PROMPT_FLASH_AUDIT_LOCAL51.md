# Task: Blinded Independent Technical & Prose Audit of `LOCAL51` Budnitz Excavation & Break-65/150 qLDPC Deliverable

You are an independent, adversarial technical auditor. Audit the candidate deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/`

## Strict Rules
- **READ-ONLY on source tree** — NEVER modify any file inside `local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/`. Copy to an isolated temp workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local51/` before building/running/testing, and clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local51/` (`chmod -R u+w` + `rm -rf`) after finishing.
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **Blinded review:** Do NOT mention any model, vendor, CLI, or tier name anywhere in the audit report.

## 7-Point Mandatory Audit Battery (Report PASS/FAIL on Each)
1. **Manifest & File Integrity:** Run `sha256sum -c SHA256SUMS` inside the source tree (must be 99/99 OK, zero extra/unverified files, zero `__pycache__`, zero `.o`/binaries). Run an explicit grep for `/home/`, `sprint_dec`, `local51`, `LOCAL51`, `LPI-`, `EXP-Q`, `SOP-`, `CS-`, `Track S`, `.html`, and `Co-Authored-By` across all staged files — report EVERY match (including lowercase internal workspace paths!).
2. **Clean Rebuild & Exact Verification:** In `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local51/`, run the full verification & replay scripts from scratch across `-I -B`, `-I -O -B`, and `-I -B -W error`. Confirm:
   - All 13 replayed codes including `[[990,110,22]]` (`w=6`, `53.78`, Unitary schema-compatible!),
   - New Break-65 `w=6` `[[6660,740,25]]` (`69.44444`) and cyclic product (`82.87277`),
   - New Break-150 `w=8` `[[6448,1616,26]]` (`169.41935`) and cyclic product (`171.90123`),
   - Exact CSS orthogonality (`H_X H_Z^T = 0`), exact rank/dimension `k`, exact weights `w`, and exact minimum-weight logical witnesses,
   - Budnitz 626-entry catalog & 5 independent audit checks.
3. **Adversarial Tamper & Negative Tests:** Verify flipping a single parity-check bit or witness coordinate triggers explicit exact-arithmetic verification failure (no vacuous passes, no bare `assert`s).
4. **Lean 4.37.1 Fresh Replay & Axiom Audit:** In the temp copy, run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` for EVERY Lean module (4 modules, 95 theorem declarations); confirm 0 `sorry`, 0 `axiom`, 0 Mathlib dependencies, exact theorem count, and clean `#print axioms`.
5. **Mathematical & Claims Honesty Check:** Compare every headline claim in `README.md` and docs against verified code and Lean proofs (confirm honest disclosure of `n > 1,600` limitation relative to the Unitary `n <= 1,000` schema and that only `[[990,110,22]]` among the Break-50 w=6 codes fits `n <= 1,000`).
6. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on ALL markdown files in the deliverable. Report exact `0 failures, 0 warnings` or list every violation.
7. **Ship-Readiness & Target Repo Recommendation:** Confirm exact canonical target repo/folder (`Foundation-0/math0`) AND confirm whether `[[990,110,22]]` (`w=6`, `53.78`) is ready for direct `unitaryfoundation/qldpc-challenge` PR submission.

## Output
Write a crisp, evidence-backed verdict (`<= 45 lines`, ending with `OVERALL VERDICT: PASS (7/7)` or `FAIL`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/AUDIT_FLASH_LOCAL51_VERDICT.md`
