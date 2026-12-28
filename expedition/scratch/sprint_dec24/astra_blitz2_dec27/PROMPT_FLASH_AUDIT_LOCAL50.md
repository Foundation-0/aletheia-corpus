# Task: Blinded Independent Technical & Prose Audit of `LOCAL50` `CascadeElites` Deliverable

You are an independent, adversarial technical auditor. Audit the candidate deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/deliverable/`

## Strict Rules
- **READ-ONLY on source tree** — NEVER modify any file inside `local50_fast_ultra_openevolve_forge/deliverable/`. Copy to an isolated temp workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local50/` before building/running/testing, and clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local50/` (`chmod -R u+w` + `rm -rf`) after finishing.
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **Blinded review:** Do NOT mention any model, vendor, CLI, or tier name anywhere in the audit report.

## 7-Point Mandatory Audit Battery (Report PASS/FAIL on Each)
1. **Manifest & File Integrity:** Run `sha256sum -c SHA256SUMS` inside the source tree (must be 47/47 OK, zero extra/unverified files, zero `__pycache__`, zero `.o`/binaries). Run an explicit grep for `/home/`, `sprint_dec`, `local50`, `LOCAL50`, `LPI-`, `EXP-Q`, `SOP-`, `CS-`, `Track S`, `.html`, and `Co-Authored-By` across all staged files — report EVERY match (including lowercase internal workspace paths!).
2. **Clean Rebuild & Benchmark Reproduction:** In `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local50/`, run the full C++17 (`-Wall -Wextra -Werror` + ASan/UBSan) and Python test & benchmark suite from scratch. Confirm 32 paired seeds (3-bit `-10.73%` / `-29.40%`, 4-bit `-7.09%` / `-33.88%`, matrix circuit 177-addition minimum, Stage-1 savings `6,128,640` evals, Stage-2 reward-hacking quarantine) reproduce cleanly.
3. **Adversarial Tamper & Negative Tests:** Verify corrupting archive descriptors, proxy gates, or reward-hacking checks triggers explicit test failure (no vacuous passes, no bare `assert`s, `python3 -I -O -B` parity).
4. **Lean 4.37.1 Fresh Replay & Axiom Audit:** In the temp copy, run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` for EVERY Lean module; confirm 0 `sorry`, 0 `axiom`, 0 Mathlib dependencies, exact count (`19` zero-axiom theorems), and `#print axioms` clean.
5. **Mathematical & Claims Honesty Check:** Compare every headline claim in `README.md` and benchmark report against verified code and Lean proofs (confirm honest disclosure of synthetic quantization scope and proposal-rate tradeoff).
6. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on ALL markdown files in the deliverable. Report exact `0 failures, 0 warnings` or list every violation.
7. **Ship-Readiness & Target Repo Recommendation:** Confirm exact canonical target repo/folder (e.g., `Moissanite-Labs/weft-loom` or `Foundation-0/aletheia` / `siliconcordat`) and any hygiene scrub needed before PR creation.

## Output
Write a crisp, evidence-backed verdict (`<= 45 lines`, ending with `OVERALL VERDICT: PASS (7/7)` or `FAIL`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/AUDIT_FLASH_LOCAL50_VERDICT.md`
