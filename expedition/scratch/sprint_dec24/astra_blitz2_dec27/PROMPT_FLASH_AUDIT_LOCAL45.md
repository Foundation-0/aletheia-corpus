# Task: Blinded Independent Technical & Prose Audit of `LOCAL45` Deliverable (`EquiQuant`, `ClockGate`, `Anti-Flip`, `TensorInterp-IR`)

You are an independent, adversarial technical auditor. Audit the candidate deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local45_ultra_equiquant_clockgate_blood_ir/deliverable/`

## Strict Rules
- **READ-ONLY on source tree** — NEVER modify any file inside `local45_ultra_equiquant_clockgate_blood_ir/deliverable/`. Copy to an isolated temp workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local45/` before building/running/testing, and clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local45/` (`chmod -R u+w` + `rm -rf`) after finishing.
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **Blinded review:** Do NOT mention any model, vendor, CLI, or tier name anywhere in the audit report.

## 7-Point Mandatory Audit Battery (Report PASS/FAIL on Each)
1. **Manifest & File Integrity:** Run `sha256sum -c SHA256SUMS` inside the source tree (must be 100% OK, zero extra/unverified files, zero `__pycache__`, zero `.o`/binaries). Verify no `/home/` paths, secrets, or internal workspace IDs (`Track S*`, `EXP-Q*`, `LPI-*`, `LOCAL45`, `local45_...`, `SOP-*`, `CS-*`) leak in any staged markdown, code, or comments (note any lowercase internal path/prefix leaks!).
2. **Clean Rebuild & Benchmark Reproduction:** In `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local45/`, run the full C++17 (`-Wall -Wextra -Werror`) and Python test & benchmark suite from scratch (`reproduce` / test scripts). Confirm `ClockGate` (15,840 sequences, 0 flips for L1 & Fisher-Rao), `EquiQuant` / `Anti-Flip` (32/32 across 5/4/3/2 bits + 597 held-out digits), and `TensorInterp-IR` (1,355/1,355 rejected edits) match reported numbers cleanly.
3. **Adversarial Tamper & Negative Tests:** Verify corrupting weights, gains, LUT entries, quantization codes, or decision margins triggers explicit verifier / test failure (no vacuous passes, no bare `assert`s, `python3 -I -O -B` parity).
4. **Lean 4.37.1 Fresh Replay & Axiom Audit:** In the temp copy, run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v DecisionBounds` (and every other Lean module present); confirm 0 `sorry`, 0 `axiom`, 0 Mathlib dependencies, and exact count of zero-axiom theorem declarations.
5. **Mathematical & Claims Honesty Check:** Compare every headline claim in `README.md` and supporting docs against verified code and Lean proofs (confirm exact scope, synthetic/benchmark vs production-LLM boundaries, no overclaiming).
6. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on ALL markdown files in the deliverable. Report exact `0 failures, 0 warnings` or list every violation (including any lowercase workspace path leaks).
7. **Ship-Readiness & Target Repo Recommendation:** Confirm exact canonical target repo/folder (e.g., `Moissanite-Labs/weft-loom`, `Moissanite-Labs/holosphere`, or `Foundation-0/math0`) and any tiny hygiene scrub required before PR creation.

## Output
Write a crisp, evidence-backed verdict (`<= 45 lines`, ending with `OVERALL VERDICT: PASS (7/7)` or `FAIL`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local45_ultra_equiquant_clockgate_blood_ir/AUDIT_FLASH_LOCAL45_VERDICT.md`
