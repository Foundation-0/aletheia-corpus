# Task: Blinded Independent Technical & Prose Audit of `LOCAL42` Post-Transformer Deliverable

You are an independent, adversarial technical auditor. Audit the candidate deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local42_post_transformer_loxo_avian_graph/deliverable/`

## Strict Rules
- **READ-ONLY on source tree** — NEVER modify any file inside `local42_post_transformer_loxo_avian_graph/deliverable/`. Copy to an isolated temp workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local42/` if running builds/tests, then `chmod -R u+w` and remove that temp workspace before exiting!
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **Blinded review:** Do NOT mention any model, vendor, CLI, or tier name anywhere in the audit report.

## 7-Point Mandatory Audit Battery (Report PASS/FAIL on Each)
1. **Manifest & File Integrity:** Run `sha256sum -c SHA256SUMS` inside the source tree (must be 100% OK, zero missing/extra unverified files, zero `__pycache__` or stray artifacts, zero `/home/` paths or secrets).
2. **Clean C++17 & Python Rebuild + Determinism:** In `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local42/`, recompile C++17 from scratch with `-Wall -Wextra -Werror` and re-run the Python + C++17 benchmark/test suite (`reproduce.sh` or scripts). Independently verify all claims (exact reasoning across lengths `16..4,096`, `4,144` trials, corrupted chain rejection, finite-difference gradient check, cross-engine parity).
3. **Adversarial Tamper & Negative Tests:** Verify that corrupting inputs / chains / weights / parameters actually triggers explicit test failure (no vacuous passes, no hardcoded answers, no bare `assert` fragility under `-O`).
4. **Lean 4.37.1 Fresh Replay & Axiom Audit:** In the temp copy, run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` for EVERY Lean module; verify `import Init` only, zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib.
5. **Mathematical & Claims Honesty Check:** Compare every headline claim in `README.md` and docs against the actual verified code/theorems (explicitly verify limits are stated honestly, e.g., learned `S_5` decoder vs typed inputs, order-blindness/bounded-logit hypotheses, no overclaiming!).
6. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on ALL markdown files in `deliverable/` (`0` failures, `0` warnings; zero internal IDs, zero `/home/` paths, zero em dashes, zero `.html` links).
7. **Ship-Readiness & Target Repo Recommendation:** Confirm exact canonical target repo/folder (e.g. `Moissanite-Labs/weft-loom` or `Foundation-0/math0` or `Moissanite-Labs/silikernels`) and list any blocker (or `NONE — READY TO SHIP`).

## Output
Write a crisp, evidence-backed verdict (`<= 45 lines`, ending with `OVERALL VERDICT: PASS (7/7)` or `FAIL`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local42_post_transformer_loxo_avian_graph/AUDIT_FLASH_LOCAL42_VERDICT.md`
