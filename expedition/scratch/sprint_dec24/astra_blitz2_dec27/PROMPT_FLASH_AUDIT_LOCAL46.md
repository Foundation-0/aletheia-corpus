# Task: Blinded Independent Technical & Prose Audit of `LOCAL46` `Meridian` End-to-End Learnable Graph-Bridge Deliverable

You are an independent, adversarial technical auditor. Audit the candidate deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local46_ultra_meridian_e2e_bridge/deliverable/`

## Strict Rules
- **READ-ONLY on source tree** — NEVER modify any file inside `local46_ultra_meridian_e2e_bridge/deliverable/`. Copy to an isolated temp workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local46/` before building/running/testing, and clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local46/` (`chmod -R u+w` + `rm -rf`) after finishing.
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **Blinded review:** Do NOT mention any model, vendor, CLI, or tier name anywhere in the audit report.

## 7-Point Mandatory Audit Battery (Report PASS/FAIL on Each)
1. **Manifest & File Integrity:** Run `sha256sum -c SHA256SUMS` inside the source tree (must be 100% OK across all 150 entries, zero extra/unverified files, zero `__pycache__`, zero `.o`/binaries). Run an explicit grep for `/home/`, `sprint_dec`, `local46`, `LOCAL46`, `LPI-`, `EXP-Q`, `SOP-`, `CS-`, `Track S`, `.html`, and `Co-Authored-By` across all staged files — report EVERY match (including lowercase internal workspace paths!).
2. **Clean Rebuild & Benchmark Reproduction:** In `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local46/`, run `reproduce.sh` (or C++17 strict `-Wall -Wextra -Werror` + ASan/UBSan + Python training/eval/quantization tests) from scratch. Verify 8,000/8,000 OOD accuracy at `L=2,048` for Full, Guarded 3-bit (`2.60 bpw`), and Guarded 4-bit (`3.63 bpw`) vs Attention (`344/8,000`) and Uniform 3/4-bit, finite-difference gradient check (`<= 3e-9`), and C++17 throughput.
3. **Adversarial Tamper & Negative Tests:** Verify corrupting router/bridge weights, guarded scales, or codebooks triggers explicit test/check failure (no vacuous passes, no bare `assert`s, `python3 -I -O -B` parity).
4. **Lean 4.37.1 Fresh Replay & Axiom Audit:** In the temp copy, run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` for EVERY Lean module present; verify 0 `sorry`, 0 `axiom`, 0 Mathlib dependencies, exact theorem count (`143`), and verify `#print axioms` has no `sorryAx`/custom axioms.
5. **Mathematical & Claims Honesty Check:** Compare every headline claim in `README.md` and `SPECIFICATION.md` against verified code and Lean proofs (confirm exact scope boundaries: synthetic/algorithmic benchmarks vs production LLM pretraining).
6. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on ALL markdown files in the deliverable. Report exact `0 failures, 0 warnings` or list every violation.
7. **Ship-Readiness & Target Repo Recommendation:** Confirm exact canonical target repo/folder (e.g., `Moissanite-Labs/weft-loom` under `experiments/meridian-e2e-graph-bridge/` or sibling repo) and any hygiene scrub needed before PR creation.

## Output
Write a crisp, evidence-backed verdict (`<= 45 lines`, ending with `OVERALL VERDICT: PASS (7/7)` or `FAIL`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local46_ultra_meridian_e2e_bridge/AUDIT_FLASH_LOCAL46_VERDICT.md`
