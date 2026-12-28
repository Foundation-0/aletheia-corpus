# Task: Blinded Independent Technical & Prose Audit of `LOCAL41` `SphereMap v4` Deliverable

You are an independent, adversarial technical auditor. Audit the candidate deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_spheremap_v4_nextgen/deliverable/`

## Strict Rules
- **READ-ONLY on source tree** — NEVER modify any file inside `local41_spheremap_v4_nextgen/deliverable/`. Copy to an isolated temp workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local41/` if running builds/tests, then `chmod -R u+w` and remove that temp workspace before exiting!
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **Blinded review:** Do NOT mention any model, vendor, CLI, or tier name anywhere in the audit report.

## 7-Point Mandatory Audit Battery (Report PASS/FAIL on Each)
1. **Manifest & File Integrity:** Run `sha256sum -c SHA256SUMS` inside the source tree (must be 100% OK, zero extra/unverified files, zero `__pycache__`, zero `/home/` paths or secrets).
2. **Clean Rebuild & Benchmark Reproduction:** In `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local41/`, run the full test & benchmark suite from scratch (`reproduce.sh` / Python / C++ if present). Independently verify all 480 held-out synthetic matrices (`SphereMap v3` `0.8066%` vs `v4 LUT-4` `0.6266%` `-22.3%` vs `v4 mixed 4` `0.5861%` `-27.3%` vs `v4 mixed 3` `2.2002%`) and all 9 CPU test groups.
3. **Adversarial Tamper & Negative Tests:** Verify corrupting codebooks / bit-streams / scales / inputs triggers explicit test failure (no vacuous passes, no bare `assert` under `-O`).
4. **Lean 4.37.1 Fresh Replay & Axiom Audit:** Run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` for EVERY Lean module; verify `import Init` only, `23` theorems, zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib.
5. **Mathematical & Claims Honesty Check:** Compare every headline claim in `README.md` and docs against verified code/theorems (confirm synthetic vs real-checkpoint scope is stated honestly, no overclaiming, zero internal lowercase workspace paths like `lpi...`/`local41` leaked into public docs!).
6. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on ALL markdown files in `deliverable/` (`0` failures, `0` warnings; zero internal IDs, zero `/home/` paths, zero em dashes, zero `.html` links). Also grep for any lowercase internal study slugs (`local41`, `lpi`, `sprint_dec24`, `scratch/`).
7. **Ship-Readiness & Target Repo Recommendation:** Confirm exact canonical target repo/folder (e.g. `Moissanite-Labs/holosphere` or `Moissanite-Labs/siliquant` or `Moissanite-Labs/weft-loom`) and list any blocker/advisory (or `NONE — READY TO SHIP`).

## Output
Write a crisp, evidence-backed verdict (`<= 45 lines`, ending with `OVERALL VERDICT: PASS (7/7)` or `FAIL`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_spheremap_v4_nextgen/AUDIT_FLASH_LOCAL41_VERDICT.md`
