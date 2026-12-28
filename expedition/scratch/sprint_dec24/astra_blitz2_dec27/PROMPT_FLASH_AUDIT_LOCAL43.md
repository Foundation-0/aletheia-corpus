# Task: Blinded Independent Technical & Prose Audit of `LOCAL43` Cartridges/Trace/HKV Deliverable

You are an independent, adversarial technical auditor. Audit the candidate deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local43_cartridges_trace_hkv_engine/deliverable/`

## Strict Rules
- **READ-ONLY on source tree** — NEVER modify any file inside `local43_cartridges_trace_hkv_engine/deliverable/`. Copy to an isolated temp workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local43/` if running builds/tests, then `chmod -R u+w` and remove that temp workspace before exiting!
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **Blinded review:** Do NOT mention any model, vendor, CLI, or tier name anywhere in the audit report.

## 7-Point Mandatory Audit Battery (Report PASS/FAIL on Each)
1. **Manifest & File Integrity:** Run `sha256sum -c SHA256SUMS` inside the source tree (must be 100% OK, zero extra/unverified files, zero `__pycache__`, zero `/home/` paths or secrets).
2. **Clean C++17 (with ASan/UBSan) & Python Rebuild + Determinism:** In `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local43/`, rebuild from scratch and run the full test/benchmark suite (`reproduce.sh` or scripts). Independently verify all 21/21 tests, cartridge dense reconstruction error (`< 6e-16`), and exact rational KV verification (`51,186` rows across 13 layouts).
3. **Adversarial Tamper & Negative Tests:** Verify corrupting cartridges / traces / KV rows triggers explicit rejection (no vacuous passes, no bare `assert` under `-O`).
4. **Lean 4.37.1 Fresh Replay & Axiom Audit:** Run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` for EVERY Lean module; verify `import Init` only, zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib.
5. **Mathematical & Claims Honesty Check:** Compare every headline claim in `README.md` and derivations against verified code/theorems (verify synthetic vs production scope is stated honestly, no overclaiming).
6. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on ALL markdown files in `deliverable/` (`0` failures, `0` warnings; zero internal IDs, zero `/home/` paths, zero em dashes, zero `.html` links).
7. **Ship-Readiness & Target Repo Recommendation:** Confirm exact canonical target repo/folder (e.g., `Moissanite-Labs/weft-loom` or `Moissanite-Labs/silisense`) and list any blocker (or `NONE — READY TO SHIP`).

## Output
Write a crisp, evidence-backed verdict (`<= 45 lines`, ending with `OVERALL VERDICT: PASS (7/7)` or `FAIL`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local43_cartridges_trace_hkv_engine/AUDIT_FLASH_LOCAL43_VERDICT.md`
