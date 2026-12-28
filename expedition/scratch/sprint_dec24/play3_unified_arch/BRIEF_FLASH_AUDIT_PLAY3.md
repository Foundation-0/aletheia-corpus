# Brief: Independent Blinded 7-Gate Audit — Unified Adaptive-Depth & Exact Graph Memory Pilot

**CRITICAL VIBE TOOL RULE:** NEVER call `self.wait`; run synchronous bash commands only.

You are performing an independent, adversarial, read-only, CPU-only pre-PR audit of a candidate research pilot package. Do NOT modify any file inside `deliverable/` or `PR_BODY.md`, and do NOT push or open any PR.

## Candidate Artifacts to Audit
- Deliverable root: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/deliverable/`
- Proposed PR body: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/PR_BODY.md`
- Target org repo & path: `Moissanite-Labs/weft-loom` -> `experiments/typed-graph-depth-2026-12/`

## Output Verdict Report
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/BLINDED_AUDIT_PLAY3.md`

## Mandatory 7-Gate Audit Checklist (run with `PYTHONDONTWRITEBYTECODE=1`)
1. **Manifest, Weight Hygiene & Cleanliness:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` and verify 100% OK, plus census that every file on disk (except `SHA256SUMS` itself) is covered, with **0** weight files (`.safetensors`, `.bin`, `.pt`, `.pth`, `.gguf`, `.npz`), **0** `__pycache__`/`.pyc`, **0** symlinks, and reasonable total repo size (`du -sh deliverable/`).
2. **Leak, Secret, Host-Path & Internal-ID Scan:**
   - Recursively grep `deliverable/` and `PR_BODY.md` for `/home/`, `shahid`, secrets (`hf_`, `ghp_`, `sk-`, `AIza`), em dashes (`—`), and internal tracking IDs (`Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `GPU_STRIKE`, `LPI-`, `PLAY1`, `PLAY2`, `PLAY3`, `ASTRA`, `#45`). Flag any real public hit as **R1 blocker** (verify context of any hit carefully!).
3. **Prose Gate (`verify_apros_gate.py --dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on:
     - `deliverable/README.md`
     - `deliverable/RESULTS.md`
     - `deliverable/M1_MAX_CONVERGENCE_DIRECTIVE.md`
     - `PR_BODY.md`
   - Require `0` errors and `0` warnings on every single file.
4. **Exact Numerical, Scorecard & Telemetry Reconciliation:**
   - Cross-check EVERY claimed metric in `deliverable/README.md`, `deliverable/RESULTS.md`, `deliverable/M1_MAX_CONVERGENCE_DIRECTIVE.md`, and `PR_BODY.md` directly against primary JSON receipts in `deliverable/results/` (`scorecard.json`, `corridor.json`, `replay.json`, NVML traces, etc.).
   - Verify the preregistered scorecard (`5 PASS, 2 PARTIAL, 1 KILLED`) is reported honestly with ZERO cherry-picking, ZERO suppressed negative results, and exact verbatim uncontrolled-laptop energy disclaimer (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
   - Verify all 20 primary NVML windows meet `99.9–100.1 Hz` and `max_gap_ms < 50 ms`, and that GPU teardown receipts confirm `0` bytes allocated / `< 50 MiB` post-exit.
5. **Code Security & Python R4 Parity (CPU-Only):**
   - Check `deliverable/src/` for bare `assert`s in production/library code, hardcoded host paths, silent exception swallowing, or fake mocks masquerading as real results.
   - Run ALL CPU unit/verifier tests in `deliverable/tests/` under ALL THREE Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, using `$HOME/.venvs/aletheia-gpu/bin/python3` if numpy/torch are imported, with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) without leaving `__pycache__` behind!
6. **Honest Scope & Counterexample Verification:**
   - Verify the `weft#565` 3-edge cycle counterexample, the `kernels#64` `202/202` LUT4 table F1/N1 finding, the `weft-loom#63` 38-setting zonotope check, the `math0#378` Walsh unimodularity check, and the self-disclosed limitations (typed input routing, high random-route dispatch `133/144`, unisolated 96-token prefill cost) are clearly stated and mathematically valid.
7. **Final Verdict:**
   - Output `VERDICT: PASS` (ONLY if `R1=0` and `R2=0`) or `VERDICT: FAIL` with exact `file:line` fixes for every R1/R2/R3 item.
