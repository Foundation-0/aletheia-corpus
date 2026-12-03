# Brief: council-wc-opti-r4-r1 (Blinded External R1 Audit of `Foundation-0/wc-opti` Round 04 `@f2e79f536443`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.

## Target & Snapshot Hygiene
- Target: `$HOME/Projects/wc-opti/experiments/round_04_h4had16_bw16_nvfp4/` (at `main@f2e79f536443`, `isPrivate=true` verified, `1x H200` `$0.2345`, Arms A/B/C/D, `3/7 PROMOTE` / `4/7 FALSIFIED`).
- Also verify `0` diff lines against `experiments/round_01..03/`!
- Snapshot root: `$HOME/.cache/aletheia-snaps/wc_opti_r04_audit/r1/` (copy clean `experiments/round_04_h4had16_bw16_nvfp4/` + `experiments/INDEX.md` + `README.md`, excluding `__pycache__`, `.git`, any weights; `chmod -R a-w`; delete cleanly via `chmod -R u+w` + `rm -rf` + `rmdir` after verdict so `SNAP_GONE=1`).

## Blinded External Verification (`SOP-11`, Strict `H4` — ZERO Claude!)
1. Run blinded external audit via `scripts/ext_worker_run.py` using **`commandcode`** with **`deepseek-v4-pro`** (fail-closed `rc=2`, fallback `qwen`/`qwen4-max` ONLY if commandcode errors; **ZERO Claude** per H4; **ZERO model/vendor/tier/CLI names inside the audit prompt itself**!).
2. Instruct the external reviewer to ruthlessly audit:
   - `PREREGISTRATION.md` vs `results.json` vs `REPORT.md` vs `modal_raw.json` (any p-hacking, silent threshold drift, unlogged falsifications, mismatch between raw H200 JSON and `results.json`/`REPORT.md`).
   - `verify.py` & `test_round4.py` (strict JSON `type(x) is int`, zero bare `assert`s, tautology traps, `R5` negative controls actually hitting real verifiers, `U^T` vs `U` bug trap, `BW_16^int` vs `2Z^16+RM(1,4)` nearest-lattice decoder correctness & `z=10.1/14.2σ` stats, `Q_16` invariance check, `Sigma^{1/4}` vs `Sigma^{1/2}` held-out MSE fairness, `mxfp8` row-0 & steady NVML math, `3x -I` determinism).
   - Return structured findings classified strictly as `P0`, `P1`, `P2` with exact file/line references and explicit verdict (`PASS` iff `0 P0` and `0 P1`, else `REVISE`).
3. Independently run on the live repo (CPU-only, `nice -n 10`, ZERO local GPU):
   - `git -C "$HOME/Projects/wc-opti" status --short` (`clean`), confirm `0` edits to `round_01..03/`.
   - `3x -I -B` bit-identical check on `verify.py` & `test_round4.py`.
   - `aletheia mutate` kill-rate check on `verify.py`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-opti/experiments/round_04_h4had16_bw16_nvfp4" --safety-scan --include-host-hygiene --prereg-check` (`0` findings, `WEIGHTS=0`).
4. Save full critique to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_OPTI_R04_R1.md`, write authoritative audit report `$HOME/Projects/expedition/verification/reports/AUDIT_WC_OPTI_R04_R1.md`, append concise row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check --safety-scan --include-host-hygiene` on the report (`0` findings), and clean up snapshot (`SNAP_GONE=1`).

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `PASS`/`REVISE`, `P0|P1|P2` counts, exact P0/P1 bullet list if any, `mutate`/`3x -I`/`audit-check` receipts, report path + SHA-256, `SNAP_GONE=1`) and `swarm_wait(since=<head>)` in the SAME final turn.
