# Brief: council-wc-opti-r4-r2 (Blinded External R2 Audit of `Foundation-0/wc-opti` Round 04 `@ec0ba764ecfa` — Cross-Architecture Verification)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.

## Target & Snapshot Hygiene
- Target: `$HOME/Projects/wc-opti/experiments/round_04_h4had16_bw16_nvfp4/` (`main@ec0ba764ecfa`, `isPrivate=true` verified, `0` diff on `PREREGISTRATION.md`/`modal_raw.json`/`round_01..03/`).
- R1 report for closure verification (do NOT inject into blinded prompt!): `$HOME/Projects/expedition/verification/reports/AUDIT_WC_OPTI_R04_R1.md` (`0 P0 | 3 P1 | 6 P2`).
- Snapshot root: `$HOME/.cache/aletheia-snaps/wc_opti_r04_audit/r2/` (copy clean `experiments/round_04_h4had16_bw16_nvfp4/` + `experiments/INDEX.md` + `README.md`, excluding `__pycache__`, `.git`, any weights; `chmod -R a-w`; delete cleanly post-verdict so `SNAP_GONE=1`).

## Blinded External Verification (`SOP-11`, Strict `H4` — ZERO Claude!)
1. Run blinded external R2 audit via `scripts/ext_worker_run.py` using **`qwen`** with **`qwen4-max`** (different model family from R1; fail-closed `rc=2`, fallback `commandcode`/`deepseek-v4-pro` ONLY if qwen fails; **ZERO Claude** per H4; **ZERO model/vendor/tier/CLI names inside the audit prompt itself**!).
2. Instruct the external reviewer to perform a fresh ruthless blinded audit of `PREREGISTRATION.md`, `modal_round4_h200.py`, `results.json`, `modal_raw.json`, `verify.py`, `test_round4.py`, `REPORT.md`, `INDEX.md`, `README.md` — scrutinizing `G3 <= 1e-5` dual failure disclosure, `verify_arm_b` bounds/Parseval/grid/scope honesty, `verify_report_parity` Table `0..6` + prose assertions, strict JSON (`-0.0`, `type(x) is int`), R5 negative controls, and exact H200 payload immutability. Return `P0`/`P1`/`P2` + verdict (`PASS` iff `0 P0` and `0 P1`, else `REVISE`).
3. Independently verify on the live repo (CPU-only, `nice -n 10`, ZERO local GPU):
   - `git -C "$HOME/Projects/wc-opti" status --short` (`clean`), `0` diff on `PREREGISTRATION.md`, `modal_raw.json`, `round_01..03/`.
   - `3x -I -B` bit-identical on `verify.py` & `test_round4.py` + `--cpu-selftest` + `22` repo pytest PASS.
   - `aletheia mutate --max-mutants 0` on `verify.py`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-opti/experiments/round_04_h4had16_bw16_nvfp4" --safety-scan --include-host-hygiene --prereg-check --plan-commit 8d0bf72f3fe7 --data-commit ec0ba764ecfa` (`0` findings, `WEIGHTS=0`).
4. Verify R1 closure (`3/3 P1 + 6/6 P2`), save blinded critique to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_OPTI_R04_R2.md`, write `$HOME/Projects/expedition/verification/reports/AUDIT_WC_OPTI_R04_R2.md`, append row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check --safety-scan --include-host-hygiene` on the report (`0` findings), and clean up snapshot (`SNAP_GONE=1`).

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `PASS`/`REVISE`, `P0|P1|P2`, R1 `3/3 P1 + 6/6 P2` closure status, `mutate`/`3x -I`/`audit-check` receipts, report path + SHA-256, `SNAP_GONE=1`) and `swarm_wait(since=<head>)` in the SAME final turn.
