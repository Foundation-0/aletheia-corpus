# Brief: `sgq4-stage1-exec` — `EXP-SGQ4-V1` Stage-1 Live H200 LoRA / Rejection-SFT & Held-Out `test_pure_init` Eval

## Role & Rules
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (strictly `<=120L` slices, keep context `<350K`, `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, `WEIGHTS=0` in git).
- **STRICT `H4` (PERMANENT):** ZERO Claude (hosted/`claude -p`/aggregators) on any audit, code review, or run — use `devin` (`swe-2-1-fast`), `hermes` (`deepseek-v4.1-flash-1017`), or `vibe` (`mistral-large-4-0`) via `scripts/ext_worker_run.py --read-only`.
- **STRICT MODAL ISOLATION:** `--profile ahraz-arifuddin` ONLY (**NEVER `mlabs`**!). You hold the **EXCLUSIVE** Modal lock for this wave. Verify `modal --profile ahraz-arifuddin app list == []` immediately BEFORE and AFTER every Modal call!
- **STRICT LICENSE / TOS HYGIENE:** Train/eval ONLY on verified permissive Pure-`Init` Lean `4.36.0` proofs (`stage0_verified_pass8_rollouts.json` + clean MIT/Apache `ground0` splits). ZERO Meta `HOLD_PRIVATE_TOS` rows, ZERO `AGPL-3.0`, ZERO `license:null`, ZERO `test_pure_init` leakage (`0/0` cross-split check).

## Mission & Budget (`$15.8778` Conservative Cap; `$107` Total Cap Intact)
Stage-0 is 100% COMPLETE (`$6.1222` cons; `$15.8778` remaining in Stage-1 cap; `Qwen/Qwen4-35B-A3B` BF16 warm-cached on Modal volume `sgq4-v1-hf-cache`, `200/200` `test_pure_init`: `Pass@1=30.00%`, `Zero-Shot=32.00%`, `A1_repair3=46.00%`, `A0 Pass@8=58.00%`, union `60.50%`, `0.410525 J/tok`; `64/64` train with `28/64=43.75%` `<=6-of-8` adaptive bucket and `175/175` locally re-verified Pure-`Init` proofs).

### Phase 1 — Inspect, Design & Local CPU Dry-Run (`$0`)
1. Read `$HOME/Projects/expedition/studies/siligoedel-qwen4/PREREG_SGQ4_V1.md`, `prereg_sgq4_v1.json`, `FINDINGS.md`, `modal_sgq4_stage01.py`, `sgq4_common.py`, `sgq4_dataset.py`, `sgq4_lean_verifier.py` in `<=120L` slices.
2. Verify SHA-256 of `artifacts/stage0_verified_pass8_rollouts.json` (`9e6cb0a7ede8e372a38b93a37e9eedd4d0652a93a70647a3a3a6735283e74e3e`) and `SHA256SUMS`.
3. Implement / finalize the **Stage-1 LoRA / Rejection-SFT training + held-out evaluation pipeline** strictly faithful to `PREREG_SGQ4_V1.md` (and if any exact Stage-1 amendment is needed for the `$15.8778` cap, batching, LoRA rank/target modules, adaptive `<=6-of-8` weighting, or split verification, record `PREREG_AMENDMENT_002_STAGE1.json` + SHA-256 in `verification/AUDIT_LOG.md` BEFORE spend!).
4. Bake in ALL proven Stage-0 engineering safeguards:
   - Mount-safe `/checkpoints` leaf validation (`O_NOFOLLOW + S_ISREG + payload_sha256` on leaf, resolving parent mount) **executed BEFORE model/vLLM init (`2s` fail-fast)**!
   - `KernelConfig(enable_flashinfer_autotune=False)` (`-56s` vLLM startup), RO `.olean` cache (`24.3s`), isolated-ns single-umbrella `leanchecker --fresh` (`7.03x` speedup, `0` axiom violations).
   - Real sustained NVML telemetry (`telemetry_complete=True`, `100%` valid samples, explicit `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` separated for train vs eval!).
   - Graceful deadline exit + incremental `/checkpoints` commits so LoRA adapter + metrics are never lost; persist adapter ONLY to Modal volume `sgq4-v1-checkpoints` (`WEIGHTS=0` in git!).
   - Explicit hard wall/budget cap strictly `<= $15.8778` conservative (keep plenty of headroom — target realistic `~$4–$10` actual!).
5. Run local `$0` tests: `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s), CPU dry-run of Stage-1 data builder + LoRA config + eval parser + zero train/test overlap check (`0/0` leak), `PYCACHE=0`.

### Phase 2 — Mandatory Pre-Spend Blinded H4 External RO Audit (`$0`, `0-Claude`)
- Stage a clean snapshot in `$HOME/.cache/aletheia-snaps/sgq4_stage1_audit/` (include all Stage-1 code, prereg amendment, and dry-run receipts; `0` model/vendor/tier/CLI names in prompt).
- Run `scripts/ext_worker_run.py --read-only` on a non-Claude peer (`hermes` `deepseek-v4.1-flash-1017` or `devin` `swe-2-1-fast`).
- Delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`). Log verdict + SHA-256 in `verification/AUDIT_LOG.md`.
- If any blocking bug (`H/M`) is found, fix, re-test `3x -I`, and re-audit until **`CLEAR_FOR_LIVE_SPEND (0|0)`**.

### Phase 3 — Pre-Cleared `[GO-MODAL]` Live H200 Execution (`--profile ahraz-arifuddin` ONLY)
- Once `CLEAR_FOR_LIVE_SPEND (0|0)` + `PREREG` SHA-256 + `modal --profile ahraz-arifuddin app list == []` all hold, you are **PRE-CLEARED `[GO-MODAL]`** (do NOT stall waiting for coordinator unless you hit a genuine architectural/budget surprise that needs `[DECISION]`).
- Execute Stage-1 training + held-out `test_pure_init` (`n=200/200`) evaluation (`Pass@1`, `Zero-Shot`, `A1_repair3`, `A0 Pass@8`, `0` axiom violations, real NVML) on `1x H200` (`--profile ahraz-arifuddin` ONLY, `mlabs $0`).
- Verify `modal --profile ahraz-arifuddin app list == []` immediately upon completion (`ACTIVE_APPS=0`, `containers=[]`) and record exact settled Modal cost!

### Phase 4 — Independent Local Re-Verification & Honest Law-4 Ship
- Independently re-verify accepted held-out `test_pure_init` proofs locally via `host_resource_guard.py --exec --pool lean --min-mem-gib 8` (`leanchecker --fresh RC=0`, `0` axiom violations; NEVER leave orphan `lean` procs — use `start_new_session=True` + `os.killpg` on timeout!).
- Report ALL honest Law-4 results vs Stage-0 (`Pass@1`, `Zero-Shot`, `A1_repair3`, `A0 Pass@8`, union, exact McNemar/paired bootstrap p-values, matched null/regression check, real NVML `J/tok` & `tok/J`) — never hide or spin regressions!
- Write `studies/siligoedel-qwen4/FINDINGS_STAGE1.md` (`<=30L`) + `scratch/SGQ4_STAGE1_RECEIPT.md` + update `SHA256SUMS`, `cartography/COMPUTE_CREDITS.md`, `verification/AUDIT_LOG.md`, and `cartography/EXPERIMENTATION_QUEUE.md`.
- If target repo PR applies cleanly under `SOP-11b` (`apros` prose, `0` secrets, `0` host-path literals, `WEIGHTS=0`, `0` Meta raw outputs), push branch & open PR.
- Post compact `[done]` (`<=8L / <=1,500 B` with exact numbers, cost, `ACTIVE_APPS=0`, `FINDINGS_STAGE1.md`, receipt SHA-256, and PR URL if opened) + `swarm_wait` in the same final turn!
