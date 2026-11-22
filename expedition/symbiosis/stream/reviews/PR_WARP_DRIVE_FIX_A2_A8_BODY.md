## Summary

Resolves the two remaining P0 operational blockers (`A2` and `A8` from PR **#11**'s anomaly register, verified against `main @ 063aaee`) blocking live end-to-end execution of the `demo-2026-11-22` experiment loop (**#5**, **#6**, **#7**, **#14**):

1. **`A2` — Checkpoint-Driven Required State Banks in `ExperimentController.rollback` (`src/warp_modeld/experiment.py`):**
   - **Pre-patch failure:** `ExperimentController.rollback` hardcoded `ALL_STATE_BANKS` (`kv_cache`, `ssm_recurrent`, `lattice_horizontal_streams`), causing every rollback on a KV-only checkpoint such as `Qwen3.5-4B` (where `WarpModeld.pinned_checkpoint.required_state_banks() == ("kv_cache",)`) to fail with `StateFlushError: rollback state flush missed banks: ssm_recurrent, lattice_horizontal_streams`.
   - **Fix:** Adds strict `_validate_required_state_banks(...)`, optional `required_banks` on `LifecycleRollback` / `RollbackReport`, `WarpModeldLifecycle.required_state_banks()` reading `self._warp.pinned_checkpoint.required_state_banks()`, and optional `required_state_banks` on `ExperimentController`. `ExperimentController.rollback()` resolves `expected_banks` as the **fail-closed union** across all declared sources (preventing silent downgrade by either caller or lifecycle), falls back fail-closed to `ALL_STATE_BANKS` when no bank set is declared, rejects malformed `banks_flushed`, and records `required_banks` in rollback receipts.
2. **`A8` — Align Cerebras Candidate Schema & Client Bounds With Frozen Contract `v0.1.1` (`schemas/cerebras-candidate.schema.json`, `src/warp_modeld/cerebras_client.py`, `src/warp_modeld/cerebras_prompts.py`):**
   - **Pre-patch failure:** `schemas/cerebras-candidate.schema.json` and `cerebras_client.py` still carried provisional pre-freeze bounds (`target_layer="last"`, `strength`, `rank in [4,8,16,32]`, `quantization in ["q8_0","q4_0","bf16"]`, no `eta`/`lambda`/`lora_scale`), failing `tools/lane7_verify/verify.py cerebras-bounds` and rejecting every candidate accepted by `ExperimentController.propose`.
   - **Fix:** Aligns schema, client validation (`validate_candidate`, `CandidateConfig`, `to_controller_dict()`), and prompt fixtures (`cerebras-kimi-v2`) 1-to-1 with `experiments/demo-2026-11-22/manifest.json` (`v0.1.1`) and Weft `SUPPORTED_QUANT_DTYPES`: `target_layer=31`, `target_tensor="ffn_up"`, `eta in [0.002, 0.02]`, `lambda in [0.1, 1, 10, "mean_eigenvalue"]`, `rank=8`, `lora_scale in [0.0, 1.0]`, `quantization in ["bf16", "f16", "f32", "int8", "int4"]`, `additionalProperties=false`. Strict `type(x) is int`/finite number checks reject `bool`-as-`int`, `NaN`/`±Inf`, `10**10000` (without `OverflowError`), raw LoRA override keys, and stale provisional payloads.

---

## Verification Receipts

- **Live Lane-7 `cerebras-bounds` Proof (against PR `#11 @ fd24d751` `verify.py`):**
  - Pre-patch: `FALSIFIED` (`rank enum [4, 8, 16, 32] vs frozen rank 8; target_layer const 'last' vs frozen layer 31; strength vs eta/lora_scale; missing lambda`).
  - Post-patch: **`{"check": "cerebras_bounds", "evidence": "candidate bounds match the frozen contract", "verdict": "VERIFIED"}`**.
- **Isolated R5 Regression Suite (`tests/test_a2_a8_fixes.py`, `0` bare `assert`s):**
  - **`7/7 OK`** identically across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — covering KV-only Qwen3.5-4B `WarpModeldLifecycle` unblocking, hybrid KV+SSM and 3-bank Latent Lattice fail-closed negative controls, legacy `ALL_STATE_BANKS` fallback, union anti-downgrade controls, malformed `banks_flushed`, frozen manifest/schema parity, hostile `validate_candidate` inputs, and full end-to-end `CerebrasKimiClient.propose_candidate -> cfg.to_controller_dict() -> ExperimentController.run_experiment` (`ACCEPT`, sealed `ReceiptLog`).
- **Full Repository Test Suite:**
  - All `unittest`-compatible modules (`tests/test_*.py` excluding `pytest`-only `tests/test_experiment_controller.py`): **`137 OK (skipped=2)`** across `-B`, `-O -B`, and `-B -W error` (`0` failures, `0` errors).
  - Existing `tests/test_experiment_controller.py` compatibility check (`76` test cases including partial-flush and `WarpModeldLifecycle` tests): **`76/76 PASS` (`0` regressions)**.
- **Live Mutation & Hygiene Gates:**
  - `aletheia v2.0.0 mutate --max-mutants 0` (`-O -B`): **`10/10` (`100.0%`) KILLED** on all modified/added guard lines in `src/warp_modeld/cerebras_client.py` and **`5/5` (`100.0%`) KILLED** on all modified/added guard lines in `src/warp_modeld/experiment.py` (**`15/15` `100.0%`**, `0` survived, `truncated=False`).
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: **`PASS`** across `src/warp_modeld/`, `schemas/cerebras-candidate.schema.json`, `tests/test_a2_a8_fixes.py`, `tests/test_cerebras_client.py`, `tests/mock_cerebras_server.py`, and `tests/test_live_cerebras_smoke.py` (`0` bare `assert`s, `0` leaks, `0` CRLF, `0` pycache, `0` safety findings).
  - Issue `#3` CI rule: **`GHA_DIFF=0`** (`0` `.github/` edits).

## Mergeability & Open PR Coordination
- Clean `git merge-tree` (`rc=0`) against `origin/main @ 063aaee`, PR `#37` (`e39c6ba4`), PR `#11` (`fd24d751`), and PR `#36` (`85305d76`).
- **Note on PR `#40` (`c90b39f2`):** PR `#40` also edits `schemas/cerebras-candidate.schema.json` (adding optional `siliquant_*` quantization enum entries and `siliquant_codebook_pick`/`certificate_payload` on top of the pre-freeze provisional schema). Whichever PR merges second should preserve `#40`'s optional `siliquant_*` extension fields on top of this PR's frozen `demo-2026-11-22` contract keys (`target_layer=31`, `target_tensor="ffn_up"`, `eta`, `lambda`, `rank=[8]`, `lora_scale`, `quantization`).

Related: #5, #6, #7, #11, #14
