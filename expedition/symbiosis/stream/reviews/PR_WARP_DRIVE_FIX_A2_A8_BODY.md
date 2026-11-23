## Summary

Resolves the two remaining P0 operational blockers (`A2` and `A8` from PR **#11**'s anomaly register, verified against `main @ 063aaee`) blocking live end-to-end execution of the `demo-2026-11-22` experiment loop (**#5**, **#6**, **#7**, **#14**):

1. **`A2` — Checkpoint-Driven Required State Banks in `ExperimentController.rollback` (`src/warp_modeld/experiment.py`):**
   - **Pre-patch failure:** `ExperimentController.rollback` hardcoded `ALL_STATE_BANKS` (`kv_cache`, `ssm_recurrent`, `lattice_horizontal_streams`), causing every rollback on a KV-only checkpoint such as `Qwen3.5-4B` (where `WarpModeld.pinned_checkpoint.required_state_banks() == ("kv_cache",)`) to fail with `StateFlushError: rollback state flush missed banks: ssm_recurrent, lattice_horizontal_streams`.
   - **Fix:** Adds strict `_validate_required_state_banks(...)` (safe non-decimal type formatting without `repr()` on non-strings), optional `required_banks` on `LifecycleRollback` / `RollbackReport`, `WarpModeldLifecycle.required_state_banks()` reading `self._warp.pinned_checkpoint.required_state_banks()`, and optional `required_state_banks` on `ExperimentController` (pinned at `__post_init__` AND re-validated inside `_resolve_required_state_banks` so post-init dataclass attribute mutation can neither fail open nor downgrade). `ExperimentController.rollback()` resolves `expected_banks` as the **fail-closed union** across all declared sources, falls back fail-closed to `ALL_STATE_BANKS` when no bank set is declared, rejects malformed `banks_flushed` (both container type AND per-element exact `str` / known-bank / duplicate checks), and records `required_banks` in rollback receipts.
2. **`A8` — Align Cerebras Candidate Schema & Client Bounds With Frozen Contract `v0.1.1` (`schemas/cerebras-candidate.schema.json`, `src/warp_modeld/cerebras_client.py`, `src/warp_modeld/cerebras_prompts.py`):**
   - **Pre-patch failure:** `schemas/cerebras-candidate.schema.json` and `cerebras_client.py` still carried provisional pre-freeze bounds (`target_layer="last"`, `strength`, `rank in [4,8,16,32]`, `quantization in ["q8_0","q4_0","bf16"]`, no `eta`/`lambda`/`lora_scale`), failing `tools/lane7_verify/verify.py cerebras-bounds` and rejecting every candidate accepted by `ExperimentController.propose`.
   - **Fix:** Aligns schema, client validation (`validate_candidate`, `CandidateConfig`, `to_controller_dict()`), and prompt fixtures (`cerebras-kimi-v2`) 1-to-1 with `experiments/demo-2026-11-22/manifest.json` (`v0.1.1`) and Weft `SUPPORTED_QUANT_DTYPES`: `target_layer=31`, `target_tensor="ffn_up"`, `eta in [0.002, 0.02]`, `lambda in [0.1, 1, 10, "mean_eigenvalue"]`, `rank=8`, `lora_scale in [0.0, 1.0]`, `quantization in ["bf16", "f16", "f32", "int8", "int4"]`, `additionalProperties=false`. Strict exact-type checks (`type(k) is str` for all candidate dict keys, `type(x) is int`/finite number checks) and bounded `_describe_value(...)` reject `bool`-as-`int`, `str` subclasses on keys and values, `NaN`/`±Inf`, `10**5000`/`10**10000` values and dict keys (including compound keys like `(10**5000,)` without `OverflowError` or 4,300-digit `ValueError`), raw LoRA override keys, and stale provisional payloads.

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
  - `aletheia v2.0.0 mutate --max-mutants 0` (`-O -B`): **`9/9` (`100.0%`) KILLED** on all modified/added guard lines in `src/warp_modeld/cerebras_client.py` and **`7/7` (`100.0%`) KILLED** on all modified/added guard lines in `src/warp_modeld/experiment.py` (**`16/16` `100.0%`**, `0` survived, `truncated=False`).
  - Modified-line AST `BoolOp`: **`9/9` (`100.0%`)** `and`/`or` swaps KILLED (`6/6` + `3/3`) and **`19/19` (`100.0%`)** sub-condition deletions KILLED (`12/12` + `7/7`).
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: **`PASS`** across `src/warp_modeld/`, `schemas/cerebras-candidate.schema.json`, `tests/test_a2_a8_fixes.py`, `tests/test_cerebras_client.py`, `tests/mock_cerebras_server.py`, and `tests/test_live_cerebras_smoke.py` (`0` bare `assert`s, `0` leaks, `0` CRLF, `0` pycache, `0` safety findings).
  - Issue `#3` CI rule: **`GHA_DIFF=0`** (`0` `.github/` edits).

## Mergeability & Open PR Coordination
- Clean `git merge-tree` (**`9/9` `rc=0`, zero conflicts**) against live `origin/main @ 6dcf9158` (and base `063aaee`), PR `#11` (`fd24d751`), PR `#36` (`85305d76`), PR `#37` (`e39c6ba4`), PR `#41` (`0d3b5514`, after PR `#40` was closed and `#41` restored the schema), PR `#43` (`458608a3`), PR `#59` (`22ccaf93`), PR `#60` (`7369d3ee`), and PR `#61` (`d01ead3c`).

Related: #5, #6, #7, #11, #14
