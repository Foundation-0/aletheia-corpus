# PR Draft: Harden Bounded-Controller Study (`studies/expedition-bounded-controller/`)

Closes #29

## Summary

Addresses all three code items opened in Issue `#29` against the study-only reference under `studies/expedition-bounded-controller/` (zero changes outside `studies/expedition-bounded-controller/`, zero `.github/workflows/` edits):

### 1. Narrowed Structured Egress & Accurate Scope Documentation
- **`bounded_controller.py`:** Constrained `candidate_id` (and `compare()` `case_id`) to `\A[a-z0-9][a-z0-9_-]{0,31}\Z`, constrained `verdict` to `ALLOWED_EGRESS_VERDICTS` (`{"PROMOTED", "REJECTED", "CONTROL_BASE_PASS"}`), constrained `failed_gate` and `failures` entries to `ALLOWED_FAILURE_CODES` (9 closed controller failure codes), restricted `allowed_knobs.quantizations` in `_project_manifest_for_egress` to `ALLOWED_QUANTIZATIONS` (`{"f16", "q8_0"}`), and added explicit length/NUL bounds (`<= 4096` chars, NUL-free) on `compare()`'s `baseline_text` and `adapted_text`.
- **`test_bounded_controller_r5.py`:** Explicitly verifies that base64-encoded 48-byte payloads are rejected in `candidate_id`, `failures`, `verdict`, `failed_gate`, and `compare(case_id=...)`.
- **`README.md` & `BOUNDED_CONTROLLER_REPORT.md`:** Reworded egress claims to describe accurately what is enforced on `propose()`/`diagnose()` vs. bounded free text on `compare()`.

### 2. Missing Single-Guard R5 Tests Closed
- **`test_bounded_controller_r5.py`:** Added dedicated must-fail single-guard tests proving:
  1. Removing `copy.deepcopy(rec)` before `runtime.evaluate_candidate` exposes stored-proposal mutation (`strength_num` `10 -> 999`; plus compiler `proposal` deep-copy isolation `10 -> 888`).
  2. Removing the post-runtime `self._verify_manifest_integrity(cb_manifest)` check allows runtime mutation of its manifest snapshot copy to slip through instead of raising `ERR_MANIFEST_TAMPERED`.

### 3. All Four Follow-Up Items Closed
1. **No hardcoded `SECRET_KEY` literal:** Replaced literal `SECRET_KEY` in `verify_bounded_controller.py` with `resolve_study_hmac_key` (accepting explicit `hmac_key` parameter, `WARP_STUDY_HMAC_KEY` env override, or deterministic study fixture key) and documented `ledger_hmac_scope: "tamper_evidence_only_not_external_secrecy"` in code, certificate JSON, README, and report.
2. **No hardcoded timing literals:** Replaced `compile_ms=420*3` and `local_eval_ms=110+140+135+145` literals in `verify_bounded_controller.py` with direct sums over actual `ledger.records` (`compile_ms=2100`, `local_eval_ms=580`, `deploy_rollback_ms=18`, `cerebras_ms=256`, `total_ms=2954`), tagged `timing_source: "aggregated_from_mock_ledger_receipts_not_wall_clock"`.
3. **Rollback phase transition:** Updated `BoundedExperimentController.rollback()` to transition `candidate_state(cid)["phase"]` to `"RolledBack"` (recording `prior_phase` and `phase` in the rollback receipt and return value) with explicit regression checks.
4. **Fail closed on missing `contract_sha256`:** Updated `experiment_contract.verify_ring0_immutability(..., require_contract_sha256=True)` so proposals omitting `contract_sha256` (or passing `None`) fail closed with `ERR_CONTRACT_DRIFT` instead of being silently stamped (`judge_comparison` in `promote_or_reject` passes `require_contract_sha256=False`).

## Verification

```bash
# 4 isolated -I deterministic replay modes (all identical: d39c6f8def62c7ad...)
for f in "-I -B" "-I -O -B" "-I -B -W error" "-I -O -B -W error"; do
  python3 $f studies/expedition-bounded-controller/verify_bounded_controller.py --json | sha256sum
done

# Standalone mode (48a86fa62c5e7761...)
python3 -I -O -B -W error studies/expedition-bounded-controller/verify_bounded_controller.py --standalone | sha256sum

# Study R5 suite (6/6 groups PASS)
python3 -I -O -B -W error studies/expedition-bounded-controller/test_bounded_controller_r5.py

# Full repository unittest suite (105 tests: 103 pass, 2 skipped)
PYTHONPATH=src python3 -B -W error -m unittest discover -s tests
PYTHONPATH=src python3 -O -B -W error -m unittest discover -s tests
```

- Mutation kill rate (`aletheia v2.0.0 mutate --max-mutants 0 --add-cwd`): `58/58` (`100.0%`) `experiment_contract.py` + `101/101` (`100.0%`) `bounded_controller.py` = **`159/159` (`100.0%`) killed, `0` survivors**.
- AST `BoolOp` sub-clause deletion sweep on new/modified egress & Ring-0 guards: **`22/22` (`100.0%`) killed, `0` survivors**; Issue `#29` Item 2 single-guard ablations: **`5/5` (`100.0%`) killed, `0` survivors**.
- `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: **`PASS`** (`0` defects, `0` safety findings, `0` `/home/` leaks, `PYCACHE=0`).
