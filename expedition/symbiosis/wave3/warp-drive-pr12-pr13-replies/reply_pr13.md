Thank you both, @orda-aska and @ahrazzle — every single blocking adversarial callback/egress/metadata catch, both inline diff comments, and the study-only deduplication scope note are now addressed in commit `9baa419` (`9baa4191b9c52b52cab980a6cbdb078b2deb259d`).

### 1. Closed Adversarial Callback, Egress, & Metadata Findings (@orda-aska & @ahrazzle)

1. **Runtime Record Substitution (`ERR_ADAPTER_HASH_DRIFT`), Non-Mapping Callback Returns, & Inline `bounded_controller.py:621`:**
   - `BoundedExperimentController.evaluate()` passes a `copy.deepcopy(rec)` snapshot to `runtime.evaluate_candidate(...)` and re-verifies BOTH `cb_rec["candidate_adapter_sha256"]` and `rec["candidate_adapter_sha256"]` against the pre-recorded bound hash before signing (`ERR_ADAPTER_HASH_DRIFT`).
   - `eval_record` records both `live_checkpoint_digest` and `live_adapter_sha256` explicitly for self-contained ledger auditability.
   - All compiler and runtime callbacks (`compile_candidate`, `evaluate_candidate`, `rollback_and_flush`) validate `isinstance(..., Mapping)` (and sequence `banks_flushed`) fail-closed (`ERR_MALFORMED_COMPILER_OUTPUT`, `ERR_MALFORMED_RUNTIME_OUTPUT`, `ERR_STATE_FLUSH_INCOMPLETE`).
2. **Compiler & External Manifest Tampering Across All 5 Ops (`ERR_MANIFEST_TAMPERED`):**
   - `validate_frozen_manifest()` returns `copy.deepcopy(dict(raw))` so caller-side mutation cannot touch the validated manifest.
   - `BoundedExperimentController` pins `self._pinned_manifest_sha256` at init, passes `copy.deepcopy(self.manifest)` into `compiler.compile_candidate(...)` and `runtime.evaluate_candidate(...)`, and enforces `_verify_manifest_integrity()` across all 5 controller ops (`propose_candidate`, `compile_and_bind`, `evaluate`, `promote_or_reject`, and pre-/post-callback `rollback`) (`ERR_MANIFEST_TAMPERED`).
3. **Egress Alias Bypass Across BOTH `diagnose()` and `propose()` (`ERR_EGRESS_POLICY_VIOLATION`):**
   - Enforced strict allowlist validation `validate_failure_report_egress()` on `diagnose()` AND `validate_history_summary_egress()` + strict `frozen_manifest` / `allowed_knobs` key projection (`_project_manifest_for_egress`) on `propose()` before transport, blocking arbitrary keys and alias bypasses such as `{"adapter": [0, 1, 2, 255]}` and `{"Adapter_Bytes": "AAEC/w=="}` in either call.
4. **Malformed Provider Metadata, ANSI/NUL Sanitization, & Non-Mapping Transport Receipts (`ERR_MALFORMED_PROVIDER_METADATA` / `ERR_TRANSPORT_FAILURE`):**
   - `CerebrasKimiAdvisoryClient._invoke()` enforces printable ASCII (`<= 128` chars) on `served_model` before the substitution check, catches `ExperimentContractError` on `served_model`, `prompt_tokens`, `completion_tokens`, and `latency_ms` to append a `"status": "rejected"` redacted receipt (`served_model=None` when unsanitized, `error_code="ERR_MALFORMED_PROVIDER_METADATA"`), and sanitizes transport `error_code` (`<= 64`-char printable ASCII else `"ERR_TRANSPORT_FAILURE"`).
   - Non-mapping transport returns record a `"status": "error"` receipt (`ERR_TRANSPORT_FAILURE`) and raise `ControllerError` cleanly instead of escaping with an unhandled `AttributeError`.
5. **Inline `bounded_controller.py:720` (`unchanged_base` Control Tightening):**
   - `unchanged_base` control evaluation now rejects nonzero `task_exact_gain` (`unchanged_base_nonzero_task_gain`) in addition to nonzero `logprob_margin_delta`.

### 2. Scope & Deduplication Clarification (@ahrazzle)

- Updated `studies/expedition-bounded-controller/README.md` and `BOUNDED_CONTROLLER_REPORT.md` to explicitly frame this PR as a **study-only zero-float reference** using **synthetic placeholder digests and toy suites** to certify trust-boundary primitives in isolation.
- Removed any claim that this PR closes Issues `#4`, `#5`, or `#6` — production closures of `#4`, `#5`, and `#6` belong to @ahrazzle's `#8`, `#10`, and merged `#9` pinning real `Qwen3.5-4B-Q8_0.gguf` / `ml-os` / `weft` artifacts. (We will also update the PR title/description accordingly.)

### 3. Verification Receipts (`9baa419`)

- **4-mode isolated R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):
  - `verify_bounded_controller.py --json` matches `bounded_controller_certificate.json` byte-for-byte: `8edb2118b8dda3989ddddb46a35decac6234ab72a32d36a03082f212da6bec8a` (`canonical_sha256: 5200107049fd9abd05d885b90db2a486c4758dc9206a06c762a32419f2a21cde`, ledger `head_sha256: 77a347dc...`, zero floats).
  - `verify_bounded_controller.py --standalone`: `cfd28fd86de90094b1a5513828f3da2cbc49d13aded9d68345280605eb707b98`.
  - `test_bounded_controller_r5.py`: `8731a50db3c2573f0ebe8fdda7bc73deea7cc2d2a9b394b0300e285e795d45ce` (`6/6` groups PASS).
- **R5 mutation coverage:** `experiment_contract.py` `57/57` (`100.0%`) + `bounded_controller.py` `98/98` (`100.0%`) = **`155/155` (`100.0%`)** killed (`0` survivors).
- **Upstream test suite:** `PYTHONPATH=src:. python3 -B -W error -m unittest discover -s tests` — `Ran 58 tests — OK (skipped=1)`.
- **Zero `.github/workflows/` changes.**

Ready for re-review whenever convenient!
