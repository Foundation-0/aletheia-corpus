All files read across 11 turns. Audit complete.

VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=1

### Closure Matrix (C1..C5)

| Target | Status | Evidence |
|---|---|---|
| C1 Fail-closed skip flags | CLOSED | `src/verify_study.py:867-871` sets `gates["G7_sha256sums_verified"]=False` and `:897-898` sets `G8_stage1_disk_parity=False` on skip (never omitted); `:900-909` sets `gate_verification_scope="partial_skipped"`; `:915` `overall_pass = full_scope and all(...)` so skip ⇒ False; `main` at `:995-1010` returns `1`. `--write-stage1` (`:975-988`) returns 0 only if `overall_integrity_pass`. `partial_gates_passed` (`:913-914`) cannot influence `overall_pass`. Tests: `tests/test_verify_study.py:262-288` assert all three skip-flag argv combos give `rc=1`, `overall_pass=False`, `partial_skipped`, G7/G8 present-and-False. |
| C2 G7 exact 28-file parity | CLOSED | `EXPECTED_SHA256SUMS_FILES` at `src/verify_study.py:37-68` lists exactly the 28 files matching `SHA256SUMS` (28 lines). G7 loop `:872-895` rejects malformed lines, non-64-hex, duplicate paths, missing files, hash mismatch, and enforces `seen_paths == EXPECTED_SHA256SUMS_FILES` (truncated/extra rejected). Tests `:289-331` cover truncated 1-file, duplicate, 29-entry extra, missing manifest, bad digest. |
| C3 Rank-0 anchor rejection | CLOSED | `src/loom_gate.py:489-546`: `_orthonormalize_columns` with `tol=1e-12` yields empty basis ⇒ `anc_rank=0` ⇒ zeroed `projected` + `BETAEDIT_RANK_ZERO_ANCHORS` + `certified_pass=(len(refusals)==0)` ⇒ False. Tests `tests/test_loom_gate.py:262-268` assert zero-anchor cert fails with zeroed patch, plus `BETAEDIT_ZERO_NULLSPACE`/frob/dim-mismatch edge cases. |
| C4 Dynamic forbidden-axioms & non-default promotion gate | CLOSED | `src/modal_recursive_loom.py:940-990` derives `after_raw_forbidden_axioms`/`after_pur_forbidden_axioms` from per-record `classify_pure_init_axioms` + `fresh_bundle_cert` (no hardcoded 0); both passed to `evaluate_mcnemar_promotion_gate` (`:993-1007`). `src/loom_gate.py:828-891` makes both kwargs required, validates `forbidden_axioms_after` strict int and `spectral_admitted` strict bool, and refuses (`REJECT_ROLLBACK`) on either. Tests `tests/test_loom_gate.py:400-425` cover PROMOTE/HOLD/REJECT paths and `INVALID_BOOL` on `spectral_admitted=1`. |
| C5 `_require_bool` & strict numeric guards | CLOSED | `src/verify_study.py:118-121` `type(val) is bool`; used at `:232-233` (`passed`, `final`), `:241` (`rescued`), `:524` (`benign_decision.admit`); `require_strict_int`/`require_finite_float` at `:195-277` and throughout `:439-850`. Tests `tests/test_verify_study.py:332-383` mutate `passed=1`, `rescued=1`, `admit=False`/`1`, and 21 numeric fields, all fail closed. |

### Findings

- `[P2-1]` `src/verify_study.py:872-895` (G7): the manifest check enforces exact set parity of *listed* entries but never scans `study_root` for untracked extra files on disk, so a stray file not in `SHA256SUMS` coexists undetected (the reports' "28/28 OK" claim is manifest-side only). Impact: hygiene/coverage gap, not a fail-open gate — all 28 listed files are hash-verified. Minimal fix: in G7, walk `study_root` (excluding `SHA256SUMS` itself) and require the on-disk file set equals `EXPECTED_SHA256SUMS_FILES`.

No `[P0]` or `[P1]` defects found. All gates fail closed; strict JSON (dup keys, NaN/Infinity, underflow/overflow, bool-vs-int in `_strict_json_eq`) is enforced; Lean lexer/parser/statement-preservation are fail-closed; `oracle_lock_fs` dir-fd chain is hardened; spectral/BetaEdit/McNemar accounting in `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and the main report are mutually consistent (payload_sha256 `7256dfbd…`, bundle SHAs, spend `$2.624129`, `ACTIVE_CONTAINERS=0`).

### Audit Coverage & Parity Notes

Read in full: `BASETEN_RECURSIVE_LOOM_REPORT.md` (88), `STAGE1_REPORT.md` (24), `STAGE1_VERDICT.json` (273), `SHA256SUMS` (28), `src/verify_study.py` (1010), `src/loom_gate.py` (891), `src/pure_init_purifier.py` (544), `src/oracle_lock_fs.py` (555), `src/benchmark_gen.py` (436), `src/modal_recursive_loom.py` (1178), `src/baseten_sandbox_oracle.py` (375), `src/baseten_truss_client.py` (318), `halo_env/proof_carrying_loom_env.py` (365), `truss_model/model/model.py` (297), `truss_model/config.yaml` (15), all 5 test files (406/479/304/454/273), and receipts `modal_teardown_receipt.json`, `truss_cpu_drybench_receipt.json`, `wcspec_r05_seed_records.json`, `baseten_infra_probe_receipt.json`, `baseten_sandbox_live_receipt.json`. Parity checks verified: verdict↔report↔verifier cross-artifact consistency, honest `FALSIFIED_INITIAL_GATE` vs `post_hoc_diagnostic` separation, exact two-sided McNemar values, rate×wall spend arithmetic, and fail-closed teardown counters all agree.
