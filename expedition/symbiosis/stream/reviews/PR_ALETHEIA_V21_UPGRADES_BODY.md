## Summary

Packages three zero-dependency, pure Python 3 stdlib `v2.1` capabilities into `Foundation-0/aletheia` as **strictly additive modules** (`7` new files, `0` edits to existing `v2.0.0` core/CLI/workflow files, `git merge-tree RC=0` against `main` and all open PRs `#16`–`#19`):

1. **`aletheia/zone_b_fuzzer.py` (`16`-Vector Zone-B Adversarial Fuzzer, `ZB01`..`ZB16`):**
   - Fuzzes both external `--check` CLI verifiers (`23` ephemeral probes via `fuzz_cli_checker`) and in-memory Python validators (`18` hostile Python-object probes via `fuzz_python_validator`: non-ASCII digests, lone UTF-16 surrogates in values and dict keys, `5,000`-digit ints / `10**5000`, `100`-/`1,500`-deep nesting, `1 == True` re-signed SHA forgeries, lying `Sequence`/`Mapping` containers, builtin subclasses, CRLF/CR/non-canonical JSON, hollow re-signed payloads, symlinks, invalid UTF-8).
   - Strictly separates `BASELINE_FAILED`, `REJECTED_CLEAN`, `BYPASS`, and `CRASH` (catching masked `UnicodeError`, `json.JSONDecodeError`, and Python's raw 4,300-digit `ValueError` as `CRASH`), and self-certifies against a hardened reference checker (`41/41` `REJECTED_CLEAN`) plus `7` deliberately vulnerable foils.
2. **`aletheia/claim_witness.py` (`3`-Pillar Exact-$\mathbb{Z}/\mathbb{Q}$ Claim-to-Witness Binding Operator, $P_{\mathrm{CTW}}$):**
   - **Pillar 1 (`verify_prose_artifact_bindings`):** Exact integer-ceiling slot-packing bitrate checks (`slot_packing_bpw`), exact `(count, min, max)` range bindings (`integer_range_binding`), hot C working-set & cache-budget verification (`c_allocation_table`), and prose invariant boundary probes (`prose_invariant_binding`).
   - **Pillar 2 (`verify_provenance_claims`):** Strict operator provenance (`exact_operator` vs `surrogate_operator`, gradient coverage, distributional vs causal), metric attribution (`same_experiment_measurement` vs `cross_experiment_anchor` vs `unmeasured_hypothesis`), upstream specification completeness (`spec_completeness`), and monotonic delivery-scope tiers (`delivery_scope`).
   - **Pillar 3 (`run_semantic_destruction_gate`, Law 2b):** Fails closed with `HOLLOW_WITNESS_VERIFIER` if a verifier accepts any semantically destroyed witness (`empty_mapping_field`, `replace_list_with_arbitrary_dict`, `drop_required_field`, `corrupt_pinned_hash`, `invert_numeric_claim`, with optional `resign_hash_field`).
   - Includes a self-test suite over `6` canonical escape classes and `6` clean positive controls (`0` false positives) plus an explicit Law-4 residual blind-spot lower bound.
3. **`aletheia/magnetic_field_v21.py` & `spec/proposals/MAGNETIC_FIELD_V21.md`:**
   - Unified Zone-B-hardened strict certificate I/O (`MAX_INT_BITS = 2048`, `MAX_INT_DIGITS = 620`, zero untrusted-int decimal formatting in exceptions, iterative `MAX_JSON_DEPTH = 64` validation, strict lowercase ASCII hex64 pre-check before `hmac.compare_digest`, symlink/NUL/surrogate/CR/size-capped JSON/JSONL/canonical cert loaders).
   - Law-1b omni-directional solenoidal field-coupling dispatcher (`compute_field_coupling_dispatch`), starvation-capped multi-verifier load balancer (`route_verification_task`), exact-$\mathbb{Q}$ polling-drag cadence check (`evaluate_monitor_cadence`), Gate-8 pre-registration timestamp-order guard (`verify_gate8_prereg_order`), and 7-gate deterministic pre-push/pre-review hygiene bundle (`evaluate_pre_push_bundle`).

## Design & Compatibility Notes

- **Strictly additive (`0` modified existing files):** Keeps `aletheia/cli.py`, `aletheia/__init__.py`, `aletheia/strict_io.py`, `aletheia/audit_check.py`, `aletheia/scaffold.py`, `aletheia/installer.py`, `aletheia/ratchet.py`, `aletheia/gates_v2.py`, and `.github/` untouched so this PR merges conflict-free alongside concurrent `v2.0.x` PRs (`#16`, `#17`, `#18`, `#19`).
- All three modules run directly under isolated mode (`python3 -I -B -m aletheia.<module> --self-test --json`) and their R5 test suites (`tests/test_v21_*.py`) are automatically discovered and audited by `tests/run_all.py`. Thin `aletheia/cli.py` subcommand wiring is deferred to a small follow-up PR once open `cli.py` PRs settle.

## Verification

- **3-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `tests/run_all.py`: `79/79` tests `OK`, R5 fixture mutation self-check `100.0%`, R1–R4 package & tests self-audit `PASS` (`0` bare `assert`s), bit-identical across all 3 modes (`sha256: f8d153438d5259ce5c93cd627262b9acdf69deeb7c2a06c0fa3db9dcf4b0ce6e`).
  - `aletheia/zone_b_fuzzer.py --self-test --json`: bit-identical (`7e7ad1eb...`, zero floats).
  - `aletheia/claim_witness.py --self-test --json`: bit-identical (`6b1bd173...`, zero floats); live CLI self-fuzz via `zone_b_fuzzer.py --target-cli aletheia/claim_witness.py` passes **`23/23`** (`0` bypasses, `0` crashes).
  - `aletheia/magnetic_field_v21.py --self-test --json`: bit-identical (`88afaa1e...`, zero floats).
- **Live `aletheia v2.0.0 mutate --max-mutants 0 --work-root . --add-cwd` (`-I -O -B -W error`):**
  - `aletheia/zone_b_fuzzer.py`: **`71/71` (`100.0%`, `survived=0`, `truncated=False`) KILLED**
  - `aletheia/claim_witness.py`: **`85/85` (`100.0%`, `survived=0`, `truncated=False`) KILLED**
  - `aletheia/magnetic_field_v21.py`: **`72/72` (`100.0%`, `survived=0`, `truncated=False`) KILLED**
  - Combined: **`228/228` (`100.0%`) KILLED**.
- **Exhaustive AST `BoolOp` (`and` <-> `or`) Sweep (`-I -O -B -W error`):** **`62/62` (`100.0%`, `survived=[]`) KILLED** (`29/29` + `25/25` + `8/8`).
- **Hygiene & Merge Compatibility:** `aletheia audit-check --strict-ancestors --safety-scan` passes on all `7/7` new files (`0` bare `assert`s, `0` AST float literals in `aletheia/*.py`, `0` CRLF, `0` path/secret leaks, `0` safety findings); `git merge-tree --write-tree` returns `RC=0` against `main` (`66fc0231`) and PRs `#16`, `#17`, `#18`, `#19`.
