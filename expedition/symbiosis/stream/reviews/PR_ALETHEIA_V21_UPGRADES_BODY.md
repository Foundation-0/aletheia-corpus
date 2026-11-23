## Summary

Packages three zero-dependency, pure Python 3 stdlib `v2.1` capabilities into `Foundation-0/aletheia` as **strictly additive modules** (`7` new files, `0` edits to existing core/CLI/workflow files, rebased cleanly onto `main` `0fa52c5`, `git merge-tree RC=0` against `main` and open PRs `#19`, `#28`, `#30`):

1. **`aletheia/zone_b_fuzzer.py` (`16`-Vector Zone-B Adversarial Fuzzer, `ZB01`..`ZB16`):**
   - Fuzzes both external `--check` CLI verifiers (`23` ephemeral probes via `fuzz_cli_checker`, classifying signal termination `returncode < 0` as `CRASH` with `SIGNAL:<n>` fallback) and in-memory Python validators (`18` hostile Python-object probes via `fuzz_python_validator`: non-ASCII digests, lone UTF-16 surrogates in values and dict keys, `5,000`-digit ints / `10**5000`, `100`-/`1,500`-deep nesting, `1 == True` re-signed SHA forgeries, lying `Sequence`/`Mapping` containers, builtin subclasses, CRLF/CR/non-canonical JSON, hollow re-signed payloads, symlinks, invalid UTF-8; propagates `KeyboardInterrupt`/`SystemExit` cleanly).
   - Enforces `MAX_INT_BITS = 2048` in iterative tree validation, exact concrete `Path` checks in `require_no_symlink_path`, durable `0o600` `dir_fd` atomic writes in `write_certificate_file` (`threading.Lock()` + `secrets.token_hex(8)` + `O_CREAT | O_EXCL | O_NOFOLLOW | O_NONBLOCK`, target `S_ISREG` & `st_nlink <= 1`, `os.fsync(fd)`, pre-replace `os.fstat(fd).st_nlink == 1`, `os.replace(..., dir_fd)`, `os.fsync(dfd)`), and self-certifies against a hardened reference checker (`41/41` `REJECTED_CLEAN`) plus `7` deliberately vulnerable foils.
2. **`aletheia/claim_witness.py` (`3`-Pillar Exact-$\mathbb{Z}/\mathbb{Q}$ Claim-to-Witness Binding Operator, $P_{\mathrm{CTW}}$):**
   - **Pillar 1 (`verify_prose_artifact_bindings`):** Exact integer-ceiling slot-packing bitrate checks (`slot_packing_bpw`), exact `(count, min, max)` range bindings (`integer_range_binding`), hot C working-set & cache-budget verification (`c_allocation_table`), and prose invariant boundary probes (`prose_invariant_binding`).
   - **Pillar 2 (`verify_provenance_claims`):** Strict operator provenance (`exact_operator` vs `surrogate_operator`, gradient coverage, distributional vs causal), metric attribution (`same_experiment_measurement` vs `cross_experiment_anchor` vs `unmeasured_hypothesis`), upstream specification completeness (`spec_completeness`), and monotonic delivery-scope tiers (`delivery_scope`).
   - **Pillar 3 (`run_semantic_destruction_gate`, Law 2b):** Fails closed with `HOLLOW_WITNESS_VERIFIER` if a verifier accepts any semantically destroyed witness (`empty_mapping_field`, `replace_list_with_arbitrary_dict`, `drop_required_field`, `corrupt_pinned_hash`, `invert_numeric_claim`, with optional `resign_hash_field`).
   - Includes a self-test suite over `6` canonical escape classes and `6` clean positive controls (`0` false positives), concrete-`Path` symlink enforcement, fail-closed `OSError` CLI handling (`FAIL IO_ERROR:` -> `rc=1`), and an explicit Law-4 residual blind-spot lower bound.
3. **`aletheia/magnetic_field_v21.py` & `spec/proposals/MAGNETIC_FIELD_V21.md`:**
   - Unified Zone-B-hardened strict certificate I/O (`MAX_INT_BITS = 2048`, `MAX_INT_DIGITS = 620`, zero untrusted-int decimal formatting in exceptions, iterative `MAX_JSON_DEPTH = 64` validation, LF-only JSONL splitting preserving `\u2028`/`\u2029` inside strings and rejecting trailing blank lines, strict lowercase ASCII hex64 pre-check before `hmac.compare_digest`, concrete-`Path` symlink/NUL/surrogate/CR/size-capped loaders).
   - Law-1b omni-directional field-coupling dispatcher (`compute_field_coupling_dispatch`, finite-set partition conservation `|already_hardened| + |dispatch_targets| == |active_veins|`), starvation-capped multi-verifier load balancer (`route_verification_task`), exact-$\mathbb{Q}$ polling-drag cadence check (`evaluate_monitor_cadence`), strict Gate-8 pre-registration timestamp-order guard (`verify_gate8_prereg_order`, enforcing `min_lead_s >= 1`), and $O(n)$ ReDoS-free DCO sign-off + 7-gate deterministic pre-push/pre-review hygiene bundle (`evaluate_pre_push_bundle`).

## Design & Compatibility Notes

- **Strictly additive (`0` modified existing files):** Keeps `aletheia/cli.py`, `aletheia/__init__.py`, `aletheia/strict_io.py`, `aletheia/audit_check.py`, `aletheia/scaffold.py`, `aletheia/installer.py`, `aletheia/ratchet.py`, `aletheia/gates_v2.py`, and `.github/` untouched so this PR merges conflict-free alongside concurrent open PRs (`#19`, `#28`, `#30`).
- All three modules execute directly under isolated mode (`python3 -I -B aletheia/<module>.py --self-test --json`, or `python3 -B -m aletheia.<module> --self-test --json` from repo root), and their R5 test suites (`tests/test_v21_*.py`) are automatically discovered and audited by `tests/run_all.py`. Thin `aletheia/cli.py` subcommand wiring is deferred to a small follow-up PR once open `cli.py` PRs settle.
- **Hardening Invariants Covered by Dedicated Regression Tests:** Signal-crash classification (`returncode < 0` -> `CRASH` with `SIGNAL:<n>`), $O(n)$ linear DCO parser (closing regex backtracking and rejecting angle brackets in author names), strict Gate-8 `min_lead_s >= 1` timestamp ordering, atomic `dir_fd` (`O_RDONLY | O_DIRECTORY | O_NOFOLLOW`) + `$PWD` symlink ancestor checks + `65,536`-byte streaming `os.read` caps + typed `FILE_READ_ERROR` wrapping across all three modules (immune to `renameat2(RENAME_EXCHANGE)` symlink TOCTOU, `/proc/kallsyms` `st_size == 0` reads, and raw `PermissionError` leaks), LF-only JSONL splitting preserving `\u2028`/`\u2029` and rejecting trailing blank lines, `MAX_INT_BITS = 2048` / `MAX_INT_DIGITS = 620` bounds + `KeyboardInterrupt`/`SystemExit` propagation ahead of `expected_exc_types`, concrete `Path` enforcement, and isolated `-I -B` CLI invocation docs.

## Verification

- **5-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -B` without `-I`):**
  - `tests/run_all.py`: **`105/105`** tests `OK` across all 5 modes (`0` warnings, `0` bare `assert`s), R5 fixture mutation self-check `100.0%`, R1–R4 package & tests self-audit `PASS`.
  - `aletheia/zone_b_fuzzer.py --self-test --json`: bit-identical across all 5 modes (`7e7ad1eb2c5fc433b4cf905d41ba866222442c83a7bfbf7349395eac952b45f1`, zero floats); live CLI self-fuzz via `zone_b_fuzzer.py --target-cli aletheia/zone_b_fuzzer.py` passes **`23/23`** (`0` bypasses, `0` crashes).
  - `aletheia/claim_witness.py --self-test --json`: bit-identical across all 5 modes (`6b1bd173f5230f1c17ce926a9d13e3d173565d65434e8cdaa60b41bd411e340b`, zero floats); live CLI self-fuzz via `zone_b_fuzzer.py --target-cli aletheia/claim_witness.py` passes **`23/23`** (`0` bypasses, `0` crashes).
  - `aletheia/magnetic_field_v21.py --self-test --json`: bit-identical across all 5 modes (`88afaa1ee6bd27d35b2fa58d699074ec4481ea0b82c69641d255a4854cbc330f`, zero floats).
- **Live `aletheia v2.0.0 mutate --max-mutants 0 --work-root . --add-cwd`:**
  - `aletheia/zone_b_fuzzer.py`: **`92/92` (`100.0%`, `survived=0`, `truncated=False`) KILLED**
  - `aletheia/claim_witness.py`: **`97/97` (`100.0%`, `survived=0`, `truncated=False`) KILLED**
  - `aletheia/magnetic_field_v21.py`: **`90/90` (`100.0%`, `survived=0`, `truncated=False`) KILLED**
  - Combined: **`279/279` (`100.0%`) KILLED**.
- **Exhaustive `SWAP + SUBCOND_DEL` AST `BoolOp` Sweep:**
  - `aletheia/zone_b_fuzzer.py`: **`91/91` (`100.0%`, `surv=[]`) KILLED**
  - `aletheia/claim_witness.py`: **`82/82` (`100.0%`, `surv=[]`) KILLED**
  - `aletheia/magnetic_field_v21.py`: **`38/38` (`100.0%`, `surv=[]`) KILLED**
  - Combined: **`211/211` (`100.0%`) KILLED**.
- **Live Kernel Race, Streaming & Concurrency Verification:**
  - Live `renameat2(RENAME_EXCHANGE)` TOCTOU stress (`>= 300` swaps per reader across all `3` modules + `reference_check_file` cert-accept race): **`0` secret leaks, `0` symlink-followed cert accepts, `0` raw `OSError`s**.
  - Streaming `65,536`-byte cap against `/proc/kallsyms` (`st_size == 0`) fails closed at `max_bytes + 1` across all `3` modules (including `fuzz_cli_checker`); `chmod 000` files & ancestors raise typed `FILE_READ_ERROR`; symlink `$PWD` relative CLI invocations fail closed with `SYMLINK_ANCESTOR_FORBIDDEN`; `16T` + `80T` barrier burst + live hardlink injection on `0o600` atomic writes produce `0` errors, `0` clobbers, and `0` leftover temp files.
- **Hygiene, Static AST & Merge Compatibility:**
  - Full repo `aletheia audit-check . --strict-ancestors --scripts aletheia/zone_b_fuzzer.py aletheia/claim_witness.py aletheia/magnetic_field_v21.py`: **`PASS`** (`110` files, `3/3` R4, `0` findings); 7-file additive slice `audit-check --strict-ancestors --safety-scan`: **`PASS`** (`7/7` files, `0` safety findings, `0` leaks, `0` bare `assert`s, `0` CRLF, `0` ancestor findings).
  - Zero AST float literals, zero `float()` calls, zero bare `assert`s, and zero `.isdigit()` calls across all `6/6` new `.py` files (`0` `.pyc`/`__pycache__`).
  - `git merge-tree --write-tree` returns **`RC=0`** against `origin/main` (`0fa52c5`) and open PRs `#19` (`5de8672`), `#28` (`a9520a2`), and `#30` (`e28aaf0`).
