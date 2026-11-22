## Summary

Refs #3, #7.

Hardens the Stage 1–4 `warp-modeld` trust boundaries, cross-org `weft-binding/v0.1` / `zone-manifest/v0.1` alignment, deployment blueprints (`sandbox`, `mkosi`, `systemd`, `recovery`), and test suite, and packages the standalone non-importing dual-checker verifier study under `studies/expedition-trust-boundary-verifier/`.

- **Zero new GitHub Actions workflows** (respecting Issue #3).
- **Zero edits** to `main`, `studies/expedition-bareiss-gram-cert/`, or `.github/`.
- **Honest Novelty Classification:** `N1` (hardening fixes, regression/R5 tests, and clean-room non-importing dual-checker validators). Existing `siliconcordat/{warp, weft, mde, exo}` and `Moissanite-Labs/warp-drive` contracts, Linux `Landlock`/`seccomp-bpf`/`bubblewrap`/`systemd`/`mkosi`/`btrfs`/UKI mechanisms, and RFC 2104 HMAC-SHA256 hash-chained ledgers are explicitly credited as prior art (`N0`).

## Hardening Changes

### Stage 1 (`src/warp_modeld/fingerprint.py`, `src/warp_modeld/state_banks.py`)
- Tightened `SHA256_RE`, `COMMIT_RE`, and `ZONE_MANIFEST_ID_RE` to strict `\A...\Z` anchors (preventing trailing-newline bypasses).
- `CheckpointFingerprint.__post_init__`: enforces both `lattice_layers > 0` and `lattice_width > 0` whenever `has_horizontal_lattice=True`.
- `CheckpointFingerprint.from_weft_binding` / `AdapterBundle.from_weft_binding`:
  - Enforces Hard Veto 1 non-empty `plane1_hashes` (with 64-hex digests) for `class1_rederivable`.
  - Hashes full `config_hashes` and non-template `tokenizer_hashes` when extra files (e.g., `generation_config.json`, `special_tokens_map.json`) are present, and fails closed on empty `config_hashes` or template-only `tokenizer_hashes`.
  - Rejects one-sided `runtime_flags` without `runtime_flags_sha256`, validates digest parity, and cross-checks `ctx_size` against `live_runtime_flags` when supplied.
  - Propagates `has_ssm_recurrent`, `has_horizontal_lattice`, `lattice_layers`, and `lattice_width`.
- `verify_zone_manifest_dict`: enforces known zone names and non-empty duplicate-free `precedence_order` matching declared zones.
- `StateBankStatus` & `BankFlushReceipt`: strict `__post_init__` validation rejecting unknown banks, duplicate `active_lora_ids` / `banks_requested` / `banks_confirmed`, unrequested confirmed banks, non-`bool` flags, out-of-range `capability_tag`, invalid `zone_manifest_id`, or `verified_clean=True` when any requested bank is missing from `banks_confirmed` (`21/21` `100.0%` R5 killed).

### Stage 2 (`src/warp_modeld/certificate.py`)
- Validates `isinstance(bounds, CertificateBounds)` and strict 64-hex SHA-256 inputs prior to `hmac.compare_digest`.
- Reduces `(scale_num, scale_den)` by `math.gcd` and validates non-empty unique entries in `stack_composition_digest`.
- Adds exact root-free division-free integer triangle/singleton consistency checks (`_check_composed_norm_triangle_exact`) for composed certificates across **all four** metrics (`frobenius_sq_scaled`, `spectral_norm_sq_scaled`, `leakage_energy_scaled`, `max_safety_dot_sq_scaled`).
- Enforces `joint_bounds` uniformly on `N=1` stacks as well as multi-adapter stacks (`46/46` `100.0%` R5 killed).

### Stage 3 (`src/warp_modeld/canary.py`, `schemas/verifier-canaries.json`)
- Strict duplicate-key and no-`NaN`/`Infinity` JSON parsing across verifier canary suites and external command output.
- Balanced `` ``` `` / `~~~` fenced code-block stripping rejecting unclosed fences and prose shorter than `min_chars` outside fences when `prose_only_forbid` is active.
- Hardened `schemas/verifier-canaries.json` preservation rules with word-boundary `regex_must_match` and negation-aware `regex_must_not_match`.
- Unified `_is_slot_clean_for_banks()` & `_erase_slot_and_confirm()` helpers shared across `CanaryRunner` and `ExternalCommandCanaryRunner`, verifying explicit bank flush confirmation, full post-erase slot cleanliness (all 8 flags/counters + expected & reported `state_banks`), pre-run & post-run cleanup, and opt-in `allow_legacy_implicit_kv_flush=False` (default fail-closed; KV-only when explicitly opted in).
- `ExternalCommandCanaryRunner`: requires explicit `suite_sha256` matching pinned `suite_sha256_hint` (no omission fallback), flushes all slots, enforces strict `int` preservation counts, rejects `passed=True` with non-empty `failures`, and enforces explicit per-domain coverage on multi-domain stacks.

### Stage 4 (`src/warp_modeld/verifier.py`, `ledger.py`, `server.py`, `llama_client.py`, `cli.py`, `schemas/modeld-config.example.json`)
- `WarpModeld`: verifies every bundle's `llama_adapter_id`, resolved path, and on-disk SHA-256 against loaded `llama-server` adapters prior to Stage 3 & Stage 4 activation (with `require_loaded_adapter_files=True` default in `cli.py serve`).
- `_flush_all_slots`: fails closed when `/slots` returns an empty `[]` slot list, enforces explicit bank confirmation and post-erase cleanliness across KV, `ssm_recurrent`, and `lattice_horizontal_streams`, verifies exact pre/post-erase slot ID equality (rejecting both missing and unexpected unerased slots) and `not slot.is_processing`, and wires `allow_legacy_implicit_kv_flush: bool = False` consistently across `cli.py`, `WarpModeld`, and both canary runners.
- Atomic Stage 4 mount activation + ledger commit: if `ledger.append("mount", ...)` fails after `set_lora_adapters`, immediately zeros LoRA scales, flushes slots, leaves `_active_bundles` empty, and quarantines the daemon.
- `ledger.py`: strict duplicate-key & no-`NaN` JSONL parsing, rejects whitespace-only tampered files, pre-JSON secret redaction before hashing/signing, full `os.write` loop + `fsync`, and `O_EXCL` + `fsync` read-only archive creation in `repair_ledger`.
- `server.py` & `cli.py`: strict `bool` on `warp_set_learning`, `require_loaded_adapter_files`, and `allow_legacy_implicit_kv_flush`; list check on `bundles`; finite/range checks on `temperature`/`top_p`/`seed`/`max_tokens`/`n_predict`/`n_probs`; case-insensitive `lora` override guard; non-world-accessible `socket_mode` validation with `os.umask(0o177)` around socket bind; and `loads_strict_json` across CLI loaders.
- `llama_client.py`: blocks HTTP redirects (`_NoRedirectHandler`), disables proxy bypass when `require_localhost=True`, and sets `allow_nan=False`.

### Blueprints (`blueprints/`)
- `blueprints/sandbox/warp-sandbox-exec.sh`: pins `/usr/bin/bwrap` via a POSIX multi-hop symlink resolver (blocking `PATH` hijack and macOS/GNU `realpath -e` incompatibility), resolves worktrees via `cd -P && pwd -P` with leading multiple-slash collapsing (`normalize_abs_path`, closing `//` / `///` / `//<protected>` / symlink-to-`/` with `/`) rejecting `/` and protected host paths (including `/var/lib/warp/snapshots`), and supports fail-closed `WARP_SECCOMP_BPF_PATH` / `WARP_REQUIRE_SECCOMP_BPF=1`.
- `blueprints/mkosi/harden-image-modes.sh`: adds `/etc/warp` to the ancestor hardening loop.
- `blueprints/systemd/warp-modeld.service`: adds `SupplementaryGroups=warp-modeld`.
- `blueprints/recovery/warp-recovery.sh`: records `.meta` checkpoints and fails closed (`ERR_RECOVERY_SUBVOL`, exit `126`) unless `WARP_BTRFS_TOPLEVEL_MOUNT` is supplied to atomically swap `@` before `bootctl set-oneshot`.

### Tests & Standalone Non-Importing Verifier Study
- Removed all 3 bare `assert` statements in `tests/` (`tests/test_stage4_rollback_ledger.py`, `tests/test_live_llama_smoke.py`), propagated SSM/lattice fields in `tests/helpers.py`, updated `tests/test_end_to_end_daemon.py` for fail-closed on-disk adapter verification with `-B`, and added `tests/test_trust_boundary_hardening.py` + `tests/test_pr15_review_closures.py` (covering all 41 reviewed single-guard ablations, singleton/multi-adapter composed certificates, leading-slash sandbox escapes, and isolated study R5 execution).
- Added standalone, zero-dependency, non-importing dual-checker verifier study under [`studies/expedition-trust-boundary-verifier/`](./studies/expedition-trust-boundary-verifier/README.md).

## Verification Receipts (`1117bbd`)

- **Full Unit & Hardening Suite (`-B -W error` and `-O -B -W error`):** `PYTHONPATH=src:. python3 -B -W error -m unittest discover -s tests` → **81 tests run — OK (`skipped=1`, 0 regressions, 0 warnings, 0 `__pycache__`)**.
- **Single-Guard Ablation Sweep (isolated `/tmp` copy):** **`41 / 41` (`100.0%`) KILLED, `0` survivors**.
- **Upstream R5 Mutation Testing (`aletheia v2.0.0 mutate --max-mutants 0`):**
  - `src/warp_modeld/certificate.py`: **46/46 (100.0%) KILLED** (`0` survivors)
  - `src/warp_modeld/state_banks.py`: **21/21 (100.0%) KILLED** (`0` survivors)
  - `src/warp_modeld/ledger.py`: **21/21 (100.0%) KILLED**
  - `src/warp_modeld/server.py`: **13/13 (100.0%) KILLED**
- **Standalone Study (`studies/expedition-trust-boundary-verifier/`):**
  - 4-mode isolated R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`) bit-identical: `warp_drive_runtime_audit.py --standalone --json` (`98bf95e1...`), `weft_cross_audit_gate.py --standalone --json` (`8a07a164...`).
  - Standalone R5 suites: `test_warp_drive_runtime_r5.py` (**11/11 OK**), `test_weft_cross_audit_r5.py` (**6/6 OK**).
- **Clean-Room Hygiene (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** **PASS** across repo root (`59` files, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`s, `0` JSON errors, `0` safety findings).
