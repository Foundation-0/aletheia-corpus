## Summary

Closes #11.

Previously, Stage 1 (`verify_stage1`) hashed `bundle.adapter_path` on disk when provided, but `WarpModeld.mount_stack` never compared that file against the `path` reported by `llama-server` on `GET /lora-adapters` for `bundle.llama_adapter_id`. A bundle could hash an arbitrary decoy file on disk while Stage 4 activated a completely different GGUF adapter already loaded at that integer ID on `llama-server`.

This PR enforces strict fail-closed binding between the Stage-1 verified `adapter_path` and the adapter path loaded by `llama-server` both **before Stage 2** and **again in Stage 4 immediately before `POST /lora-adapters`**.

## Root Cause & Before/After Reproducer

Using the exact reproducer from `#11` (a temporary `decoy.gguf` hashed in Stage 1 against `MockLlamaServer`, whose adapter `0` reports `/var/lib/warp/models/adapters/corpus-f16.gguf`):

- **Before (`e3899d3e`):**
  - `mount_stack` succeeded (`adapter_file_verified: True`), executed Stage 2, Stage 3, and Stage 4 (`20` HTTP requests), and set adapter `0` scale to `1.0` even though `decoy.gguf` was not the file reported by the server.
- **After (`08904a74`):**
  - `mount_stack` fails closed **before Stage 2** with `CheckpointMismatchError` (`ERR_CHECKPOINT_MISMATCH`), makes only `1` read-only `GET /lora-adapters` request (`0` `POST` requests), keeps adapter `0` scale at `0.0`, leaves `active_adapters` empty, and records a signed `reject` receipt in the ledger.

## Changes

- **`src/warp_modeld/verifier.py`**:
  - Added `WarpModeld._verify_loaded_adapter_bindings(bundles, loaded)` to validate the server's loaded adapter sequence (rejecting non-sequences/`str`/`bytes`, non-`int`/`bool`/negative IDs, duplicate adapter IDs, missing requested `llama_adapter_id`s, and missing/empty/non-string/NUL/unpaired-UTF-16-surrogate server paths) and verify via `os.path.realpath`, `os.stat`, `stat.S_ISREG`, and `os.path.samestat` that every Stage-1 verified `bundle.adapter_path` resolves to the exact same existing regular file reported by `llama-server`.
  - Runs the binding check right after Stage 1 (**before Stage 2/3/4**) whenever any bundle in the stack specifies `adapter_path`, recording a signed `reject` receipt on failure.
  - Re-runs `_verify_loaded_adapter_bindings` in Stage 4 immediately before `set_lora_adapters` **and** re-hashes every `bundle.adapter_path` with `compute_file_sha256` + `hmac.compare_digest` (wrapping any mid-Stage-4 `OSError` into `CheckpointMismatchError` with a signed `reject` receipt) so mid-mount path swaps, dropped adapter IDs, directory replacements, unreadable files, or Stage-1-to-Stage-4 file byte tampering all fail closed before activation.
- **`src/warp_modeld/llama_client.py`**:
  - Hardened `LlamaServerClient.list_lora_adapters()` to reject non-list payloads, non-dict entries, missing/non-`int`/`bool`/negative/duplicate adapter IDs, missing/`None`/non-string/empty/whitespace/NUL/unpaired-surrogate `path` values, and `bool`/non-numeric/overflowing (`10**400`)/non-finite (`NaN`/`Infinity`) `scale` values with `LlamaClientError`.
- **`src/warp_modeld/fingerprint.py`**:
  - Validated `AdapterBundle.adapter_path` in `__post_init__` to fail closed with `CheckpointMismatchError` on non-string, empty/whitespace, NUL-containing, or unpaired-surrogate paths before touching the filesystem or `llama-server`.
- **`tests/test_weft_zone_alignment.py`**:
  - Updated `test_from_weft_binding_end_to_end_native_mount_without_bridge` (1 line) so `mock.state.adapters[0]["path"]` points at the test's generated `gguf_file` rather than the unrelated default placeholder path.
- **`tests/test_issue11_adapter_path_binding.py`**:
  - Added 7 adversarial regression tests covering the exact `#11` reproducer, positive controls (exact match, relative `..` path, benign symlink in both directions, hardlink to identical inode, multi-adapter stack), negative controls (swapped file with different bytes, separate file with identical bytes, symlink to different target, broken symlink, directory path, non-existent server path, missing `llama_adapter_id`, partial multi-adapter stack mismatch), bundle `adapter_path` validation (including unpaired surrogates), malformed `/lora-adapters` wire payloads (including `10**400` scale overflow and `\ud800` paths), direct stub-client defense-in-depth (including non-regular directory `S_ISREG` checks), and Stage-4 mid-mount swaps (path swap, byte tamper, directory swap, `chmod 0o000` unreadable file, dropped adapter ID).

## Coordination with Open Draft PR `#14` (`#10`) & Scope Boundary on `#11` Part 2

- **Clean mergeability verified via `git merge-tree`:** Zero merge conflicts (`exit 0`) against open Draft PR `#14` (`ef7c292d`), sibling `#12` (`a6d18680`), and sibling `#13` (`d923e0d7`). This PR intentionally avoids duplicating PR `#14`'s `require_adapter_file=True` knob (`cli.py` / `WarpModeld.__init__`). Note that once both `#14` and `#11` are combined, PR `#14`'s two new `MockLlamaServer` test fixtures that create temp `adapter.gguf` files (`tests/test_adapter_file_required.py:_bundle_with_file` and `tests/test_end_to_end_daemon.py:test_real_subprocess_daemon_serve_command`) will simply need `server.state.adapters[0]["path"] = str(adapter_file)` so the mock server reports the hashed file.
- **Architectural boundary on `#11` Part 2 (startup-to-mount window):** Because `llama-server` loads `--lora-scaled <path>:0.0` once at process launch while `warp-modeld` connects to an already-running `llama-server` over HTTP, this PR closes mount-time path mismatch and Stage-1-to-Stage-4 mid-mount TOCTOU completely, while eliminating *pre-mount* on-disk modification between `llama-server` startup and the first mount still requires launching `llama-server` from an immutable read-only content-addressed adapter store (or pinning startup-time digests at server launch) as a follow-up.

## Verification

- **Full test suite across 6 Python execution modes** (`-B`, `-O -B`, `-B -W error`, `-I -B`, `-I -O -B`, `-I -B -W error`): `65` tests discovered (`64` passed, `1` opt-in live `llama-server` smoke test skipped) — **PASS in all 6 modes**.
- **Isolated Issue `#11` regression module (`tests/test_issue11_adapter_path_binding.py`) across 3 `-I` modes** (`-I -B`, `-I -O -B`, `-I -B -W error`): **`7/7` OK in all 3 modes**.
- **Mutation & logic verification across all modified/added guard lines** (`src/warp_modeld/llama_client.py`, `src/warp_modeld/fingerprint.py`, `src/warp_modeld/verifier.py`, run under `-I -O -B`):
  - Guard-deletion mutator: **`15/15` (`100.0%`) KILLED** (`0` survived).
  - AST `BoolOp` flip sweep: **`9/9` (`100.0%`) KILLED** (`0` survived).
  - Individual disjunct-drop sweep: **`21/21` (`100.0%`) KILLED** (`0` survived).
- **Hygiene:** `0` bare `assert`s, `0` CRLF, `0` `__pycache__`, `0` local-path leaks, `0` `.github/` changes.
