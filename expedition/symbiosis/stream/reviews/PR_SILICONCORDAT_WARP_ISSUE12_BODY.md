## Summary

Closes #12.

Previously, `WarpModeld.mount_stack` only compared bundle digests against the daemon's own static JSON config (`RuntimeFlags.from_dict(cfg["runtime_flags"])` and `CheckpointFingerprint.from_dict(cfg["checkpoint"])`). It never queried the running `llama-server` process for live properties, never hashed the base model file loaded by the server, and signed ledger receipts without distinguishing measured fields from config declarations.

This PR adds read-only `GET /props` live attestation and base-model GGUF digest verification before Stage 3/4, fails closed on any drift or malformed `/props` payload, and signs an explicit `measured_fields` vs `declared_fields` inventory inside every ledger `mount` receipt.

## Root Cause & Before/After Reproducer

Using the exact reproducer from `#12` (running `mount_stack` against `MockLlamaServer` and listing every HTTP endpoint touched):

- **Before (`e3899d3e`):**
  - Endpoints touched: `[('GET', '/lora-adapters'), ('GET', '/slots'), ('POST', '/lora-adapters'), ('POST', '/slots/0'), ('POST', '/slots/1'), ('POST', '/v1/chat/completions')]`.
  - No endpoint returned context size, server build commit, or base model path; the base model GGUF was never hashed; context-size or base-model drift between `llama-server` and `modeld.json` passed Stage 1 silently.
- **After (`b876c47f`):**
  - Endpoints touched: `[('GET', '/lora-adapters'), ('GET', '/props'), ('GET', '/slots'), ('POST', '/lora-adapters'), ('POST', '/slots/0'), ('POST', '/slots/1'), ('POST', '/v1/chat/completions')]`.
  - `GET /props` is queried **before** Stage 3 canaries or Stage 4 activation (`0` `POST` requests on any mismatch); `n_ctx`, `build_info` commit, and on-disk `compute_file_sha256(model_path)` are verified fail-closed; and `receipt.details["live_attestation"]` signs exact disjoint `measured_fields` and `declared_fields` lists.

## Changes

- **`src/warp_modeld/llama_client.py`**:
  - Added `LlamaServerProps` dataclass and `LlamaServerClient.get_props()` querying read-only `GET /props`.
  - Hardened `_request()` wire decoding to wrap `UnicodeDecodeError` (invalid UTF-8), `ValueError` (including `json.JSONDecodeError` and `>4,300`-digit integer strings), and `RecursionError` (deeply nested JSON) into `LlamaClientError` so malformed server responses fail closed with signed `reject` ledger receipts.
  - Strictly validates wire payload types: rejects non-dict roots, missing/non-dict `default_generation_settings`, non-`int`/`bool`/`<= 0` `n_ctx`, missing/non-string/empty/whitespace/NUL/unpaired-UTF-16-surrogate `model_path` and `build_info`, and malformed/surrogate optional fields (`total_slots`, `chat_template`, `quantization`, `kv_cache_type`, `ctx_checkpoints`, `swa_checkpoints`) with `LlamaClientError` (formatting integer-type errors safely without calling `repr()` on unbounded untrusted ints).
- **`src/warp_modeld/live_probe.py`** *(new)*:
  - Added `extract_build_commit(build_info)` enforcing canonical `llama.cpp` build-info grammar (`\A(?:b[0-9]+-)?([0-9a-f]{7,64})\Z`), rejecting dirty/unknown/newline/substring-smuggled build strings.
  - Added `LiveAttestationReport` and `verify_live_server_attestation(props, pinned_checkpoint, live_runtime_flags)`:
    - Verifies live `n_ctx == live_runtime_flags.ctx_size` (exact `int`, rejecting `bool`) -> `RuntimeFlagDriftError` on mismatch.
    - Verifies live commit matches `live_runtime_flags.llama_server_commit` via `hmac.compare_digest` (allowing a longer full commit matching the pinned prefix, while rejecting shorter prefixes or differing commits) -> `RuntimeFlagDriftError` on mismatch.
    - Rejects missing/non-string/empty/NUL/unpaired-surrogate `props.model_path`, resolves via `os.path.realpath`, checks regular file (`stat.S_ISREG`), computes `compute_file_sha256` (wrapping any `OSError` into `CheckpointMismatchError`), and verifies against `pinned_checkpoint.weights_sha256` via `hmac.compare_digest` -> `CheckpointMismatchError` on inaccessible/unreadable path, directory, character device, symlink-to-wrong-file, or digest mismatch.
    - Whenever the running server exposes optional `/props` fields (`chat_template`, `quantization`, `kv_cache_type`, `ctx_checkpoints`, `swa_checkpoints`), validates UTF-8/types, verifies them fail-closed, and promotes them from `declared_fields` to `measured_fields`; unexposed fields remain honestly recorded under `declared_fields`.
    - Formats integer-drift diagnostics safely via `type(...).__name__` (never calling `repr()` on unbounded untrusted ints).
- **`src/warp_modeld/verifier.py`** & **`src/warp_modeld/__init__.py`**:
  - Invokes `self.llama_client.get_props()` + `verify_live_server_attestation(...)` inside `mount_stack` before Stage 3 canaries and Stage 4 activation (preserving zero-HTTP Stage 0/1/2 rejection on invalid bundles), records a signed `reject` receipt on drift, attaches `live_attestation` to `MountResult` and `receipt.details["live_attestation"]`, and exports the new symbols cleanly.
- **`tests/mock_llama_server.py`** & **`tests/test_weft_zone_alignment.py`**:
  - Added realistic `GET /props` support to `MockLlamaServer` (writing a temporary base model file cleaned up on `stop()` so the mock server exposes a real hashable `model_path` matching test fixtures), and passed `model_bytes=b"weft-weights-qwen"` in `test_from_weft_binding_end_to_end_native_mount_without_bridge` (1 line).
- **`tests/test_issue12_live_attestation.py`** *(new)*:
  - Added 6 adversarial regression tests covering the exact `#12` reproducer, `measured_fields` vs `declared_fields` ledger verification, `n_ctx` and `build_info` drift/smuggling/prefix controls, base-model GGUF hashing and symlink/directory/unreadable-file/`/dev/null`-device/missing-file controls, extended `/props` promotion and drift rejection, wire parser fuzzing on `get_props()` (including `\ud800` surrogates), HTTP 404 and malformed wire decoding (`b"\xff\xfe\x00"` invalid UTF-8, `5,000`-digit `n_ctx`, deep JSON recursion -> `LlamaClientError` + signed `reject` receipt), and direct defense-in-depth checks (including `bool`-as-`int` and `10**5000` integer inputs).

## Honest Scope & Mergeability Notes

- **Fields not exposed by stock `llama-server /props`:** Stock `llama-server /props` exposes `default_generation_settings.n_ctx`, `build_info`, `model_path`, `total_slots`, and `chat_template`, but does not expose KV cache quantization (`kv_cache_type`), checkpoint flags, `rope_args`, or GGUF header/tokenizer/config hashes. Rather than claiming those as measured, this PR records them explicitly under `declared_fields` in the signed ledger receipt and automatically promotes any extended `/props` field into `measured_fields` if a server exposes it. Eliminating the remaining startup-to-mount on-disk file race on `model_path` still depends on mounting `/var/lib/warp/models` read-only (`ReadOnlyPaths=/var/lib/warp/models` in the shipped systemd units) or launching from a read-only content-addressed digest store.
- **Clean mergeability verified via `git merge-tree`:**
  - Against sibling `#7` zero-dependency live-path fix (`96151652`): `git merge-tree --write-tree` exits **`0`** (zero merge conflicts).
  - Against sibling `#11` adapter-path-binding fix (`08904a74`): `git merge-tree --write-tree` exits **`0`** (zero merge conflicts).
  - Against sibling `#13` Stage-2 GGUF certificate binding fix (`d923e0d7`): `git merge-tree --write-tree` exits **`0`** (zero merge conflicts).

## Verification

- **Full test suite across 6 Python execution modes** (`-B`, `-O -B`, `-B -W error`, `-I -B`, `-I -O -B`, `-I -B -W error`): `64` tests discovered (`63` passed, `1` opt-in live `llama-server` smoke test skipped) — **PASS in all 6 modes**.
- **Isolated Issue `#12` regression module (`tests/test_issue12_live_attestation.py`) across 3 `-I` modes** (`-I -B`, `-I -O -B`, `-I -B -W error`): **`6/6` OK in all 3 modes**.
- **Mutation & logic verification (`-I -O -B`):**
  - Full-module `aletheia v2.0.0 mutate src/warp_modeld/live_probe.py --max-mutants 0`: **`16/16` (`100.0%`) KILLED** (`0` survived, `truncated=False`).
  - Added guard sites in `src/warp_modeld/llama_client.py`: **`11/11` (`100.0%`) KILLED** (`27/27` combined, `0` survived).
  - Exhaustive AST `BoolOp` flip sweep across `live_probe.py` & added `llama_client.py` lines: **`10/10` (`100.0%`) KILLED**.
  - Individual disjunct-drop sweep: **`24/24` (`100.0%`) KILLED**.
- **Hygiene:** `0` bare `assert`s, `0` CRLF, `0` `__pycache__`, `0` local-path leaks, `0` `.github/` changes.
