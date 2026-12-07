# Clean-Room Adversarial Reviews: `Moissanite-Labs/warp-drive` PRs `#59`, `#60`, and `#61`

> **Target Repo:** `Moissanite-Labs/warp-drive` (`isPrivate=false`, live `origin/main @ 6dcf915812c14d37a86e7a5e8bff65517d038a57`; PR merge-base `063aaeeba9638c51c7f3fbb4ea86d5af11a3ee67` for all three PRs).
> **Scope & Method:** Isolated read-only clean-room inspection, 3-mode test replay (`-B`, `-O -B`, `-B -W error`), preregistration commit/digest audit, pairwise `git merge-tree --write-tree` conflict matrix (`15/15` `RC=0` across `main @ 6dcf9158`, PR `#41 @ 0d3b5514`, our staged `A2+A8 @ c8a67278`, and `#59`/`#60`/`#61`), live `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`, diff-line `aletheia v2.0.0 mutate --max-mutants 0`, and zero-shared-code Zone-B adversarial fuzzing.

## Cross-PR Summary & Mergeability Matrix

| PR | Branch / Head SHA | Diff (`GHA_DIFF`) | Preregistration Verified | `merge-tree` vs `main`, `#41`, `A2+A8`, Siblings | Recommended Verdict |
|---|---|---|---:|---|---|
| `#59` | `fix/acceptance-integrity-2026-11-22 @ 22ccaf93` | `3` files `+173/-0` (`GHA=0`) | Exact (`cbe9ba52`, `cdfa62f3...`) | **`5/5` `RC=0`** | **`REQUEST_CHANGES`** (`2` blocking: `WD59-01`, `WD59-02`) |
| `#60` | `fix/data-hygiene-2026-11-22 @ 7369d3ee` | `5` files `+193/-12` (`GHA=0`) | Exact (`2af103b1`, `b63b8be0...`) | **`5/5` `RC=0`** | **`REQUEST_CHANGES`** (`2` blocking: `WD60-01`, `WD60-02`) |
| `#61` | `fix/ledger-live-tail-2026-11-22 @ d01ead3c` | `3` files `+125/-0` (`GHA=0`) | Exact (`84c2f217`, `2c6b339b...`) | **`5/5` `RC=0`** | **`REQUEST_CHANGES`** (`2` blocking: `WD61-01`, `WD61-02`) |

---

## Review 1 — PR `#59` (`fix/acceptance-integrity-2026-11-22 @ 22ccaf939f8b8a08ebd1f4a212bec2a90dff5856`)

**Verdict:** `REQUEST_CHANGES`

### Steelman & Verified Strengths
- **Preregistration & Hygiene:** Preregistration commit `cbe9ba52fea21d96a3a40855ac323dcb11a6e432` precedes the fix commit and matches the recorded SHA-256 `cdfa62f394245ee3d06e2a2bc50c5ecc61227f53ca504a347565a17acd2ac237` verbatim. Diff is tightly scoped (`3` files `+173/-0`, `GHA_DIFF=0`, `0` leaks, `0` CRLF, `0` safety findings; `CodeQL` green; `git merge-tree RC=0` against `main @ 6dcf9158`, `#41`, `A2+A8`, `#60`, `#61`).
- **Tests & Core Fix:** All `unittest`-compatible tests pass across `-B`, `-O -B`, and `-B -W error` (**`128 OK (skipped=2)`** x3), and `tests/test_experiment_controller.py` passes all **`103/103`** test cases x3 via a read-only `pytest` shim (76 pre-existing + 27 new parametrized cases). Core `F3` NaN/Inf fail-open on all 7 scalar gates, adapter/baseline margins, and `rollback_max_logit_diff` is closed cleanly (including `bool` rejection and `float`-subclass `NaN` rejection), and in-place field tampering of `ReceiptLog` blocks `append()`.

### Blocking Findings

#### `WD59-01` [MED/HIGH] — `ReceiptLog.seal()` and `ReceiptLog.append()` crash with uncaught raw exceptions or fail open on whitespace-wiped / boolean-`seq` chains (`src/warp_modeld/experiment.py:983-1040`)
- **Observed:**
  1. **Contradicts PR claim (`"seal uses the same path"`):** `ReceiptLog.seal()` (`L1007-1008`) reads `entries = self.read_all()` and indexes `entries[-1]["entry_sha256"]` *before* calling `self.append(...)`. If the last line is tampered to omit `"entry_sha256"`, `seal()` crashes with uncaught **`KeyError: 'entry_sha256'`** instead of `ControllerError`.
  2. **Uncaught raw exceptions on tampered file contents:** `read_all()` (`L1019-1023`) and `verify_chain()` (`L1026-1040`) do not guard file decoding, strict JSON parsing (`allow_nan=False` / `parse_constant`), or non-dict entries. Tampering `receipts.jsonl` with corrupt JSON (`{bad`), invalid UTF-8 (`b"\xff\xfe\n"`), a 5,000-digit integer, non-dict JSON (`123`), or bare `NaN` crashes `append()` (and `verify_chain()` for non-dict/bare-`NaN`) with uncaught **`JSONDecodeError`**, **`UnicodeDecodeError`**, **4,300-digit `ValueError`**, **`AttributeError`**, or **`ValueError: Out of range float values`** instead of `ControllerError` / `False`.
  3. **Fail-open on whitespace-wiped file & boolean `seq`:** Wiping an existing `receipts.jsonl` to `"   \n"` makes `read_all()` return `[]`, skipping `if entries and not self.verify_chain():` (`L985`) so `append()` silently starts a fresh `seq=1` chain (`verify_chain() == True`). In `verify_chain()` (`L1031`), `entry.get("seq") != index` accepts `"seq": true` (`True == 1`) if `entry_sha256` is recomputed, returning `True`.
- **Live Reproduction:**
  ```bash
  PYTHONPATH=src python3 -B - <<'PY'
  import json, tempfile
  from pathlib import Path
  from warp_modeld.experiment import ReceiptLog, _sha256_canonical

  with tempfile.TemporaryDirectory() as td:
      p = Path(td) / "g.jsonl"
      log = ReceiptLog(p)
      log.append("first", value=1)
      p.write_text('{"seq":1,"event":"first","prev_sha256":"' + "0"*64 + '"}\n', encoding="utf-8")
      try:
          log.seal()
      except Exception as e:
          print("seal_missing_sha:", type(e).__name__, e)  # KeyError: 'entry_sha256'

      p2 = Path(td) / "ws.jsonl"
      log2 = ReceiptLog(p2)
      log2.append("first", value=1)
      p2.write_text("   \n", encoding="utf-8")
      e2 = log2.append("next")
      print("ws_wipe:", e2["seq"], log2.verify_chain())  # 1 True

      body = {"seq": True, "ts_utc": "2026-11-22T00:00:00Z", "event": "first", "prev_sha256": "0"*64}
      p3 = Path(td) / "boolseq.jsonl"
      p3.write_text(json.dumps({**body, "entry_sha256": _sha256_canonical(body)}, sort_keys=True) + "\n")
      print("bool_seq_verify:", ReceiptLog(p3).verify_chain())  # True
  PY
  ```
- **Minimal Fix:** Wrap `read_all()` decoding/parsing (using `parse_constant` rejecting `NaN`/`Infinity`, rejecting whitespace-only non-empty files and non-dict lines -> `ControllerError`), check `type(entry.get("seq")) is int` and `isinstance(entry, dict)` inside `verify_chain()`, and call `verify_chain()` in `seal()` before indexing `entries[-1]["entry_sha256"]`.

#### `WD59-02` [MED] — `_require_number`, `_require_int`, and margin iteration crash with uncaught `OverflowError`, 4,300-digit `ValueError`, or `TypeError` (`src/warp_modeld/experiment.py:167-178, 746-751`)
- **Observed:**
  - `apply_acceptance_policy` with `task_top1=10**400` or `margins_adapter=(10**400, ...)` passes `isinstance(value, (int, float))` and crashes at `math.isfinite(float(value))` (`L170`) with uncaught **`OverflowError: int too large to convert to float`** instead of `ControllerError`.
  - `_require_number((10**5000,), ...)` and `_require_int((10**5000,), ...)` interpolate `{value!r}` (`L169, L177`), crashing with uncaught **4,300-digit `ValueError`** instead of `ControllerError`.
  - `margins_adapter=None` or `margins_baseline=123` crashes at `enumerate(margins)` (`L750`) with uncaught **`TypeError`** instead of `ControllerError`.
- **Minimal Fix:** Guard `isinstance(value, int) and value.bit_length() > 1023` before `float(value)` (or catch `OverflowError` -> `ControllerError`), format non-primitive/oversized values with `type(value).__name__` instead of `{value!r}`, and validate `isinstance(margins, Sequence) and not isinstance(margins, (str, bytes))` before iterating.

### Non-Blocking Observations
- **Adjacent `F3` sibling in the same file (`experiment.py:904, 940`):** `check_control()` still compares `abs(measurements.task_top1 - BASE_TOP1) > BASE_TOP1_TOLERANCE` and `measurements.task_top1 >= BASE_TOP1` without `_require_number`, so `task_top1=float("nan")` returns **`PolicyVerdict(verdict='CONTROL_PASS', ...)`** on `base-control` and expected-failure `REJECT` on `regressed-control`. Outside PR `#59`'s preregistered `apply_acceptance_policy` scope, so non-blocking here, but worth closing in a 2-line follow-up.
- **Test assertions (`tests/test_experiment_controller.py`):** PR `#59` adds `7` bare `assert`s (total `121` in this `pytest`-only file; `src/warp_modeld/experiment.py` and `audits/acceptance-integrity-2026-11-22.md` both pass `aletheia audit-check` cleanly).

---

## Review 2 — PR `#60` (`fix/data-hygiene-2026-11-22 @ 7369d3eeb56df1dd99af894a81a273cfd9ae8648`)

**Verdict:** `REQUEST_CHANGES`

### Steelman & Verified Strengths
- **Preregistration, Hygiene & Mutation:** Preregistration commit `2af103b1738483a951914317d20bfad13d5b8e94` precedes the fix commit and matches SHA-256 `b63b8be008ef272e7bbb4c4c7fba123a55767a9141bb2bd325ed26cd67a33f77` verbatim. All `5/5` changed files (`+193/-12`, `GHA_DIFF=0`) pass `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` (`0` bare asserts, `0` leaks, `0` CRLF, `0` safety findings; `CodeQL` green; `git merge-tree RC=0` against `main @ 6dcf9158`, `#41`, `A2+A8`, `#59`, `#61`).
- **Tests & Core Fix:** Focused suites (`tests.test_cerebras_client` + `tests.test_llama_client_data_hygiene`: **`57/57 OK`** x3) and full `unittest` suite (**`139 OK (skipped=2)`** x3) pass across `-B`, `-O -B`, and `-B -W error`. Diff-line live `aletheia v2.0.0 mutate` kills **`2/2` (`llama_client.py`) + `1/1` (`cerebras_client.py`) = `3/3` (`100.0%`)**, and every `json.dumps` call in `cerebras_client.py` routes through `_json_dumps(..., allow_nan=False)`.

### Blocking Findings

#### `WD60-01` [HIGH] — `_require_adapter_scale` crashes with uncaught `OverflowError` on large integers (`10**400`), and adapter list/set paths leak raw `KeyError`/`TypeError`/4,300-digit `ValueError` (`src/warp_modeld/llama_client.py:78-84, 207, 213-220`)
- **Observed:**
  1. `_require_adapter_scale` (`L80`) checks `if type(value) not in (int, float) or not math.isfinite(float(value)):`. For `value = 10**400` (or `10**5000`), `type(value) in (int, float)` is `True`, and `float(value)` raises uncaught **`OverflowError: int too large to convert to float`** instead of `LlamaClientError` in both `list_lora_adapters()` and `set_lora_adapters()`.
  2. `set_lora_adapters()` (`L214-219`) does not validate that each `item` is a `dict` containing `"id"` and `"scale"`, raising uncaught **`KeyError`** or **`TypeError`** instead of `LlamaClientError`.
  3. `list_lora_adapters()` (`L207`) calls `str(entry.get("path", ""))`, which raises uncaught **4,300-digit `ValueError`** if `"path"` is `10**5000`.
- **Live Reproduction:**
  ```bash
  PYTHONPATH=src python3 -B - <<'PY'
  from warp_modeld.llama_client import LlamaServerClient, _require_adapter_scale

  for label, fn in (
      ("scale_10e400", lambda: _require_adapter_scale(10**400)),
      ("set_missing_scale", lambda: LlamaServerClient("http://127.0.0.1:8080").set_lora_adapters([{"id": 1}])),
      ("set_non_dict", lambda: LlamaServerClient("http://127.0.0.1:8080").set_lora_adapters(["bad"])),
  ):
      try:
          fn()
      except Exception as e:
          print(label, "->", type(e).__name__, e)
  PY
  # scale_10e400 -> OverflowError int too large to convert to float
  # set_missing_scale -> KeyError 'scale'
  # set_non_dict -> TypeError string indices must be integers, not 'str'
  ```
- **Minimal Fix:** In `_require_adapter_scale`, bound `if type(value) is int and value.bit_length() > 1023: raise LlamaClientError(...)` before `float(value)` (matching `cerebras_client.py:174`); validate `isinstance(item, dict) and "id" in item and "scale" in item` in `set_lora_adapters` and `isinstance(path, str)` in `list_lora_adapters`.

#### `WD60-02` [HIGH] — Direct `F10` bypass in `validate_propose_context` via `float` subclass (`SubFloat("nan")` / `SubFloat("inf")`) + uncaught 4,300-digit `ValueError` on huge-int constraint keys/values (`src/warp_modeld/cerebras_client.py:340-346`)
- **Observed:**
  1. **Direct `F10` bypass:** Line 341 checks `isinstance(value, (str, int, float, bool))` (accepting `class SubFloat(float): pass`), while Line 343 checks `type(value) is float` (`False` for `SubFloat`). Passing `constraints={"max": SubFloat("nan")}` or `SubFloat("inf")` **passes `validate_propose_context` cleanly** and then crashes downstream inside `_json_dumps(..., allow_nan=False)` with uncaught **`ValueError: Out of range float values are not JSON compliant`** instead of `CerebrasSchemaError`.
  2. **Raw 4,300-digit `ValueError` DoS:** `constraints={10**5000: "x"}` formats `f"constraint {key!r} ..."` (`L342`), raising uncaught **4,300-digit `ValueError`** instead of `CerebrasSchemaError`. `constraints={"max": 10**5000}` **passes `validate_propose_context`** (`bit_length=16610`) and then crashes `propose_candidate()` at `_json_dumps(cleaned)` (`L647`) with uncaught **4,300-digit `ValueError`**.
- **Live Reproduction:**
  ```bash
  PYTHONPATH=src python3 -B - <<'PY'
  from warp_modeld.cerebras_client import validate_propose_context, _json_dumps

  class SubFloat(float):
      pass

  ctx = {"task_summary": "s", "baseline_metrics": {"m": 0.5}}
  cleaned = validate_propose_context({**ctx, "constraints": {"max": SubFloat("nan")}})
  print("SubFloat('nan') ACCEPTED by validate_propose_context:", cleaned["constraints"])
  try:
      _json_dumps(cleaned)
  except Exception as e:
      print("_json_dumps raised:", type(e).__name__, e)

  cleaned_big = validate_propose_context({**ctx, "constraints": {"max": 10**5000}})
  print("10**5000 ACCEPTED bit_length:", cleaned_big["constraints"]["max"].bit_length())
  try:
      _json_dumps(cleaned_big)
  except Exception as e:
      print("_json_dumps big raised:", type(e).__name__, str(e)[:80])
  PY
  ```
- **Minimal Fix:** Require exact scalar types `type(key) is str` and `type(value) in (str, int, float, bool)` in `L341`, use `_describe_value(key)` in error formatting, and reject `type(value) is int and value.bit_length() > 1023` (or `2048`) with `CerebrasSchemaError`.

### Non-Blocking Observations
- `LlamaServerClient.chat_completion` (`L332`) and `LlamaServerClient.completion` (`L361`) still coerce per-request LoRA entries via raw `[{"id": int(a["id"]), "scale": float(a["scale"])} for a in lora]`, accepting `id=True -> 1` and `scale="1.0" -> 1.0`. Routing those two lines through `_require_adapter_id` and `_require_adapter_scale` would make the entire `llama_client.py` adapter surface consistent.

---

## Review 3 — PR `#61` (`fix/ledger-live-tail-2026-11-22 @ d01ead3c91abac38bcdb6ee5d8207803b07a034c`)

**Verdict:** `REQUEST_CHANGES`

### Steelman & Verified Strengths
- **Preregistration & Hygiene:** Preregistration commit `84c2f2171315e2d314e091ce03c86245c6da1b61` precedes the fix commit and matches SHA-256 `2c6b339ba7e144a1312a759d1d6e5dc6645ae8cd98bfc6438e85462fb669537d` verbatim. All `3/3` changed files (`+125/-0`, `GHA_DIFF=0`) pass `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` (`0` bare asserts, `0` leaks, `0` CRLF, `0` safety findings; `CodeQL` green; `git merge-tree RC=0` against `main @ 6dcf9158`, `#41`, `A2+A8`, `#59`, `#60`).
- **Tests & Tail-Drift Logic:** Focused tests (`tests.test_ledger_live_tail` + `tests.test_stage4_rollback_ledger`: **`9/9 OK`** x3) and full `unittest` suite (**`130 OK (skipped=2)`** x3 across `-B`, `-O -B`, `-B -W error`) pass cleanly. Independent adversarial probes confirmed that `_require_undisturbed_tail()` correctly raises `LedgerTamperError` on unlinked file, truncated chain, external append on live handle, external write on fresh `count==0` handle, same-length re-signed chain replacement, whitespace-only wipe, 5,000-digit integer JSON, bare `NaN`, duplicate JSON key, and deep JSON, while clean reopen appends `seq=3` cleanly.

### Blocking Findings

#### `WD61-01` [HIGH] — Non-UTF-8 byte tamper and non-ASCII hash/signature tamper escape `LedgerTamperError` with uncaught `UnicodeDecodeError`, `TypeError`, or `IsADirectoryError` (`src/warp_modeld/ledger.py:133, 199, 258-260, 283-285, 349`)
- **Observed:** `_require_undisturbed_tail()` delegates to `LedgerVerifier.verify_file(self.path, self.signer)` on every live `SignedLedger.append()`. Three on-disk tamper modes crash the live handle with raw exceptions instead of `LedgerTamperError`:
  1. **Non-UTF-8 tamper:** Overwriting the ledger with `b"\xff\xfe\x00\n"` crashes at `L199` (`file_path.read_text(encoding="utf-8")`) with uncaught **`UnicodeDecodeError`**.
  2. **Non-ASCII hash/signature tamper:** Replacing `prev_receipt_sha256`, `receipt_sha256`, or `signature` on disk with `"\u00e9" * 64` crashes inside `hmac.compare_digest(...)` (`L259`, `L284`, `L133`) with uncaught **`TypeError: comparing strings with non-ASCII characters is not supported`**.
  3. **Directory substitution:** Replacing `self.path` with a directory crashes at `L199` with uncaught **`IsADirectoryError`**.
- **Live Reproduction:**
  ```bash
  PYTHONPATH=src python3 -B - <<'PY'
  import json, tempfile
  from pathlib import Path
  from warp_modeld.ledger import HmacSha256Signer, SignedLedger

  signer = HmacSha256Signer(b"test-ledger-key-32-bytes-000000000000", key_id="warp-test-hmac-v1")
  with tempfile.TemporaryDirectory() as td:
      p1 = Path(td) / "utf8.jsonl"
      l1 = SignedLedger(p1, signer)
      l1.append("mount", checkpoint_fingerprint_sha256="a"*64, runtime_flags_sha256="b"*64, slot_manifest_digest=None)
      p1.write_bytes(b"\xff\xfe\x00\n")
      try:
          l1.append("reject", checkpoint_fingerprint_sha256="a"*64, runtime_flags_sha256="b"*64, slot_manifest_digest=None)
      except Exception as e:
          print("bad_utf8 ->", type(e).__name__, e)  # UnicodeDecodeError

      p2 = Path(td) / "nonascii.jsonl"
      l2 = SignedLedger(p2, signer)
      l2.append("mount", checkpoint_fingerprint_sha256="a"*64, runtime_flags_sha256="b"*64, slot_manifest_digest=None)
      rec = json.loads(p2.read_text(encoding="utf-8").splitlines()[0])
      rec["receipt_sha256"] = "\u00e9" * 64
      p2.write_text(json.dumps(rec, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")
      try:
          l2.append("reject", checkpoint_fingerprint_sha256="a"*64, runtime_flags_sha256="b"*64, slot_manifest_digest=None)
      except Exception as e:
          print("nonascii_sha ->", type(e).__name__, e)  # TypeError
  PY
  ```
- **Minimal Fix:** In `LedgerVerifier.verify_file`, reject non-files (`if not file_path.is_file(): raise LedgerTamperError(...)`) and catch `UnicodeDecodeError` -> `LedgerTamperError`; validate `val.isascii()` before `hmac.compare_digest` in `verify_file` (`L258, L283`) and `HmacSha256Signer.verify` (`L133`).

#### `WD61-02` [MED] — `3/4` (`75%`) of PR `#61`'s new tail-comparison guards in `_require_undisturbed_tail` are untested and survive live `aletheia mutate` (`src/warp_modeld/ledger.py:350-357`, `tests/test_ledger_live_tail.py`)
- **Observed:** Running live `aletheia v2.0.0 mutate --max-mutants 0` on `src/warp_modeld/ledger.py` against `tests.test_ledger_live_tail` and `tests.test_stage4_rollback_ledger` yields only **`1/4` (`25.0%`) KILLED** across PR `#61`'s diff lines: mutants on **`L351` (`if on_disk:` when `self.count == 0`)**, **`L354` (`if not on_disk or on_disk[-1].seq != self.count:`)**, and **`L356` (`if on_disk[-1].receipt_sha256 != self._prev_hash:`) ALL SURVIVE** because `test_tamper_after_open_blocks_append` corrupts line 0's body, aborting inside `LedgerVerifier.verify_file` at `L349` before lines `350–357` are ever reached.
- **Minimal Fix:** Add unit tests in `tests/test_ledger_live_tail.py` covering: (1) external write on a fresh `count == 0` handle (`L351`), (2) truncation/unlink and external append on an active handle (`L354`), and (3) replacing the file with a different valid chain of identical length signed with the same key (`L356`), bringing diff-line mutation kill rate to `4/4` (`100.0%`).

### Non-Blocking Observations
- **Concurrency / TOCTOU scope boundary:** `_require_undisturbed_tail()` (`L376`) and `os.open(self.path, os.O_WRONLY | os.O_CREAT | os.O_APPEND)` (`L434`) have no advisory file lock (`fcntl.flock`), so concurrent writers can still race between verify and append; noting single-writer assumption alongside the full-file read note in `audits/ledger-live-tail-2026-11-22.md` keeps scope boundaries explicit.
- `L356` uses `!=` instead of `hmac.compare_digest` (both values are validated lowercase hex SHA-256 digests, so non-blocking).

---

## Independent Verification Receipts

- **Audited File `wc -lc` & SHA-256:**
  - PR `#59` (`22ccaf93`, tree `9beaaeaf`): `audits/acceptance-integrity-2026-11-22.md` (`55` L, `2,744` B, `1fea306d...`), `src/warp_modeld/experiment.py` (`1,492` L, `59,030` B, `feb852f3...`), `tests/test_experiment_controller.py` (`1,021` L, `35,720` B, `800bb9e4...`).
  - PR `#60` (`7369d3ee`, tree `ee706853`): `audits/data-hygiene-2026-11-22.md` (`53` L, `2,713` B, `a6cbbabb...`), `src/warp_modeld/cerebras_client.py` (`694` L, `31,592` B, `d66165fc...`), `src/warp_modeld/llama_client.py` (`370` L, `14,347` B, `5a5cf806...`), `tests/test_cerebras_client.py` (`651` L, `28,771` B, `391b5413...`), `tests/test_llama_client_data_hygiene.py` (`65` L, `2,293` B, `e589be79...`).
  - PR `#61` (`d01ead3c`, tree `535ced4f`): `audits/ledger-live-tail-2026-11-22.md` (`49` L, `2,410` B, `cf9d8043...`), `src/warp_modeld/ledger.py` (`497` L, `18,803` B, `dcec1b1f...`), `tests/test_ledger_live_tail.py` (`62` L, `2,264` B, `7fc0ef5f...`).
- **Pairwise `git merge-tree --write-tree` (`15/15` `RC=0`):**
  - `#59`: vs `main` (`f7a1e980`), `#41` (`b287d792`), `A2+A8` (`7b2f31b2`), `#60` (`28564fba`), `#61` (`9f674c46`).
  - `#60`: vs `main` (`d64078f4`), `#41` (`bf61f937`), `A2+A8` (`4bce3998`), `#59` (`28564fba`), `#61` (`258aaf3b`).
  - `#61`: vs `main` (`e5c49b99`), `#41` (`22aff0d3`), `A2+A8` (`5b902298`), `#59` (`9f674c46`), `#60` (`258aaf3b`).
