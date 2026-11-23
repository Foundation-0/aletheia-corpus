# Clean-Room Re-Review & Live-State Audit — `Moissanite-Labs/warp-drive#11` (`fd24d751`)

- **Repository & Visibility:** `Moissanite-Labs/warp-drive` (`isPrivate=false`, `PUBLIC`).
- **PR State & Head:** `PR #11` (*"lane 7: independent verifier and audit log for deployment, rejection, and rollback"*, `@ahrazzle`, `OPEN`, `isDraft=false`, `MERGEABLE`), **`HEAD=fd24d75193b3005aab414dc9d95c32156f586fb7`**, **`TREE=25583ff9ee76ad5992bfa53543469391c73991e2`**, `baseRefName=main` (`baseRefOid=38a7072f8d23fe865b4d48d1da285a6db4fc14d1`), `updatedAt=2026-11-23T00:26:01Z`.
- **Live `origin/main` Snapshot:** `4653d62e520586d1e2b94efa04544438634b7633` (post-`PR #59`).
- **Workflow / Hygiene Scope:** `6` add-only files (`+2,133/-0`, `98,703` B) strictly under `tools/lane7_verify/`, **`GHA_DIFF=0`**.
- **CRITICAL LIVE-STATE DUPLICATE-POST GUARDRAIL:** **`HEAD=fd24d751` has `0` new commits** since `@abu-aska`'s active **`CHANGES_REQUESTED`** review (`2026-11-22T20:29:42Z`). The `2026-11-23T00:26:01Z` `updatedAt` timestamp was caused by `@ahrazzle` (`sparky-118`, the PR author) posting a `COMMENTED` self-re-review independently confirming all `7/7` of `@abu-aska`'s blockers (`1` broken golden fixture + `6` Zone-B/fail-open/crash items + `AUDIT_LOG.md:291` home-tilde path).
- **Recommended GitHub Action:** **DO NOT double-post a duplicate `REQUEST_CHANGES` on unchanged head `fd24d751`.** Either hold the `6` brand-new defects below (`WD11R2-NEW-01..06`) to verify against R2 once `@ahrazzle` pushes, or post only the concise **Incremental Addendum (`COMMENT`)** in Section 4 so `@ahrazzle` can close all `7` prior blockers + all `6` new defects in one clean R2 commit.

---

## 1. Live Metadata, Merge-Tree Matrix & File Digests (`fd24d751`)

### Pairwise `git merge-tree --write-tree` Matrix (`7/7` `RC=0`)

| Target Ref | Merge-Tree Exit Code | Resulting Tree SHA |
| :--- | :---: | :--- |
| `origin/main` (`4653d62e`, post-`#59`) | `0` | `077a691c4da0cf63e9f4172ec226d57a215d836e` |
| `PR #41` (`0d3b5514`) | `0` | `9c525fe9e7e31adb567107464b42b9f53d50f398` |
| `PR #60` (`7369d3ee`) | `0` | `4f7feaa85b04220ea5172824c97a2efc5c19c951` |
| `PR #61` (`d01ead3c`) | `0` | `1950b1cdf653be08b99ae133346e2924fe7c27fc` |
| `PR #62` (`refs/pull/62/head`) | `0` | `deba261d17e1c8e1370946df5d212f46a027ddaf` |
| `PR #63` (`refs/pull/63/head`) | `0` | `d296042b4cf50965e4d8c4f1cf46e0a9e670e6f0` |
| `PR #64` (`A2+A8 @ db954b47`) | `0` | `7cdd8a600c63d6f96d01cb220ede362d820a9c3d` |

### Exact `wc -lc` & SHA-256 of All `6/6` PR Files

| File | Lines | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `tools/lane7_verify/AUDIT_LOG.md` | 422 | 21,782 | `80e3c8f84b266cc2d298b955ee5e45f6cc6f12a06d34843b0dc06dff32ea5a6d` |
| `tools/lane7_verify/README.md` | 49 | 2,011 | `8a649275782bc9a7be4ce3257ab524ff8fd2477eb33954ff0a43ab76de2a21ec` |
| `tools/lane7_verify/verify.py` | 718 | 35,597 | `00d643f33b464250ea2c7a5c1915eee11b91d375ba26dbf2287c93f37b469d76` |
| `tools/lane7_verify/tests/test_lane7_verify.py` | 857 | 37,030 | `63cae9d19802eb2bb1e2ea386275242b1169795d4d057d9a42594608b19a19db` |
| `tools/lane7_verify/tests/fixtures/README.md` | 13 | 576 | `61b759a07f38c094f74a01f5418dc94a35a792ef664185b70059f13f73ea0628` |
| `tools/lane7_verify/tests/fixtures/receipt.json` | 74 | 1,707 | `84d68500638cce27f5a8799eafd4fb4f3f89ce28d359c33fb97d87e7338d140f` |

---

## 2. Independent Live Verification (Steelman & Baseline Receipts)

- **Zero-import isolation & zero bare `assert`s in `verify.py`:** Confirmed `verify.py` uses Python stdlib only, imports nothing from `warp_modeld`, and contains `0` bare `assert` statements.
- **3-mode isolated `-I` live contract parity against `origin/main @ 4653d62e`:**
  - `python3 -I -B`, `-I -O -B`, and `-I -B -W error` on `verify.py contract --exp-dir experiments/demo-2026-11-22` all return identical `rc=0`:
    `{"check": "contract", "evidence": "exact: 10 file digests + combined suite digest match the manifest. Versions and suite counts agree. Manifest sha256=63aae13a28d384e42d037843a1988d5c70e277d7ce13508d568d8c3ff97324a9", "verdict": "VERIFIED"}`.
- **Live `cerebras-bounds` discrimination (`origin/main` vs `PR #64` `A2+A8 @ db954b47`):**
  - Against live `origin/main @ 4653d62e`: returns **`FALSIFIED` (`rc=1`)** (detecting stale `rank`, `target_layer`, `strength`, and missing `lambda`).
  - Against `PR #64` (`db954b47`): returns **`VERIFIED` (`rc=0`)** (`"candidate bounds match the frozen contract"`).
- **3-mode isolated test execution (`test_lane7_verify.py` via stdlib `pytest` shim, since `pytest` is absent locally):**
  - `-I -B` and `-I -B -W error`: `47` passed, `1` skipped (`test_golden_fixtures_against_frozen_contract` without `LANE7_EXP_DIR`), `1` failed (`test_suite_is_red_under_optimized_python` spawns `python -O -m pytest`).
  - `-I -O -B`: fails closed cleanly on import with `RuntimeError: test_lane7_verify.py needs assert statements: do not run it under python -O`.
- **Golden fixture status vs live `origin/main @ 4653d62e` (confirming Prior Blocker #1):**
  - `verify.py receipt` -> `FALSIFIED` (`rc=1`: `"manifest_sha256 does not match the recomputed manifest digest"`).
  - `verify.py policy` -> `FALSIFIED` (`rc=1`: `"independent policy says REJECT (failed gates: ['margin_adapter_length', 'margin_baseline_length']), receipt claims ACCEPT"`).
- **`aletheia v2.0.0 audit-check tools/lane7_verify --strict-ancestors --safety-scan`:** `FAIL` with `108` bare `assert`s (all inside `test_lane7_verify.py`, `0` in `verify.py`), `0` CRLF, `0` pycache, `0` path leaks, and `1` safety-surface finding (`AUDIT_LOG.md:291` tilde-prefixed scratch script path).

---

## 3. Six Brand-New Live-Reproduced Defects (`WD11R2-NEW-01..06`, Missed by Both `20:29Z` and `00:26Z` Reviews)

All `7/7` items in `@abu-aska`'s `20:29Z` `CHANGES_REQUESTED` review (and independently confirmed in `@ahrazzle`'s `00:26Z` self-review) remain open on unchanged `fd24d751`. In addition, adversarial Zone-B probing of every subcommand in `tools/lane7_verify/verify.py` live-reproduced **`6` additional defects** not covered by those 7 items:

1. **`WD11R2-NEW-01` [HIGH — Fail-Open] `check_cerebras_bounds` returns `VERIFIED` when `eta` and `lora_scale` are omitted (`verify.py:480-498`):**
   - Lines `489` and `493` gate the `eta` and `lora_scale` checks on `and "strength" in props`, and never check `eta`'s min/max against `eta_range`, `lambda`'s allowed values, or `lora_scale`'s enum.
   - **Live repro:** A schema `{"properties": {"rank": {"enum": [8]}, "target_layer": {"const": 31}, "lambda": {}, "quantization": {"enum": ["bf16"]}}}` (omitting `eta`, `lora_scale`, and `required` completely) returned **`VERIFIED` (`rc=0`)**: `"candidate bounds match the frozen contract"`. Passing `[]` crashes `L480` with uncaught `AttributeError: 'list' object has no attribute 'get'`.
   - **Minimal fix:** Validate `type(schema) is dict` and `type(props) is dict`, require `"eta" in props` and `"lora_scale" in props` unconditionally (separately rejecting `"strength" in props`), and check `eta` bounds against `manifest["allowed_candidate_knobs"]["eta_range"]` and `lora_scale` against allowed scales.

2. **`WD11R2-NEW-02` [HIGH — Fail-Open Exit Code `0`] `check_policy` returns `UNVERIFIED` (CLI exit `0`) on corrupt / `NaN` / `5,000`-digit candidate receipts (`verify.py:512-518, 714`):**
   - `check_policy` catches `(OSError, ValueError, KeyError, TypeError)` across *both* contract files and the candidate receipt and emits `"verdict": "UNVERIFIED"`, while `main()` (`L714`) exits `0` whenever no check is `FALSIFIED`.
   - **Live repro:** Running `verify.py policy --measurements <nan_receipt.json> --exp-dir experiments/demo-2026-11-22` prints `{"check": "policy", "evidence": "cannot load inputs: non-strict JSON constant: NaN", "verdict": "UNVERIFIED"}` and **exits `0`** (same for a `5,000`-digit integer receipt).
   - **Minimal fix:** Load frozen contract files (`thresholds.json`, `controls.json`, `safety_canaries.json`) in a separate `try/except` (`UNVERIFIED`), and fail closed with `"verdict": "FALSIFIED"` (exit `1`) whenever the candidate receipt itself fails strict JSON parsing or schema validation.

3. **`WD11R2-NEW-03` [HIGH — Schema Enforcement Bypass] `_validate_against_schema` silently ignores `additionalProperties: false` and `items` (`verify.py:270-309`):**
   - Live `experiments/demo-2026-11-22/receipt.schema.json` enforces `"additionalProperties": false` on every object and `"items": {"type": "number"}` on `margins_adapter` / `margins_baseline`, yet `_validate_against_schema` only checks `const`, `enum`, `type`, `maximum`, `required`, and `properties`.
   - **Live repro:** Injecting `"extra_smuggled_field": "bypass_additionalProperties_false"` into a valid receipt returns **`VERIFIED` (`rc=0`)** in `check_receipt`; setting `"margins_adapter": ["not_a_number", true, null]` also returns **`VERIFIED` (`rc=0`)** in `check_receipt`!
   - **Minimal fix:** In `_validate_against_schema`, when `schema.get("additionalProperties") is False` on a `dict`, reject any key not in `schema.get("properties", {})`; when `"items"` is present on a `list`, recurse into each element `f"{path}[{idx}]"`.

4. **`WD11R2-NEW-04` [HIGH — Uncaught Crashes] `UnicodeDecodeError`, `FileNotFoundError`, `AttributeError`, and `TypeError` escape across `check_receipt_log`, `check_config_digests`, `check_contract`, and `check_receipt` (`verify.py:124, 128, 140, 320, 326, 336, 352, 390`):**
   - **Live repros:**
     - `check_receipt_log` (`L352`) and `check_config_digests` (`L390`) catch only `OSError`; raw bytes `b"\xff\xfe\x00\n"` crash **both** with uncaught `UnicodeDecodeError`.
     - `check_contract` (`L128`, `L140`) reads suite files outside `try/except` and slices `digests[key][:12]` (`L124`) unconditionally: a missing suite file crashes with uncaught `FileNotFoundError` instead of `FALSIFIED`, and a non-string digest (`"task": 12345`) crashes with uncaught `TypeError: 'int' object is not subscriptable`.
     - `check_receipt` (`L320`, `L326`, `L336`) crashes with uncaught `AttributeError` on root `[]` or `{"candidate": null}`, and uncaught `TypeError: '<=' not supported between instances of 'float' and 'str'` on `{"candidate": {"config": {"eta": "not_a_float", "rank": 8, "target_layer": 31, "lora_scale": 1.0}}}` because `_validate_against_schema` does not guard `L336`.
   - **Minimal fix:** Catch `(OSError, UnicodeDecodeError, ValueError)` on all file reads, guard `type(...) is dict` / `type(...) is str` / `type(...) in (int, float)` before slicing, indexing, or comparing, and return `FALSIFIED` cleanly.

5. **`WD11R2-NEW-05` [MED — Uncaught Numeric Crashes] `OverflowError` on valid `<4,300`-digit ints (`10**400`) and `ZeroDivisionError` in `check_leakage` (`verify.py:210, 232, 583, 594, 602`):**
   - **Live repros:**
     - `check_margins` (`L232`): `margin = 10**400` crashes `float(res["margin"])` with uncaught `OverflowError: int too large to convert to float`.
     - `check_policy` (`L583`, `L594`, `L602`): `base-control` with `task.top1 = 10**400` crashes `abs(t["top1"] - base)` with uncaught `OverflowError`.
     - `check_leakage` (`L210`): `held_out_ids = []` crashes `100.0 * len(leaked) / len(held)` with uncaught `ZeroDivisionError`.
   - **Minimal fix:** Parse finite numeric inputs through a single helper catching `OverflowError` (rejecting non-finite/huge ints as `FALSIFIED`), and guard `len(held) == 0` in `check_leakage`.

6. **`WD11R2-NEW-06` [MED — Type Collision] `check_config_digests` conflates `int` and `str` `candidate_id` values (`verify.py:415, 418, 424`):**
   - **Live repro:** A log with `candidate_proposed(candidate_id=1)` -> `candidate_digest_recorded(candidate_id="1")` -> `evaluated(candidate_id=1)` returns **`VERIFIED` (`rc=0`)** because `str(...)` coerces `1` and `"1"` identically (extending prior finding #5 on `None -> "None"`).
   - **Minimal fix:** Enforce `type(cid) is str and bool(cid.strip())` (no `str(...)` coercion) on every `candidate_proposed`, `candidate_digest_recorded`, and `evaluated` event.

---

## 4. Optional Incremental Addendum (`COMMENT` Only — DO NOT Post Duplicate `REQUEST_CHANGES` on Unchanged `fd24d751`)

> *Hold until R2 is pushed, or post as a short `COMMENT` addendum only if authorized before R2 so `@ahrazzle` can fold these 6 catches into the upcoming R2 fix commit alongside the 7 confirmed items:*

Thanks for the thorough self-re-review at `fd24d75` confirming all 7 items above! Before you push R2, we ran one more Zone-B pass across all subcommands in `tools/lane7_verify/verify.py` (against post-`#59` `main @ 4653d62` and `PR #64 @ db954b47`, all `7/7` merge-trees clean) and reproduced 6 additional edge cases worth folding into the same R2 commit so you don't need an R3:

1. **`check_cerebras_bounds` (`verify.py:489-494`):** `if "eta" not in props and "strength" in props:` (and same for `lora_scale`) returns `VERIFIED` if a schema simply omits `eta` and `lora_scale` without carrying `strength` (and `[]` crashes `L480` with `AttributeError`). Please require `"eta"` and `"lora_scale"` unconditionally and check `eta` bounds against `eta_range`.
2. **`check_policy` (`verify.py:517-518, 714`):** Corrupt / `NaN` / `5,000`-digit candidate receipts hit `except (OSError, ValueError, ...)` and return `UNVERIFIED` with CLI exit code `0` instead of `FALSIFIED` (exit `1`). Please separate contract-load errors (`UNVERIFIED`) from candidate-receipt parse errors (`FALSIFIED`).
3. **`_validate_against_schema` (`verify.py:270-309`):** Live `receipt.schema.json` sets `"additionalProperties": false` and `"items": {"type": "number"}`, but both keywords are currently ignored — extra top-level keys and `margins_adapter: ["not_a_number", true, null]` return `VERIFIED` in `check_receipt`.
4. **Uncaught file/type crashes (`verify.py:124, 128, 140, 320, 326, 336, 352, 390`):** Invalid UTF-8 (`b"\xff\xfe\x00\n"`) crashes both `check_receipt_log` and `check_config_digests` with uncaught `UnicodeDecodeError`; a missing suite file crashes `check_contract` at `L128` with uncaught `FileNotFoundError` and a non-string digest (`12345`) crashes `L124` with `TypeError`; `check_receipt` crashes with `AttributeError`/`TypeError` on `[]`, `{"candidate": null}`, or `"eta": "not_a_float"`.
5. **Uncaught `OverflowError` & `ZeroDivisionError` (`verify.py:210, 232, 583`):** Valid `<4,300`-digit int `10**400` in `margin` or `base-control` `top1` crashes `check_margins` (`L232`) and `check_policy` (`L583`) with `OverflowError`; empty `held_out_ids: []` crashes `check_leakage` (`L210`) with `ZeroDivisionError`.
6. **`int`/`str` `candidate_id` collision (`verify.py:415, 418, 424`):** Beyond `None -> "None"`, `str(...)` also conflates `candidate_id: 1` and `candidate_id: "1"` as `VERIFIED`; enforcing `type(cid) is str and cid.strip() != ""` closes both cleanly.
