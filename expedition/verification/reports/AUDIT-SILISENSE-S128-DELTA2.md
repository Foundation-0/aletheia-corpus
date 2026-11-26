# Cross-Architecture External Delta Audit Report — `AUDIT-SILISENSE-S128-DELTA2` (`Moissanite-Labs/silisense`, `feat/host-contention-control-sentinel @ e7d28419`)

- **Audit ID / Queue Item:** `AUDIT-SILISENSE-S128-DELTA2` (`#3665` follow-up)
- **Repository / Branch / Commit:** `Moissanite-Labs/silisense` (`isPrivate == false` verified), branch `feat/host-contention-control-sentinel` at `e7d28419dd4193ae227a4ee1a313181f5fae10ec` (`5` files: `README.md`, `docs/HOST_CONTENTION_CONTROL.md`, `silisense/__init__.py`, `silisense/contention.py`, `tests/test_contention_sentinel_r5.py`; `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T11:34:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `opencode` (`--auto --archived --standalone -m opencode-go/gpt-6-luna`) -> **`PASS` on energy-claim enforcement, receipt binding (`arm_name`/`metric_name`/`metric_unit`), & hygiene** (`7/7` tests passed; flagged `validate_contention_thresholds(None)` returning defaults vs JSON `thresholds: null` rejection)
  2. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`, resumed zero-tool session `c47e4981-2874-51a7-abe4-31860b412d3a`) -> **`NEEDS_FIX`** (all `23+` enumerated energy bypasses closed and `thresholds`/`arm_name` parity confirmed, **HOWEVER** discovered container-type bypass `B1`, raw exceptions `B2`, & doc CLI inaccuracies `D1`)
  3. **Direct Router Reproduction & Gate Execution:** Directly reproduced `B1` (`SS_B1_PAIRLIST_META_ACCEPTED=True`), `B2` (`TypeError`/`ValueError`), `B3` (`"45.2 W."`/`"45.2W!"`/`"W?"` -> `False`), and `D1` (`ModuleNotFoundError: No module named 'silisense'`), alongside full green execution gates (`7/7 OK ×3 -I`, `140/140 = 100.0%` mutate, `audit-check PASS`, `2/2 merge-tree RC=0`).

---

## 1. Overall Verdict: **NEEDS_FIX** (`3` Blockers `B1`–`B3` + `1` Documentation Fix `D1` + `4` Advisories `A1`–`A4`)

Every prior enumerated bypass vector from `AUDIT-SILISENSE-S128-EXT` (`#3581`) is cleanly closed: `23/23` adversarial payloads (`po\u0301wer`, `avgPower`, `powerMw`, `energymj`, `kilowatts`, `45.2-W`, `45.2 [W]`, `W: 45.2`, `metadata={"power_band": 45.2}`, `energy_power_status` scalar/nested abuse) fail closed; allowlisted `power_band`, `energy_power_status`, and thermal scalars pass; `arm_name`/`metric_name`/`metric_unit` reject forbidden labels (`RECEIPT_ENERGY_POLICY`) and bad types (`RECEIPT_METRIC_TYPE`); and all `5/5` non-dict `thresholds` inputs in JSON raise `SiliSenseValueError`.

However, cross-family red-teaming identified **three code blockers (`B1`–`B3`)** and **one documentation command/schema inaccuracy (`D1`)**:

### Blocking Findings (`B1`–`B3`) — All Directly Reproduced

1. **`B1` — Container-Type Energy Policy Bypass via Pair-List `metadata` in `verify_bound_receipt` / `verify_live_probe` (`silisense/contention.py:261,275-279,1084,1380`):**
   - `has_forbidden_energy_key` inspects dict keys only on `Mapping` nodes (`:261`) and treats sequence items (`list`) purely as values (`:275-279`). Unlike `bind_receipt_with_environment` (which coerces `dict(metadata)` at `:1056`), `verify_bound_receipt` (`:1084`) never checks `type(receipt.get("metadata")) is dict`, and `verify_live_probe` (`:1380`) delegates directly to it.
   - **Directly Reproduced:** Serializing `forged["metadata"] = [["mJ_per_tok", 1.2], ["avgPower", 45.2]]` and recomputing canonical `result_sha256` **passes `verify_bound_receipt` cleanly** (`SS_B1_PAIRLIST_META_ACCEPTED=True`), directly violating the guarantee in `docs/HOST_CONTENTION_CONTROL.md:17`.
   - **Required Fix:** Enforce `require_ok(type(metadata) is dict, "RECEIPT_METADATA_TYPE", ...)` inside both `bind_receipt_with_environment` and `verify_bound_receipt` (plus strict `dict` key validation in `has_forbidden_energy_key`, and add an R5 regression test with recomputed hash).

2. **`B2` — Raw `TypeError` / `ValueError` Escapes in `bind_receipt_with_environment` (`silisense/contention.py:1046,1056`):**
   - **Directly Reproduced:** Calling `bind_receipt_with_environment` with invalid `metadata` (`[1, 2]`, `"ab"`, `45`) or `repeat_values_q=None` leaks raw `TypeError` / `ValueError` (`len(repeat_values_q)` at `:1046`, `dict(metadata)` at `:1056`) instead of raising typed `SiliSenseValueError` (`require_ok`), breaking the typed fail-closed contract (`silisense/errors.py:39`).
   - **Required Fix:** Validate `repeat_values_q` container type via `require_ok(isinstance(repeat_values_q, Sequence) and not isinstance(repeat_values_q, (str, bytes, bytearray)), ...)` before `len(...)`, and validate `metadata is None or type(metadata) is dict` before copying.

3. **`B3` — Terminal Punctuation Energy-Value Bypass in `has_forbidden_energy_key` (`silisense/contention.py:162-173,242-245`):**
   - **Directly Reproduced:** `has_forbidden_energy_key({"note": val})` returns **`False`** (accepts) for `"45.2 W."`, `"45.2W!"`, and `"W?"` because `_FORBIDDEN_ENERGY_VALUE_RE` omits sentence-ending `.`, `!`, and `?` in its unit-boundary lookahead (matching the sibling regex gap in `holosphere#5`).
   - **Required Fix:** Include `.!?` (or non-alphanumeric boundary `(?![a-z0-9_])`) in both bare-unit and numeric-unit alternatives, and add R5 negative regression assertions.

### Documentation Accuracy Fix (`D1`)

- **`D1` — Broken Isolated CLI Invocation & Incomplete Key List (`docs/HOST_CONTENTION_CONTROL.md:14,17,25,29`):**
  - Lines `25` and `29` instruct running `python3 -I -B -m silisense.contention`, which directly fails with `ModuleNotFoundError: No module named 'silisense'` under isolated `-I` mode (repo root excluded when package is not installed; and without `-I`, `silisense/__init__.py:19-42` emits `RuntimeWarning` that fails `-W error`). Replace with an accurate CLI path (e.g., `PYTHONPATH=. /usr/bin/python3 -B silisense/contention.py` or installed entrypoint).
  - Line `14` lists `13` of `17` canonical `environment` keys (omitting `energy_power_status`, `cpu_load_max_ratio_q`, `bg_cpu_util_max_ratio_q`, `foreground_apps`), and `:17` overstates recursive metadata blocking while `B1` remains open.
  - Also explicitly document `validate_contention_thresholds(thresholds=None)` (`silisense/contention.py:282-287`) intentionally falling back to `DEFAULT_CONTENTION_THRESHOLDS` when `None` is passed in Python, vs `verify_environment_block` (`:918-920`) strictly rejecting serialized `environment["thresholds"] = None` (`THRESH_TYPE`).

### Non-Blocking Advisories (`A1`–`A4`)

- `A1`: Unitless value strings without unit tokens (`{"note": "power draw 45.2"}`) pass by design.
- `A2`: Non-Latin homoglyphs in keys (`"pow\u0435r"` with Cyrillic `е`) are outside NFKD mapping (`:225`).
- `A3`: `verify_bound_receipt` allows top-level unpinned extra keys when `power_band` is restricted (`:1084`).
- `A4`: Missing negative unit tests for `metadata` pair-lists (`B1`), bad `metadata`/`repeat_values_q` types (`B2`), and terminal punctuation (`B3`).

---

## 2. Re-Executed Verification Gates & File Manifest

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Git & Lineage** | `git rev-parse HEAD`, `git status --porcelain`, `git merge-tree --write-tree origin/{main,pr-6} HEAD` | `e7d28419dd4193ae227a4ee1a313181f5fae10ec`, `DIRTY=0`, `PYC=0`, **`2/2 merge-tree RC=0`** |
| **3-Mode Isolated `-I`** | `/usr/bin/python3 {-I -B, -I -O -B, -I -B -W error} tests/test_contention_sentinel_r5.py` | **RC=0 ×3**, `Ran 7 tests — OK ×3`, stdout **`0 B` ×3** |
| **Mutation Testing** | `aletheia mutate --work-root . --test-cmd "/usr/bin/python3 -I -B tests/test_contention_sentinel_r5.py" --max-mutants 0 silisense/contention.py` | **`140 / 140 = 100.0%` killed (`0` survived)** |
| **Static Audit Check** | `aletheia audit-check . --lean-audit --strict-ancestors --strict-unseeded --scripts tests/test_contention_sentinel_r5.py` | **PASS** (`28` files, `20` `.py`, `0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `1/1` R4 PASS) |

### Verified 5-File SHA-256 Manifest
- `README.md`: `10ec9e96fae7d82cee05178673411400bedaf727f7030c607be8916539048f19`
- `docs/HOST_CONTENTION_CONTROL.md`: `b3c113ac994f916ca0790540b2d300520a2bada17577166b53cb699449c5261d`
- `silisense/__init__.py`: `5e7677efe1b1a835ce98b258009895a602c4599f7c109f8c82e176852fead07e`
- `silisense/contention.py`: `7d2440e5c35879f9983a01683fc96e013fffc941407dfcd1e42d9606e754e7ae`
- `tests/test_contention_sentinel_r5.py`: `7a4a32bf03da8f9f3bd81889708d4cf772e48561ef9b27e001e0cb280dc29bbf`
