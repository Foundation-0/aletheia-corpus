# Cross-Architecture External Audit Report — `AUDIT-ALETHEION-EXOSKELETON-EXT` (`Foundation-0/aletheion`, `feat/hyperspheric-exoskeleton-hud @ 651ffcd1`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEION-EXOSKELETON-EXT` (`#3663`)
- **Repository / Branch / Commit:** `Foundation-0/aletheion` (`isPrivate == false` verified), branch `feat/hyperspheric-exoskeleton-hud` at `651ffcd17f1ca2fb3bebe60e8a79cb795792a026` (`5` added files, `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T11:32:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `opencode` (`--auto --archived --standalone -m opencode-go/gpt-6-luna`) -> **`NEEDS_FIX`** (`5` blocking bug classes + docs/test advisories)
  2. `vibe 3.1.4` (`--model mistral-large-4-0 --thinking medium`, resumed zero-tool session `2b11e96b-1148-7e43-8e1a-374232ef115f`) -> **`NEEDS_FIX`** (`B1`–`B4` + `A1`–`A6`)
  3. `vibe 3.1.4` (`--model zai-glm-5-3-flash`, resumed zero-tool session `e96c9448-658b-e91c-d6e0-2dd92b63ce75`) -> **`NEEDS_FIX`** (`B1`–`B4` + `A1`–`A6`)
  4. **Direct Router Reproduction:** Confirmed `12/12` HUD policy bypasses, `4/4` governor policy bypasses, `5` unguarded type/recursion/overflow/snapshot crashes & non-hex SHA acceptance, alongside passing `3`-mode `-I` suite (`6/6 OK`, `0 B`), `4/4 merge-tree RC=0`, `99/99` mutate (`0` survived), and `audit-check PASS`.

---

## 1. Overall Verdict: **NEEDS_FIX** (`5` Blockers `B1`–`B5` + `6` Advisories `A1`–`A6`)

The pure-$\mathbb{Q}/\mathbb{Z}$ AST invariants (`0` floats, `0` `float()`/`log()`, `0` bare `assert`s), `3`-mode `-I` parity (`6/6 OK`, `BYTES=0`), `aletheia audit-check PASS`, and `merge-tree` cleanliness all hold. However, **three independent Frontier architectures + direct reproduction** confirmed **five blocking defects** in policy enforcement, fail-closed input typing, nested HUD snapshot validation, hex SHA verification, and bounded memory/recursion safety.

---

## 2. Blocking Findings (`B1`–`B5`) — All Directly Reproduced

1. **`B1` — Uncontrolled Energy-Claim Policy Bypasses in Both HUD & Governor Validators (`bin/hyperspheric-hud.py:73-76,117-136`, `bin/aletheion_hysteresis_governor.py:40-76,116-151`):**
   - **Unicode `Cf` Gap:** `_normalize_policy_text` strips `Mn` combining marks ONLY, NOT `Cf` zero-width characters (`U+200B`, `U+2060`, `U+FEFF`). Payloads `{"note": "45.2\u200bW"}` and `{"note": "45.2 k\u200bW"}` bypass both HUD and governor validators cleanly.
   - **Value Regex Separator/Prefix/Prose Gaps:** `_FORBIDDEN_ENERGY_VAL_RE` misses spelled SI prefixes (`"45.2 kilowatts"`, `"12.5 kilojoules"`), separator variants (`"45.2-W"`, `"45.2 [W]"`), unit-first forms (`"W: 45.2"`), scientific notation (`"3.9e2 W"`), bare unit strings (`"W"`), and prose energy claims (`"70% less energy"`, `"70 percent less power"`).
   - **Exact-Token Compound Key Gap:** Token sets miss compact/compound keys like `{"totalenergyreduction": 70}` and `{"avgpowermw": 45}`.
   - **HUD Exact-Key `str`-Only Unit Gate:** `_check_policy_key_value` only checks `unit` values when `norm_k in {"unit","units","metric_unit"}` and `type(val) is str`, so `{"unit": {"name": "kW"}}` and `{"units_used": "mW"}` bypass cleanly.
   - *(Note: all legitimate thermal scalars such as `"70/78/85 C knees"`, `{"temp_c": 65}`, and allowed `power_band` values pass cleanly.)*
   - **Required Fix:** Unify NFKD + strip `("Cf", "Mn")` + camelCase boundary splitting + compact substring key regex + widened value regex (matching `holosphere`/`silisense` hardening, plus recursive/near-miss `unit*` key inspection and sentence punctuation).

2. **`B2` — Raw `TypeError` / `AttributeError` Escapes on Invalid Inputs (`bin/aletheion_hysteresis_governor.py:177-185,233`, `bin/hyperspheric-hud.py:207,220-232`, `bin/aletheion_exoskeleton_plugins.py:373-385`):**
   - Directly reproduced: `gov.validate_knee_ladder(None, None)` -> raw `TypeError`; `gov.simulate_hysteresis_vs_bangbang(None)` -> raw `TypeError`; `hud.summarize_board_and_members([123])` (and `[None]`) -> raw `AttributeError` (`line.strip()`). All callers also report unguarded `TypeError` in `encode_panini_c1p_registry` on unhashable/mixed-type items.
   - **Required Fix:** Enforce explicit `require_ok(...)` container/element type checks before iterating, calling string methods, sorting, or hashing so all boundary violations raise `HypersphericHudError` / `ThermalGovError` / `PluginError`.

3. **`B3` — Nested HUD Snapshot Shape Validation Gap (`bin/hyperspheric-hud.py:388-428`):**
   - Directly reproduced: building a snapshot with `"hyperspheric_web": "BAD_STRING_SECTION"` (plus valid recomputed `snapshot_sha256`) **passes `validate_hud_snapshot(snap)` cleanly**, after which `render_screenpad_panel(snap)` crashes with raw `TypeError: string indices must be integers, not 'str'`.
   - **Required Fix:** Validate nested `dict` schemas and required keys/types for `hyperspheric_web`, `board_dynamics`, `contention_hook`, and `rag_hook` inside `validate_hud_snapshot` (plus R5 negative tests with recomputed `snapshot_sha256`).

4. **`B4` — Incomplete Non-Hex `index_sha256` Validation (`bin/hyperspheric-hud.py:181-184`):**
   - Directly reproduced: `summarize_epistemic_web_index` only checks `type(idx_sha) is str and len(idx_sha) == 64`, accepting `"z" * 64` as valid (`ALE_NONHEX_Z64_ACCEPTED=True`).
   - **Required Fix:** Enforce lowercase 64-char hex (`^[0-9a-f]{64}$`) matching canonical SHA-256 formatting across HUD and plugin digest checks.

5. **`B5` — Unbounded Memory Allocation & Recursion Depth (`bin/aletheion_exoskeleton_plugins.py:125-132,144-160,230-245,413-425`):**
   - Directly reproduced: `count_sona_torus_cycles(10**10, 10**10)` raises raw `OverflowError` on `bytearray(m * n)` (`--repo-rows 1000000` can trigger OOM/`MemoryError`), and `build_khipu_tree_checksum` at depth `1500` raises raw `RecursionError` (`node = {"id": ..., "children": [node]}`).
   - **Required Fix:** Cap torus grid product / CLI `--repo-rows` * `--repo-cols` before allocation via `require_ok`, and replace recursive Khipu traversal with an iterative stack or explicit `MAX_DEPTH` check raising `PluginError`.

---

## 3. Non-Blocking Advisories (`A1`–`A6`)

- **`A1` (Governor Unit Parity):** `validate_json_tree_no_floats` in `bin/aletheion_hysteresis_governor.py` lacks the HUD's `unit`/`power_band` allowlist/gate (`{"unit": "W"}` passes governor cleanly).
- **`A2` (`next(...)` Guard):** `bin/aletheion_exoskeleton_plugins.py:314` uses unguarded `next(...)` without default (`StopIteration` risk if Sivasutra table changes); use `next(..., None)` + `require_ok`.
- **`A3` (Hardware / Display Overclaiming in Docs):** `docs/HYPERSPHERIC_EXOSKELETON.md:5,12,20-23` describes `"3840x1100 ScreenPad Plus rendering"` and real-time thermal hardware/throttle-stall governance, whereas the implementation emits an ASCII stdout panel (`bin/hyperspheric-hud.py:415-428`) and simulates supplied trace lists without hardware telemetry control.
- **`A4` (Witness Provenance Framing):** Clarify that Khipu weights (`docs/HYPERSPHERIC_EXOSKELETON.md:26-27`, `bin/aletheion_exoskeleton_plugins.py:32-41`) are reproduced literature constants and the `141`-repo rotation uses generated `repo_NNN` labels.
- **`A5` (Undocumented CLI Flags & Unverified Mutation Claim):** `docs/HYPERSPHERIC_EXOSKELETON.md` omits HUD `--once`, `--json`, `--live-clock` and governor `--write`, `--check` (`bin/hyperspheric-hud.py:466-502`, `bin/aletheion_hysteresis_governor.py:394-400`); `tests/test_hyperspheric_exoskeleton_r5.py:8` asserts `"100.0% mutation kill coverage"` without an in-repo check proving it.
- **`A6` (CLI Fallback Behavior):** `--once` without `--web-index` silently falls back to self-test (`bin/hyperspheric-hud.py:496-502`).

---

## 4. Passing Gate & File Manifest Evidence

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **3-Mode Isolated `-I`** | `/usr/bin/python3 {-I -B, -I -O -B, -I -B -W error} tests/test_hyperspheric_exoskeleton_r5.py` | **RC=0 ×3**, `Ran 6 tests — OK ×3`, stdout **`0 B` ×3** |
| **Static Audit Check** | `aletheia audit-check . --lean-audit --strict-ancestors --strict-unseeded --scripts tests/test_hyperspheric_exoskeleton_r5.py` | **PASS** (`28` files, `11` `.py`, `0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `1/1` R4 PASS) |
| **Mutation Testing** | Previously observed on exact `651ffcd1` prior to doc check: `30/30` (HUD) + `38/38` (governor) + `31/31` (plugins) | **`99 / 99` killed (`0` survived)**; `4/4 merge-tree RC=0`, `DIRTY=0`, `PYC=0` |

### Verified 5-File SHA-256 Manifest
- `bin/hyperspheric-hud.py`: `e036a0ffe5148a75c87f7b7204d7737858ad863f66986a469636552405227f80`
- `bin/aletheion_hysteresis_governor.py`: `aab9ed2235b2e63efb61c22538efa87640e7d0ecd1c4e15890851c41a7474eb5`
- `bin/aletheion_exoskeleton_plugins.py`: `efea18b8a35e6b99c335f382d35ee9a5b4f9ee37956c77319f15eb68a4c5426e`
- `docs/HYPERSPHERIC_EXOSKELETON.md`: `1d9e4f6962ff21f669cfbf956797e391a619784ff537814927c55db7993094fe`
- `tests/test_hyperspheric_exoskeleton_r5.py`: `f9bdd1299c84e1d72b1ed8d5112afdd59141e586df1b14cf971b5f4482be513f`
