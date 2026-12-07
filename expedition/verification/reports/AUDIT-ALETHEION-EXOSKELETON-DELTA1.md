# Cross-Architecture External Delta Audit Report — `AUDIT-ALETHEION-EXOSKELETON-DELTA1` (`Foundation-0/aletheion`, `feat/hyperspheric-hud-and-historical-exoskeleton @ 0bcb2a41`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEION-EXOSKELETON-DELTA1` (`#3686` / `#3687`, follow-up to `AUDIT-ALETHEION-EXOSKELETON-EXT`)
- **Repository / Commit:** `Foundation-0/aletheion` (public), `0bcb2a414cd5159e8a9fa21580ab475e6184bffa` (single amended DCO commit on `origin/main @ 1f960b2a`; `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T11:55:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`) -> **`NEEDS_FIX`** (`B3`/`B4`/`B5` closed; `B1`/`B2` still open with new bypasses)
  2. `grok 1.0.92` (`-m grok-4.7-build-fast --reasoning-effort low --always-approve`) -> **`NEEDS_FIX`** (same conclusion, independent bypass set)
  3. **Direct Router Verification:** prior `31`-payload battery + `13` new reviewer payloads, typed-exception probes, mutation, `audit-check`, merge-tree, 3-mode `-I`.

---

## 1. Overall Verdict: **NEEDS_FIX** (`2` remaining blockers `B1`, `B2`; `B3`–`B5` closed)

The fix round closed most of the original findings: every original `B1` payload except `"45.2×W"` is now rejected by **both** validators (`30/31`, `0` false positives on legitimate thermal strings and `power_band ∈ {ac, battery, unknown}`); all original `B2`/`B3`/`B4`/`B5` probes raise typed `ThermalGovError` / `HypersphericHudError` / `PluginError`. Both reviewers then found **new** gaps in the same two areas, which I reproduced directly.

### `B1` — Energy-claim policy still bypassable (both `bin/hyperspheric-hud.py:126-141` and `bin/aletheion_hysteresis_governor.py:129-144`)

Directly reproduced: **`13/13` new payloads accepted by both validators** — `"5 GW"`, `"5 TW"`, `"5 pW"`, `"5 kilo watts"`, `"5 m W"`, `"15 watthours"`, `"5–W"` (en dash), `"energy use dropped"`, `"joules per token"`, `"MJ per token"`, `"watt-hour"`, `"5 ԝ"` (Cyrillic U+051D), `"45.2×W"`. Reviewers additionally report unit-first without separator (`"W12"`, `"kW12"`), `"15 TDP"` / bare `"TDP"` values (`tdp` is only a key token), `"12·W"`, and Cyrillic look-alikes in keys/prose (`"еnergy"`, `"3 кВт"`). Note the internal inconsistency: bare `"GW"` is rejected (it is in the unit-string set) while `"5 GW"` passes.

**Fix shape:** (a) extend the SI prefix class to `[pnuμmkMGT]` plus spelled prefixes with optional separator (`kilo[\s\-]*watts?`); (b) allow any non-alphanumeric run (incl. `–`, `·`, `×`) between number/prefix/unit and between unit and number in unit-first forms, with `(?![a-z0-9_])` boundaries; (c) add `watthours?`, `watt[\s\-]*hours?`, `tdp` to value units; (d) add `per tok(en)?` / `energy … (dropped|reduced|use)` prose patterns; (e) either fold confusables or reject non-ASCII letters inside policy-checked text. Ideally share one guard module with `holosphere`/`silisense`, which have the same class of gaps.

### `B2` — Raw exceptions on public entry points

Directly reproduced: `summarize_board_and_members(lines, None, None)` -> raw `TypeError` (`bin/hyperspheric-hud.py:313`); `verify_panini_sivasutra_c1p(None)` -> raw `TypeError` (`bin/aletheion_exoskeleton_plugins.py:338`); `inspect_rag_sqlite_hook("<str path>")` -> raw `AttributeError` (`bin/hyperspheric-hud.py:244-246`). Reviewer-reported (consistent with code, not separately reproduced): `check_certificate_file(str|None)` -> `AttributeError` (`bin/aletheion_hysteresis_governor.py:469-471`); `validate_*(…, max_depth=None)` -> `TypeError` (`hud:224`, `gov:222`); non-ASCII `snapshot_sha256` / `payload_sha256` -> `TypeError` from `hmac.compare_digest` (`hud:547`, `gov:461,466`), CLI-reachable because `main()` only catches the typed error (`gov:504`).

**Fix shape:** coerce/validate `Path` arguments, `max_depth`, and role containers with `require_ok`; check `is_hex64` on the stored digest before `compare_digest`; guard container/arity in `verify_panini_sivasutra_c1p`.

### Advisories

- `A1` `docs/HYPERSPHERIC_EXOSKELETON.md:27` still says Khipu witnesses are "verified against" Open Khipu Repository records; the code only checks parent = sum(children) on hardcoded constants. Cite the dataset/DOI or weaken the wording.
- `A2` `docs:3` "`0` float literals" holds for `bin/` but not the test file (5 intentional negative-test literals); scope the claim.
- `A3` Khipu traversal caps depth but not node count; `sona_eulerian_schedule` accepts non-`str` labels; `rag_hook.query_matches` elements and `edge_type_counts` values are not type-checked; `summarize_epistemic_web_index` silently skips non-int counts.
- `A4` Mutation counts differ from the author's report (`44/44/42`); my run with the default operator set gave `40/40`, `42/42`, `41/41` — all `100.0%`.

---

## 2. Re-Executed Gates

| Gate | Result |
|---|---|
| Lineage | `HEAD = 0bcb2a41…`, parent `1f960b2a…` |
| Merge-tree | `origin/main`, `origin/pr-2`, `origin/pr-10`, `origin/pr-11`: **`4/4 RC=0`** |
| 3-mode `-I` | `tests/test_hyperspheric_exoskeleton_r5.py` `6/6 OK` ×3, stdout `0 B` |
| Closed-blocker probes | `knee(None,None)`, `sim(None)`, `board([123])`, `board([None])`, `torus(10**10,10**10)`, `khipu(depth 1500)`, `"z"*64` index digest, re-hashed forged snapshot — **all typed errors** |
| Mutation | `hyperspheric-hud.py 40/40`, `aletheion_hysteresis_governor.py 42/42`, `aletheion_exoskeleton_plugins.py 41/41` (**100.0%**) |
| Static audit | `aletheia audit-check . --lean-audit --strict-ancestors --strict-unseeded --scripts tests/test_hyperspheric_exoskeleton_r5.py`: **PASS** (`28` files, `0` leaks/pycache/bare asserts) |

### SHA-256 Manifest
- `bin/hyperspheric-hud.py`: `387cfb1926d50e7e1bd452bf712c542eb16fb13a37b3ad1a0c789a122fe03f47`
- `bin/aletheion_hysteresis_governor.py`: `9b6e2ac8af2a18a446d8069b3ee483bf4b3f1be429abca0ecc79fb42b8d12502`
- `bin/aletheion_exoskeleton_plugins.py`: `78edcad6ec1692a9b198510dac25d80eedbc59a7ad92a13d306b4c3c71dcc70e`
- `docs/HYPERSPHERIC_EXOSKELETON.md`: `a4d2d65d1dd0e1e126a3a991422331f53de0f7c5a9b52494f95bb52b1a9a551c`
- `tests/test_hyperspheric_exoskeleton_r5.py`: `60d795c9191363cc87ef75768dd7428f4c3a1a64c3304c602ced72d78dbe5072`
